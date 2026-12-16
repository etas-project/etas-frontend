use etas_core::SourceId;
use etas_frontend::{
    EntryPolicy, ExternalPackageId, Frontend, ProjectExternalPackageInput, ProjectInput,
    SourceInput, SourceKind,
};
use etas_hir::{HirExpr, HirItem, ResolveResult, SymbolDef};

fn input(alias: &str, body: &str) -> ProjectInput {
    let mut input = ProjectInput::single_source(SourceInput::anonymous(format!(
        "module app; import dep.left.Device{}; {body}",
        if alias == "Device" {
            String::new()
        } else {
            format!(" as {alias}")
        },
    )));
    input.options.entry_policy = EntryPolicy::Optional;
    for (index, side, payload) in [(1, "left", "string"), (2, "right", "i32")] {
        let package = ExternalPackageId(index);
        input.sources.push(SourceInput {
            id: SourceId(index), path: None,
            text: format!("module dep.{side}; public effect Device {{ action emit(value: {payload}) -> unit; }}"),
            kind: SourceKind::DependencySourceOverlay { package, import_root: format!("dep.{side}") },
        });
        input
            .environment
            .external_packages
            .push(ProjectExternalPackageInput {
                id: package,
                name: format!("{side}-package"),
                version: "1.0.0".into(),
                edition: "2026".into(),
                import_root: format!("dep.{side}"),
                std_compatibility: etas_std::standard_registry()
                    .version()
                    .compatibility_identity(),
            });
    }
    input
}

#[test]
fn source_effect_actions_use_resolved_owner_identity_with_or_without_an_import_alias() {
    for alias in ["Device", "Selected"] {
        let output = Frontend.check_project(input(
            alias,
            &format!(
                "flow main() -> unit ![{alias}::emit] {{ perform {alias}::emit(\"hello\"); return; }}"
            ),
        ));
        assert!(
            output.diagnostics.is_empty(),
            "{alias}: {:?}",
            output.diagnostics
        );
        let checked = output.checked.unwrap();
        let left = checked
            .hir
            .items
            .iter()
            .find_map(|(_, item)| {
                let HirItem::Effect(effect) = item else {
                    return None;
                };
                let symbol = checked.symbols.get(effect.symbol).unwrap();
                let module = checked.modules_arena[symbol.defining_module]
                    .name
                    .as_ref()
                    .unwrap();
                module
                    .segments
                    .iter()
                    .map(|segment| segment.name.as_str())
                    .eq(["dep", "left"])
                    .then_some(effect.symbol)
            })
            .unwrap();
        let mut count = 0;
        for (_, expr) in checked.hir.exprs.iter() {
            if let HirExpr::Perform { action, .. } = expr {
                let ResolveResult::Resolved(symbol) = action.action_symbol else {
                    panic!("resolved source action")
                };
                assert!(
                    matches!(checked.symbols.get(symbol).unwrap().def, SymbolDef::EffectAction { owner_effect: Some(owner), .. } if owner == left)
                );
                count += 1;
            }
        }
        assert_eq!(count, 1);
        let summary = &checked.effects.item_effects[&checked.entry.unwrap()];
        assert_eq!(summary.requested_actions.effects.iter().count(), 1);
        assert_eq!(summary.escaping_effects.effects.iter().count(), 1);
        assert!(summary.requested_actions.open.is_none());
        assert!(summary.escaping_effects.open.is_none());
    }
}

#[test]
fn aliased_source_action_payloads_are_checked_against_the_selected_declaration() {
    let output = Frontend.check_project(input(
        "Selected",
        "flow main() -> unit ![Selected::emit] { perform Selected::emit(42); return; }",
    ));
    assert!(output.checked.is_none());
    assert!(output.diagnostics.iter().any(|diagnostic| diagnostic.code
        == etas_core::DiagnosticCode::Type(etas_core::TypeDiagnosticCode::TypeMismatch)));
}

#[test]
fn aliased_source_handler_matches_the_same_checked_action_as_perform() {
    let output = Frontend.check_project(input(
        "Selected",
        r#"
flow main() -> unit {
    handle { perform Selected::emit("hello"); } with {
        Selected::emit(value) => { resume; }
    };
    return;
}
"#,
    ));
    assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
    let checked = output.checked.unwrap();
    let performed = checked
        .hir
        .exprs
        .iter()
        .find_map(|(_, expr)| match expr {
            HirExpr::Perform { action, .. } => Some(action.action_symbol.clone()),
            _ => None,
        })
        .unwrap();
    let (_, handled) = checked.hir.handler_arms.iter().next().unwrap();
    assert_eq!(handled.action.action_symbol, performed);
    assert!(matches!(performed, ResolveResult::Resolved(_)));
    let summary = &checked.effects.item_effects[&checked.entry.unwrap()];
    assert_eq!(summary.requested_actions.effects.iter().count(), 1);
    assert!(summary.escaping_effects.effects.is_empty());
    assert!(summary.escaping_effects.open.is_none());
}

#[test]
fn source_default_handler_rows_are_owned_by_actions_and_removed_by_explicit_handlers() {
    let output = Frontend.check_project(ProjectInput::single_source(SourceInput::anonymous(
        r#"
module app;
public effect Device {
    @default_handler
    action write(text: string) -> unit ![Error<IOError>];
    @default_handler
    action count() -> i32 ![];
}
public flow write() -> unit ![Error<IOError>] {
    perform Device::write("hello");
}
flow main() -> unit ![] {
    handle { write(); perform Device::count(); } with {
        Device::write(_) => { resume; }
        Device::count() => { resume 7; }
    };
}
"#,
    )));
    assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
    let checked = output.checked.unwrap();
    let row_sizes = checked
        .hir
        .items
        .iter()
        .find_map(|(_, item)| {
            let HirItem::Effect(effect) = item else {
                return None;
            };
            Some(
                effect
                    .body
                    .actions()
                    .iter()
                    .map(|action| {
                        checked.types.action_signatures[&action.symbol]
                            .default_handler_effects
                            .as_ref()
                            .unwrap()
                            .effects
                            .len()
                    })
                    .collect::<Vec<_>>(),
            )
        })
        .unwrap();
    assert_eq!(row_sizes, [1, 0]);
    let summary = &checked.effects.item_effects[&checked.entry.unwrap()];
    assert!(summary.escaping_effects.is_empty());
    assert!(summary.default_actions.is_empty());
    assert_eq!(summary.requested_actions.effects.len(), 2);
}

#[test]
fn qualified_reexported_enum_keeps_its_identity_in_effect_arguments() {
    let mut project = ProjectInput::single_source(SourceInput::anonymous(
        "module app; public flow main(value: facade.Failure) -> unit ![Error<facade.Failure>] {
            handle { () } with { Error<facade.Failure>::raise(error) => { finish (); } };
            return;
        }",
    ));
    project.options.entry_policy = EntryPolicy::Optional;
    for (id, text) in [
        (1, "module model; public enum Failure { Missing }"),
        (2, "module facade; public import model.Failure;"),
    ] {
        let mut source = SourceInput::anonymous(text);
        source.id = SourceId(id);
        project.sources.push(source);
    }
    let output = Frontend.check_project(project);
    assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
    let checked = output.checked.unwrap();
    let signature = checked
        .types
        .item_signatures
        .values()
        .find_map(|signature| match signature {
            etas_types::ItemSignature::Flow(signature) if signature.params.len() == 1 => {
                Some(signature)
            }
            _ => None,
        })
        .unwrap();
    assert!(
        matches!(checked.type_store.get(signature.params[0]), Some(etas_types::Type::Enum(owner))
        if owner.name == "model.Failure")
    );
}

#[test]
fn short_actions_share_one_declaration_across_import_paths_and_ignore_flows() {
    let output = Frontend.check_project(input(
        "Device",
        r#"
import dep.left.Device as Again;
import dep.right.*;
flow emit() -> i32 { return 42; }
flow main() -> unit {
    handle {
        perform emit("short");
        perform Again::emit("qualified");
    } with {
        emit(value) => { resume; }
    };
    return;
}
"#,
    ));
    assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
    let checked = output.checked.unwrap();
    let (_, arm) = checked.hir.handler_arms.iter().next().unwrap();
    assert!(matches!(
        arm.action.action_symbol,
        ResolveResult::Resolved(_)
    ));
    let mut count = 0;
    for (_, expr) in checked.hir.exprs.iter() {
        if let HirExpr::Perform { action, .. } = expr {
            assert_eq!(action.action_symbol, arm.action.action_symbol);
            count += 1;
        }
    }
    assert_eq!(count, 2);
    let summary = &checked.effects.item_effects[&checked.entry.unwrap()];
    assert!(summary.escaping_effects.is_empty());
    assert_eq!(summary.requested_actions.effects.len(), 1);
}

#[test]
fn short_action_ambiguity_is_independent_of_payload_and_handler() {
    let output = Frontend.check_project(input(
        "Left",
        r#"
import dep.right.Device as Right;
flow main() -> unit ![Left::emit] {
    handle { perform emit("hello"); } with { Left::emit(value) => { resume; } };
    return;
}
"#,
    ));
    assert!(
        output
            .diagnostics
            .iter()
            .any(|d| d.message.contains("ambiguous action `emit`")
                && d.message.contains("Left.emit")
                && d.message.contains("Right.emit")),
        "{:?}",
        output.diagnostics
    );
}

#[test]
fn short_actions_preserve_static_selectors_and_prelude_actions() {
    let output = Frontend.check_project(ProjectInput::single_source(SourceInput::anonymous(
        r#"
module app;
effect Review;
impl Review { action check<T>(value: T) -> bool; }
flow main(args: Array<string>) -> i32 {
    perform yield();
    let ok = perform check<i32>(42) with { check<i32>(n) => n == 42; };
    return if ok { 42 } else { 0 };
}
"#,
    )));
    assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
}

#[test]
fn wildcard_reexport_and_direct_import_resolve_to_the_same_action() {
    let mut project = ProjectInput::single_source(SourceInput::anonymous(
        r#"module app;
import facade.*;
import model.Review as Alias;
flow main() -> bool ![] {
    return perform check("a") with { check(draft) => true; };
}"#,
    ));
    project.options.entry_policy = EntryPolicy::Optional;
    for (id, text) in [
        (
            1,
            "module model; public effect Review { action check(draft: string) -> bool; }",
        ),
        (2, "module facade; public import model.Review;"),
    ] {
        let mut source = SourceInput::anonymous(text);
        source.id = SourceId(id);
        project.sources.push(source);
    }
    let output = Frontend.check_project(project);
    assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
}
