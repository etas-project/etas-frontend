use etas_frontend::{Frontend, ProjectInput, SourceInput};

#[test]
fn scheduler_park_materializes_the_handler_scoped_task_row() {
    let output = Frontend.check_project(ProjectInput::single_source(SourceInput::anonymous(
        r#"
module app.main;
import std.task.{run, start, await, Scheduler};
import std.task.scheduler.park;
flow main() -> i32 {
    return run((scheduler: Scheduler) => {
        let task = start(() => { return 7; });
        return handle { await(task) } with {
            Async::await(waited) as k => { park(scheduler, waited, k); }
        };
    });
}
"#,
    )));
    assert!(output.diagnostics.is_empty(), "{:#?}", output.diagnostics);
    let checked = output.checked.expect("checked scheduler park project");
    let park = checked
        .types
        .generic_instantiations
        .values()
        .find(|fact| fact.effect_row_bindings.iter().any(|(name, _)| name == "E"))
        .expect("park has a checked task effect-row binding");
    assert!(park.deferred_effect_row_obligations.is_empty());
    assert_eq!(checked.concurrency.continuation_transfers.len(), 1);
}

#[test]
fn deferred_row_equations_preserve_instantiated_nominal_type_arguments() {
    let output = Frontend.check_project(ProjectInput::single_source(SourceInput::anonymous(
        r#"
type DomainError = i32;
flow both<T, effect E>(f: () -> unit ![Error<T>, E], g: () -> unit ![E]) -> unit ![Error<T>, E] { f(); g(); }
flow fail() -> unit ![Error<DomainError>] { perform Error<DomainError>::raise(DomainError(1)); }
flow main() -> unit ![Error<DomainError>] {
    both<DomainError>(fail, () => { perform Error<DomainError>::raise(DomainError(2)); });
}
"#,
    )));
    assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
    let checked = output.checked.unwrap();
    let fact = checked
        .types
        .generic_instantiations
        .values()
        .find(|fact| fact.effect_row_bindings.iter().any(|(name, _)| name == "E"))
        .expect("checked row instantiation");
    assert!(fact.deferred_effect_row_obligations.is_empty());
    let row = &fact
        .effect_row_bindings
        .iter()
        .find(|(name, _)| name == "E")
        .unwrap()
        .1;
    let [effect] = row.effects.as_slice() else {
        panic!("expected one error effect: {row:?}");
    };
    assert_eq!(effect.name, "Error");
    let [etas_types::EffectArgRef::Type(argument)] = effect.args.as_slice() else {
        panic!("missing checked error type");
    };
    assert!(matches!(
        checked.type_store.get(*argument),
        Some(etas_types::Type::Nominal(_))
    ));
}

#[test]
fn checked_project_finalizes_row_equations_across_concrete_and_latent_callbacks() {
    // Inference joins the callbacks' residual rows. An explicit row
    // still bounds both callbacks.
    for (binding, effect, expected) in [
        (
            "",
            "Console::stdout_write(\"second\")",
            Some("Console.stdout_write"),
        ),
        ("", "Error<i32>::raise(1)", Some("Error")),
        ("<![Console::stdout_write]>", "Error<i32>::raise(1)", None),
    ] {
        let source = format!(
            r#"
flow both<effect E>(f: () -> unit ![Console::stdout_write, E], g: () -> unit ![E]) -> unit ![Console::stdout_write, E] {{ f(); g(); }}
flow write() -> unit ![Console::stdout_write] {{ perform Console::stdout_write("first"); }}
flow main() -> unit ![Console::stdout_write, Error<i32>] {{ both{binding}(write, () => {{ perform {effect}; }}); }}
"#
        );
        let output =
            Frontend.check_project(ProjectInput::single_source(SourceInput::anonymous(source)));
        assert_eq!(
            output.checked.is_some(),
            expected.is_some(),
            "{:?}",
            output.diagnostics
        );
        if let Some(checked) = output.checked {
            let fact = checked
                .types
                .generic_instantiations
                .values()
                .find(|fact| fact.effect_row_bindings.iter().any(|(name, _)| name == "E"))
                .expect("checked binding");
            assert!(fact.deferred_effect_row_obligations.is_empty());
            let row = &fact
                .effect_row_bindings
                .iter()
                .find(|(name, _)| name == "E")
                .unwrap()
                .1;
            assert_eq!(row.tail, None);
            assert_eq!(
                row.effects
                    .iter()
                    .map(|effect| effect.name.as_str())
                    .collect::<Vec<_>>(),
                [expected.unwrap()]
            );
        }
    }
}

#[test]
fn solved_implicit_rows_are_present_in_published_checked_generic_facts() {
    let output = Frontend.check_project(ProjectInput::single_source(SourceInput::anonymous(r#"
flow twice<effect E>(f: () -> unit ![E]) -> unit ![E] { f(); f(); }
flow main() -> unit ![Console::stdout_write] { twice(() => { perform Console::stdout_write("checked callback"); return; }); }
"#)));
    assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
    let checked = output.checked.unwrap();
    let fact = checked
        .types
        .generic_instantiations
        .values()
        .find(|fact| fact.effect_row_bindings.iter().any(|(name, _)| name == "E"))
        .unwrap();
    assert!(fact.deferred_effect_row_obligations.is_empty());
    let row = &fact
        .effect_row_bindings
        .iter()
        .find(|(name, _)| name == "E")
        .unwrap()
        .1;
    assert_eq!(row.tail, None);
    assert_eq!(
        row.effects
            .iter()
            .map(|effect| effect.name.as_str())
            .collect::<Vec<_>>(),
        ["Console.stdout_write"]
    );
    let main = checked.entry.unwrap();
    let summary = &checked.effects.item_effects[&main];
    assert_eq!(summary.escaping_effects.effects.iter().count(), 1);
    assert_eq!(summary.requested_actions.effects.iter().count(), 1);
}

#[test]
fn internal_generic_body_types_are_materialized_for_checked_callers() {
    let output = Frontend.check_project(ProjectInput::single_source(SourceInput::anonymous(
        r#"
module app;
type UserId = string;
flow boxed<T>(value: T) -> bool ![] {
    let box: Option<Array<T>> = Some([value]);
    return match box { Some(_) => true, None => false, };
}
flow main() -> bool ![] { return boxed<UserId>(UserId("checked")); }
"#,
    )));
    assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
    let checked = output.checked.unwrap();
    let argument = checked
        .types
        .generic_instantiations
        .values()
        .flat_map(|fact| &fact.type_bindings)
        .find_map(|(_, ty)| {
            matches!(
                checked.type_store.get(*ty),
                Some(etas_types::Type::Nominal(_))
            )
            .then_some(*ty)
        })
        .unwrap();
    assert!(checked.type_store.iter().any(|(_, ty)| match ty {
        etas_types::Type::Option(inner) =>
            checked.type_store.get(*inner) == Some(&etas_types::Type::Array(argument)),
        _ => false,
    }));
}

#[test]
fn an_unbounded_polymorphic_recursion_is_rejected_without_native_stack_exhaustion() {
    let mut source = SourceInput::anonymous(
        r#"
flow recur<T>(value: T) -> unit ![] { recur<Array<T>>([value]); }
flow main() -> unit ![] { recur<i32>(0); }
"#,
    );
    source.id = etas_core::SourceId(912);
    let output = Frontend.check_project(ProjectInput::single_source(source));
    assert!(output.checked.is_none());
    assert!(
        output
            .diagnostics
            .iter()
            .any(
                |diagnostic| diagnostic.severity == etas_core::Severity::Error
                    && diagnostic.message.contains("expansion depth")
                    && diagnostic.code
                        == etas_core::DiagnosticCode::Type(
                            etas_core::TypeDiagnosticCode::CompilerResourceLimit
                        )
                    && diagnostic.primary.span.source == etas_core::SourceId(912)
            ),
        "{:?}",
        output.diagnostics
    );
}

fn stdout_write() -> etas_effects::Effect {
    etas_effects::Effect::Action(etas_effects::ActionRef {
        tag: etas_effects::CONSOLE_TAG,
        action: etas_effects::CONSOLE_STDOUT_WRITE_ACTION,
    })
}

#[test]
fn returned_closure_uses_inferred_effects_of_captured_parameters() {
    let output = Frontend.check_project(ProjectInput::single_source(SourceInput::anonymous(
        r#"
module app.main;
flow compose(f: i32 -> i32, g: i32 -> i32) -> i32 -> i32 {
    return (value: i32) => f(g(value));
}
flow main() -> i32 {
    let double = (value: i32) => value * 2;
    let inc = (value: i32) => {
        perform Console::stdout_write("increment");
        return value + 1;
    };
    let pipeline = compose(double, inc);
    return pipeline(10);
}
"#,
    )));
    assert!(output.diagnostics.is_empty(), "{:#?}", output.diagnostics);
    let checked = output.checked.unwrap();
    let summary = &checked.effects.item_effects[&checked.entry.unwrap()];
    assert!(summary.requested_actions.effects.contains(&stdout_write()));
}

#[test]
fn agent_method_can_invoke_an_imported_standard_callback() {
    let output = Frontend.check_project(ProjectInput::single_source(SourceInput::anonymous(
        r#"
module app;
import std.io.println;
agent Worker() -> i32 { return 1; }
impl agent Worker {
    flow apply(action: (string) -> unit ![Error<IOError>]) -> unit
        ![Error<IOError>] { action("callback"); }
}
flow main(worker: Worker) -> i32 { worker.apply(println)?; return 42; }
"#,
    )));
    assert!(output.diagnostics.is_empty(), "{:#?}", output.diagnostics);
    let checked = output.checked.unwrap();
    let summary = &checked.effects.item_effects[&checked.entry.unwrap()];
    assert!(summary.requested_actions.effects.contains(&stdout_write()));
    assert!(summary.escaping_effects.is_empty());
}
