use etas_core::{DiagnosticCode, EffectDiagnosticCode};
use etas_frontend::{Frontend, ProjectInput, SourceInput};

fn check(source: &str) -> etas_frontend::ProjectOutput {
    Frontend.check_project(ProjectInput::single_source(SourceInput::anonymous(source)))
}

#[test]
fn secret_type_and_effect_resolve_independently_of_declaration_order() {
    let identity = "flow identity(value: Secret<i32>) -> Secret<i32> ![] { return value; }";
    let constraint = "spec NoSecrets: trace = -Secret;";
    for declarations in [
        format!("{identity}\n{constraint}"),
        format!("{constraint}\n{identity}"),
    ] {
        let output = check(&format!(
            "module main; import std.security.trust.Secret; {declarations}\nflow protected(value: Secret<i32>) -> Secret<i32> ![] ~ NoSecrets {{ return identity(value); }}\nflow main() -> unit ![] {{ return; }}"
        ));
        assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
        assert!(output.checked.is_some());
    }
}

#[test]
fn broad_secret_trace_constraint_rejects_a_real_secret_action() {
    let output = check(
        r#"
module main;
import std.secret.{SecretError, SecretKey};
import std.security.trust.Secret;
type ApiKey;
spec NoSecrets: trace = -Secret;
flow identity(value: Secret<i32>) -> Secret<i32> ![] { return value; }
flow protected(key: SecretKey<ApiKey>) -> unit ![Error<SecretError>] ~ NoSecrets {
    std.secret.read(key);
    return;
}
flow main() -> unit ![] { return; }
"#,
    );
    assert!(
        output.diagnostics.iter().any(|diagnostic| diagnostic.code
            == DiagnosticCode::Effect(EffectDiagnosticCode::TraceSpecDenied)),
        "{:?}",
        output.diagnostics
    );
    assert!(
        !output.diagnostics.iter().any(|diagnostic| diagnostic.code
            == DiagnosticCode::Effect(EffectDiagnosticCode::IncompleteEffectFacts)),
        "{:?}",
        output.diagnostics
    );
    assert!(output.checked.is_none());
}

#[test]
fn secret_constructor_and_lexical_shadowing_are_not_effect_lookups() {
    let output = check(
        r#"
module main;
import std.security.trust.Secret;
spec NoSecrets: trace = -Secret;
flow wrap(value: i32) -> Secret<i32> ![] ~ NoSecrets { return Secret(value); }
flow main() -> i32 ![] {
    let Secret = 42;
    let hidden = wrap(Secret);
    return Secret;
}
"#,
    );
    assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
    assert!(output.checked.is_some());
}

#[test]
fn implicit_imports_do_not_leak_standard_support_types_or_compiler_effects() {
    for ty in [
        "Secret<i32>",
        "Store<string, string>",
        "Conversation",
        "Task<i32, ![]>",
        "OrderedMap<string, string>",
    ] {
        let output = check(&format!(
            "module app; flow inspect(x: {ty}) -> unit {{ return; }} flow main() -> unit {{ return; }}"
        ));
        assert!(output.checked.is_none(), "{ty} leaked from the prelude");
        assert!(
            output
                .diagnostics
                .iter()
                .any(|d| d.message.contains("unresolved name")),
            "{ty}: {:?}",
            output.diagnostics
        );
    }
    let output = check("module app; flow main() -> unit ![Code] { return; }");
    assert!(output.checked.is_none(), "Code must require an import");
}

#[test]
fn explicit_code_import_participates_in_bare_action_resolution() {
    let body = r#"
effect Review { action check(tag: string) -> bool; }
flow main() -> bool {
    return perform check("tag") with { check(tag) => tag == "tag"; };
}
"#;
    let output = check(&format!("module app; {body}"));
    assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
    assert!(output.checked.is_some());
    let output = check(&format!("module app; import std.effects.Code; {body}"));
    assert!(
        output
            .diagnostics
            .iter()
            .any(|d| d.message.contains("ambiguous action `check`")),
        "{:?}",
        output.diagnostics
    );
    assert!(output.checked.is_none());
}
