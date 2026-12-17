use etas_frontend::{Frontend, ProjectInput, SourceInput};

fn check(source: &str) -> etas_frontend::ProjectOutput {
    Frontend.check_project(ProjectInput::single_source(SourceInput::anonymous(
        format!("module app.syntax;\n{source}\nflow main(args: Array<string>) -> i32 = 0;"),
    )))
}

const DECLARATIONS: &str = r#"
effect Review { action check(text: string) -> bool; }
enum Answer { Yes, No }
type Boxed = { value: i32 };
impl Boxed {
    public flow make(value: i32) -> Boxed = Boxed { value }
    public flow get(self) -> i32 = self.value;
}
"#;

#[test]
fn qualified_members_and_value_access_coexist() {
    let output = check(&format!(
        r#"{DECLARATIONS}
flow review(text: string) -> bool ![Review] = perform Review::check(text);
flow run() -> i32 ![] {{
    let ok = review("draft") with {{ Review::check(text) => {{ resume true; }} }};
    let answer = if ok {{ Answer::Yes }} else {{ Answer::No }};
    let box = Boxed::make(7);
    return match answer {{ Answer::Yes => box.get(), Answer::No => 0 }};
}}
"#
    ));
    assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
}

#[test]
fn obsolete_dotted_members_are_rejected() {
    for item in [
        "flow f() -> bool ![Review] = perform Review.check(\"x\");",
        "flow f() -> bool = perform check(\"x\") with { Review.check(s) => { resume true; } };",
        "flow f() -> bool ![Review.check] = perform Review::check(\"x\");",
        "flow f() -> Answer = Answer.Yes;",
        "flow f(a: Answer) -> i32 = match a { Answer.Yes => 1, Answer::No => 0 };",
        "flow f() -> Boxed = Boxed.make(0);",
        r#"flow f() -> string = std.text::join(["a", "b"], ",");"#,
    ] {
        let output = check(&format!("{DECLARATIONS}\n{item}"));
        assert!(
            output.diagnostics.iter().any(|d| d.message.contains("::")),
            "{item}: {:?}",
            output.diagnostics
        );
    }
}

#[test]
fn cons_stays_right_associative_for_values_and_patterns() {
    let output = check(
        r#"
flow prepend(a: i32, b: i32, rest: List<i32>) -> List<i32> = a::b::rest;
flow first(xs: List<i32>) -> i32 = match xs { h::t => h, [] => 0 };
"#,
    );
    assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
}

#[test]
fn grouped_arrow_rows_and_contextual_literals() {
    let output = check(
        r#"
flow make() -> ((i32, i32) -> i32 ![]) ![] = (a, b: i32) => a + b;
flow count(x: i32) ![] {
    let scalar: i32 = {x};
    let record = {x,};
    let pair = (x,);
    let values: Array<i32> = [scalar];
    let more: List<i32> = [record.x;];
    return make()(scalar, record.x);
}
"#,
    );
    assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
}

#[test]
fn ungrouped_second_effect_row_is_rejected() {
    let output = check("flow maker() -> i32 -> i32 ![] ![] = x => x;");
    assert!(
        output
            .diagnostics
            .iter()
            .any(|d| d.message.contains("group the returned arrow"))
    );
}

#[test]
fn contracts_and_reflection_require_member_syntax() {
    for item in [
        "spec Guard: trace = +Review.check;",
        "flow f(@inject(Review.check) x: bool) -> bool = x;",
        "flow f() -> unit { let method = ^Boxed.make; }",
        "spec S { flow get(self) -> i32; } flow f(x: Boxed) -> i32 = x::S.get();",
    ] {
        let output = check(&format!("{DECLARATIONS}\n{item}"));
        assert!(
            output.diagnostics.iter().any(|d| d.message.contains("::")),
            "{item}: {:?}",
            output.diagnostics
        );
    }
}

#[test]
fn explicit_owner_arguments_are_independent_from_method_arguments() {
    let source = r#"
type Bucket<T> = { value: T };
impl Bucket<T> {
    public flow make<U>(value: T, tag: U) -> Bucket<T> = Bucket { value };
}
flow f() -> i32 = Bucket<i32>::make<bool>(3, true).value;
"#;
    let output = check(source);
    assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
    let wrong_owner = check(&source.replace("Bucket<i32>::", "Bucket<string>::"));
    assert!(wrong_owner.checked.is_none());
}

#[test]
fn agent_method_contexts_in_nested_type_arguments() {
    let output = check(
        r#"
agent Writer = {};
impl Writer {
    public flow run(self) -> string {
        return handle (perform infer<string>(Prompt::new())) with {
            Agentic::step<Writer::run, string>(history, schema) => {
                let step: std.agent.StepResult<Writer::run, string> =
                    perform Agentic::step<Writer::run, string>(history, schema);
                resume step;
            };
        };
    }
}
flow nested(
    step: Result<std.agent.StepResult<Writer::run, string>, std.runtime.error.BudgetExceeded>,
    tools: Array<std.agent.ToolResult<Writer::run>>
) -> unit {}
"#,
    );
    assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
}

#[test]
fn inferred_action_result_fields_inside_retry() {
    let output = check(
        r#"
import std.runtime.limits.Attempts;
agent Writer = {};
impl Writer {
    public flow run(self) -> string {
        return handle (perform infer<string>(Prompt::new())) with {
            Agentic::step<Writer::run, string>(history, schema) => {
                @limits([Attempts(1)]) retry {
                    let step = perform Agentic::step<Writer::run, string>(history, schema);
                    let usage = step.usage;
                    match step.decision {
                        std.agent.StepDecision::Stopped(_) => { finish "stopped"; },
                        _ => { resume step; },
                    }
                }
                abort("missing step")
            };
        };
    }
}
"#,
    );
    assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
}
