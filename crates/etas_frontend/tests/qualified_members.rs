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
