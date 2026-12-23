use etas_core::SourceId;
use etas_frontend::{Frontend, ProjectInput, ProjectOutput, SourceInput, SourceKind};

fn check(sources: &[&str]) -> ProjectOutput {
    let mut input = ProjectInput::single_source(SourceInput::anonymous(""));
    input.sources = sources
        .iter()
        .enumerate()
        .map(|(index, text)| SourceInput {
            id: SourceId(index as u32 + 1),
            path: None,
            text: (*text).into(),
            kind: SourceKind::SourceProjectFile,
        })
        .collect();
    Frontend.check_project(input)
}

const MODEL: &str = r#"
module app.model;
public type Cell<T> = { private internal: T, exposed: T };
public flow make(value: i32) -> Cell<i32> ![] { return Cell<i32> { internal = value, exposed = value }; }
"#;
const READ: &str = r#"
module app.model;
public flow read(cell: Cell<i32>) -> i32 ![] { return cell.internal; }
"#;

#[test]
fn reads_respect_module_identity_across_source_parts() {
    let output = check(&[
        MODEL,
        READ,
        r#"
module app.main;
import app.model.{make, read};
public flow main(args: Array<string>) -> i32 ![] {
    let cell = make(42);
    return cell.exposed - read(cell);
}
"#,
    ]);
    assert!(output.checked.is_some(), "{:?}", output.diagnostics);
}

#[test]
fn inaccessible_segments_are_checked_after_generic_inference() {
    for access in [
        "cell.internal",
        "make(42).internal",
        "wrapped.cell.internal",
    ] {
        let output = check(&[
            MODEL,
            &format!(
                r#"
module app.main;
import app.model.{{Cell, make}};
type Wrapper = {{ cell: Cell<i32> }};
public flow main(args: Array<string>) -> i32 ![] {{
    let cell = make(42);
    let wrapped = Wrapper {{ cell = cell }};
    return {access};
}}
"#
            ),
        ]);
        assert!(
            output.checked.is_none()
                && output
                    .diagnostics
                    .iter()
                    .any(|d| d.message.contains("internal")
                        && d.message.contains("private to its defining module")),
            "{access}: {:?}",
            output.diagnostics
        );
    }
}
