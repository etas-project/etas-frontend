use etas_frontend::{Frontend, ProjectInput, SourceInput};

#[test]
fn generic_record_preserves_captured_receiver_through_scoped_task() {
    let output = Frontend.check_project(ProjectInput::single_source(SourceInput::anonymous(
        include_str!("fixtures/issue_113.es"),
    )));
    assert!(output.diagnostics.is_empty(), "{:#?}", output.diagnostics);
    let checked = output.checked.expect("checked generic task composition");
    let summary = &checked.effects.item_effects[&checked.entry.unwrap()];
    assert!(summary.escaping_effects.is_empty(), "{summary:#?}");
}
