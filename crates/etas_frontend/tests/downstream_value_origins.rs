use etas_frontend::{Frontend, ProjectInput, SourceInput};

#[test]
fn generic_spec_preserves_existential_returned_by_its_witness() {
    let output = Frontend.check_project(ProjectInput::single_source(SourceInput::anonymous(
        r#"
spec Rows { flow text(self) -> string ![]; }
type Native = {};
impl Native ~ Rows { flow text(self) -> string { return "checked"; } }
type View = { source: ? ~ Rows };
spec Lookup { flow get(self) -> Option<View> ![]; }
type Cache = { view: View };
impl Cache ~ Lookup { flow get(self) -> Option<View> { return Some(self.view); } }
flow display<S ~ Lookup>(source: S) -> string {
    return match source.get() { Some(view) => view.source.text(), None() => "" };
}
flow main() -> i32 {
    let source = Cache { view = View { source = Native {} } };
    if display(source) != "checked" { abort("missing returned witness"); }
    return 0;
}
"#,
    )));
    assert!(output.diagnostics.is_empty(), "{:#?}", output.diagnostics);
    assert!(output.checked.is_some());
}

#[test]
fn readonly_generic_helper_observes_committed_agent_payload() {
    let output = Frontend.check_project(ProjectInput::single_source(SourceInput::anonymous(
        r#"
spec Rows { flow text(self) -> string ![]; }
type Native = {};
impl Native ~ Rows { flow text(self) -> string { return "checked"; } }
type View = { source: ? ~ Rows };
spec Lookup { flow get(self) -> Option<View> ![]; }
agent Cache = { view: Option<View> };
impl Cache { flow put(var self, view: View) -> unit { self.view = Some(view); } }
impl Cache ~ Lookup { flow get(self) -> Option<View> { return self.view; } }
flow display<S ~ Lookup>(source: S) -> string {
    return match source.get() { Some(view) => view.source.text(), None() => "" };
}
flow main() -> i32 {
    let source = Cache { view = Some(View { source = Native {} }) };
    source.put(View { source = Native {} });
    if display(source) != "checked" { abort("missing committed witness"); }
    return 0;
}
"#,
    )));
    assert!(output.diagnostics.is_empty(), "{:#?}", output.diagnostics);
    assert!(output.checked.is_some());
}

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
