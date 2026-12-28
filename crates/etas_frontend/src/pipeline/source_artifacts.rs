use super::passes::project_pipeline_for_source_build;
use crate::{
    ProjectContext, ProjectInput, SourceInput, SourceKind,
    optimization::OptimizationPlan,
    passes::{
        LowerModuleItemsPass, NormalizeModuleImportsPass, RetainDefinitionSourcesPass,
        artifacts::{
            COMPACT_SOURCE_DECLARATIONS, DEFINITION_SOURCES, PARSED_SOURCE_SET,
            PENDING_MODULE_SYNTAX,
        },
    },
};
use etas_core::SourceId;
use etas_utils::{Pass, PassControl, PassManager, Pipeline, PipelineConfig};

fn check_source_lifetime(compact: bool) {
    let source = |id, name: &str, text: &str| SourceInput {
        id: SourceId(id),
        path: Some(format!("app/{name}.es").into()),
        kind: SourceKind::SourceProjectFile,
        text: text.into(),
    };
    let mut input = ProjectInput::single_source(source(
        0,
        "main",
        "module app.main; import app.ops.{value}; public flow main() -> i32 { return value(); }",
    ));
    input.sources.push(source(
        1,
        "ops",
        "module app.ops; public flow value() -> i32 { return 7; }",
    ));
    input.project_root = ".".into();
    let mut context = ProjectContext::new(input);
    context.for_fir = compact;
    let plan = OptimizationPlan::from_options(&context.input.options);
    let mut pipeline =
        project_pipeline_for_source_build(&plan, super::passes::BodySchedule::Standard, compact);
    let mut manager = PassManager::with_config(
        PipelineConfig::default().stop_after("RetainDefinitionSourcesPass"),
    );
    let run = manager.run_pipeline(&mut pipeline, &mut context);
    assert!(
        matches!(run.control, PassControl::Stop),
        "{:?}",
        run.control
    );
    assert!(
        context.definition_sources.is_some(),
        "{:?}",
        context.diagnostics
    );

    let predeclare = run
        .records
        .iter()
        .find(|r| r.pass == "PredeclareProjectSymbolsPass")
        .unwrap();
    assert!(predeclare.produced.contains(PENDING_MODULE_SYNTAX));
    assert_eq!(
        predeclare.produced.contains(COMPACT_SOURCE_DECLARATIONS),
        compact
    );
    assert_eq!(predeclare.invalidated.contains(PARSED_SOURCE_SET), compact);

    let mut parts = run
        .records
        .iter()
        .filter(|r| r.pass == "LowerModuleItemsPass");
    let first = parts.next().unwrap();
    let last = parts.next_back().expect("second module part");
    assert!(!first.invalidated.contains(PENDING_MODULE_SYNTAX));
    assert!(last.invalidated.contains(PENDING_MODULE_SYNTAX));
    assert!(
        LowerModuleItemsPass
            .descriptor()
            .requires
            .contains(PENDING_MODULE_SYNTAX)
    );

    let requires = RetainDefinitionSourcesPass { compact }
        .descriptor()
        .requires;
    assert_eq!(requires.contains(COMPACT_SOURCE_DECLARATIONS), compact);
    assert_eq!(requires.contains(PARSED_SOURCE_SET), !compact);
    let retained = run.records.last().unwrap();
    assert!(retained.produced.contains(DEFINITION_SOURCES));
    assert_eq!(
        retained.invalidated.contains(COMPACT_SOURCE_DECLARATIONS),
        compact
    );
    assert!(context.fir_source_declarations.is_none());
    assert_eq!(context.parsed_sources.is_empty(), compact);
    assert_eq!(
        manager.available_artifacts().contains(PARSED_SOURCE_SET),
        !compact
    );

    // Continue with the same artifact ledger. Even a full project cannot
    // re-enter per-part lowering after the final part has been consumed.
    let mut late = Pipeline::new("late_module_reader").pass(NormalizeModuleImportsPass);
    let PassControl::Failed(failure) =
        manager.run_nested_pipeline(&mut late, &mut context, first.unit)
    else {
        panic!("accepted a retired module part");
    };
    assert_eq!(failure.missing_artifact, Some(PENDING_MODULE_SYNTAX));

    let mut wrong = Pipeline::new("wrong_source_reader")
        .pass(RetainDefinitionSourcesPass { compact: !compact });
    let PassControl::Failed(failure) = manager.run_nested_pipeline(&mut wrong, &mut context, None)
    else {
        panic!("accepted a source representation absent from this pipeline");
    };
    assert_eq!(
        failure.missing_artifact,
        Some(if compact {
            PARSED_SOURCE_SET
        } else {
            COMPACT_SOURCE_DECLARATIONS
        })
    );
}

#[test]
fn full_project_keeps_parsed_sources_after_lowering() {
    check_source_lifetime(false);
}

#[test]
fn fir_retires_parsed_sources_then_compact_declarations() {
    check_source_lifetime(true);
}
