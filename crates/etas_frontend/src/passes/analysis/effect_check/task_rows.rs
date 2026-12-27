use crate::ProjectContext;
use etas_effects::pipeline::EffectRoundSession;
use etas_types::pipeline::finalize::task_rows::{
    TaskRowChanges, refine_task_value_rows_with_changes,
};

pub(super) fn refine(
    context: &mut ProjectContext,
    before: usize,
    early: Option<Vec<etas_types::ResolvedEffectRowInstantiation>>,
    rows_refined: bool,
    mut record: Option<&mut crate::session::effect_revision::Refinements>,
) -> Result<TaskRowChanges, String> {
    let hir = &context.hir.as_ref().expect("checked HIR").hir;
    let types = context.types.as_mut().expect("checked types");
    let solved = match early {
        Some(bindings) => bindings,
        None => EffectRoundSession::solved_task_rows(
            hir,
            types,
            &context
                .effect_pipeline_artifacts
                .as_ref()
                .expect("effect artifacts")
                .registry,
            &context
                .effects
                .as_ref()
                .expect("solved effects")
                .facts
                .generic_effect_rows,
        )?,
    };
    if let Some(record) = record.as_deref_mut() {
        record.record(before, types);
    }
    // The preceding refinement already closed aliases and consumers to
    // a fixed point. Only new bindings can change those checked facts.
    if rows_refined && solved.is_empty() {
        return Ok(TaskRowChanges::default());
    }
    let changes = refine_task_value_rows_with_changes(hir, types, &solved)?;
    if !changes.is_empty()
        && let Some(record) = record
    {
        record.changed(solved);
    }
    Ok(changes)
}
