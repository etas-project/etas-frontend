use crate::infer::semantics::publication::PublishedSummary;
use etas_hir_analysis::interprocedural::{CallGraph, SummarySolverResult};
use etas_utils::ConvergenceStatus;

use crate::EffectPipelineError;
use crate::diagnostic_anchor::{DiagnosticAnchor, materialize_effect_diagnostic};
use crate::facts::{EffectAnalysisOutput, EffectComponentConvergence, EffectConvergenceStatus};
use crate::infer::domain::{FrontendRejectionReason, InterpreterSupport};
use crate::infer::semantics::engine::EffectSemantics;
use crate::infer::unit::EffectUnit;

pub fn output_from_result(
    mut semantics: EffectSemantics<'_>,
    result: SummarySolverResult<EffectUnit, PublishedSummary>,
    capture_summaries: bool,
    round: Option<&mut crate::pipeline::EffectRound>,
) -> Result<(EffectAnalysisOutput, CallGraph<EffectUnit>), EffectPipelineError> {
    let SummarySolverResult {
        summaries: summary_store,
        convergence: solver_convergence,
        diagnostics: solver_diagnostics,
        call_graph,
    } = result;
    // The solver, capture and materialized views exchange the same
    // immutable rows. Only a later diagnostic correction detaches a row.
    let mut summaries = std::collections::BTreeMap::new();
    for (unit, row) in summary_store.into_summaries() {
        semantics.published.remove(&unit);
        let summary = row.into_shared();
        if capture_summaries {
            summaries.insert(unit, summary.clone());
        }
        semantics.inputs.unit_effects.insert(unit, summary);
    }
    for (unit, row) in std::mem::take(&mut semantics.published) {
        semantics
            .inputs
            .unit_effects
            .insert(unit, row.into_shared());
    }
    semantics.materialize_captured_callable_analyses()?;
    semantics.materialize_metadata_callable_analyses()?;
    let mut round = round;
    let measure_copies = semantics.callable_summaries.get_mut().metrics.enabled;
    if let Some(round) = round.as_deref_mut() {
        semantics.callable_summaries.get_mut().publish(round);
    }
    let hir = semantics.hir;
    let interprocedural_diagnostics = solver_diagnostics
        .into_iter()
        .map(|diagnostic| {
            let anchor = match &diagnostic {
                etas_hir_analysis::interprocedural::InterproceduralDiagnostic::InvalidCondensationGraph => {
                    DiagnosticAnchor::Project
                }
                etas_hir_analysis::interprocedural::InterproceduralDiagnostic::MissingBody { unit } => {
                    DiagnosticAnchor::Unit(*unit)
                }
                etas_hir_analysis::interprocedural::InterproceduralDiagnostic::MissingSummary { call, .. } => {
                    DiagnosticAnchor::Expr(*call)
                }
                etas_hir_analysis::interprocedural::InterproceduralDiagnostic::IterationLimitReached { component } => {
                    component.first().copied().map(DiagnosticAnchor::Unit).unwrap_or(DiagnosticAnchor::Project)
                }
            };
            materialize_effect_diagnostic(
                hir,
                etas_core::EffectDiagnosticCode::IncompleteEffectFacts,
                anchor,
                format!("interprocedural effect analysis failed: {diagnostic:?}"),
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    let (mut inputs, mut diagnostics) = semantics.into_parts()?;

    let unresolved_deferred = inputs
        .deferred_first_class_calls
        .iter()
        .map(|(unit, calls)| (*unit, calls.clone()))
        .collect::<Vec<_>>();
    for (unit, calls) in unresolved_deferred {
        let summary = inputs.unit_effects.get_or_default(unit);
        summary.support = InterpreterSupport::Rejected(FrontendRejectionReason::EscapedEffect);
        for call in calls {
            diagnostics.push(materialize_effect_diagnostic(
                hir,
                etas_core::EffectDiagnosticCode::IncompleteEffectFacts,
                DiagnosticAnchor::Expr(call),
                "first-class flow call requires a checked latent effect fact",
            )?);
        }
    }
    for (unit, calls) in &inputs.unresolved_parameter_calls {
        inputs.unit_effects.get_or_default(*unit).support =
            InterpreterSupport::Rejected(FrontendRejectionReason::EscapedEffect);
        for call in calls {
            diagnostics.push(materialize_effect_diagnostic(
                hir,
                etas_core::EffectDiagnosticCode::IncompleteEffectFacts,
                DiagnosticAnchor::Expr(*call),
                "first-class flow call requires a checked latent effect fact; an escaping row does not describe requested actions",
            )?);
        }
    }
    if measure_copies && let Some(round) = round {
        for (unit, original) in &summaries {
            if let Some(corrected) = inputs.unit_effects.shared().get(unit)
                && !std::sync::Arc::ptr_eq(original, corrected)
            {
                let mut both = etas_core::memory::MemoryVisitor::default();
                both.enqueue(original);
                both.enqueue(corrected);
                round.summary_duplicate_bytes += both.retained_bytes().saturating_sub(
                    etas_core::memory::MemoryFootprint::of(original).estimated_bytes(),
                );
            }
        }
    }
    diagnostics.extend(interprocedural_diagnostics);
    let convergence = solver_convergence
        .into_iter()
        .map(|component| EffectComponentConvergence {
            units: component.units,
            status: match component.status {
                ConvergenceStatus::Converged => EffectConvergenceStatus::Converged,
                ConvergenceStatus::IterationLimitReached => {
                    EffectConvergenceStatus::IterationLimitReached
                }
            },
            iterations: component.stats.iterations,
            changes: component.stats.changes,
        })
        .collect();
    Ok((
        EffectAnalysisOutput {
            summaries,
            inputs,
            diagnostics,
            convergence,
        },
        call_graph,
    ))
}
