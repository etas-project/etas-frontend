use etas_hir_analysis::interprocedural::{CallGraph, SummarySolver};
use std::collections::HashSet;
use std::time::Instant;

use crate::{EffectPipelineError, EffectUnit, facts::EffectAnalysisOutput};

use super::{input::EffectAnalysisInput, output::output_from_result};
use crate::infer::semantics::{
    engine::{EffectIndexes, EffectSemantics},
    type_queries::EffectTypeQueries,
};

pub fn run_effect_analysis<'a>(
    mut input: EffectAnalysisInput<'a>,
    units: &[EffectUnit],
    control: Option<&'a dyn etas_utils::PipelineExecutionControl>,
    mut session: Option<&mut crate::pipeline::EffectRoundSession>,
    capture_summaries: bool,
) -> Result<(EffectAnalysisOutput, CallGraph<EffectUnit>), EffectPipelineError> {
    let _fingerprints = crate::infer::domain::TraceFingerprintScope::enter();
    let mut dirty = HashSet::new();
    let mut relink = HashSet::new();
    let initial = input.clone();
    let type_queries = std::rc::Rc::new(EffectTypeQueries::default());
    let mut previous = session.as_deref_mut().and_then(|s| {
        s.current.affected_units = units.len();
        let resumed = s
            .retry
            .take()?
            .resume(&mut input, units, &mut dirty, &type_queries);
        s.current.reused_provenance = input.memory_provenance.solved().is_some();
        resumed
    });
    let imports = session
        .as_deref_mut()
        .map(|s| {
            std::mem::take(&mut s.revision_imports)
                .into_iter()
                .map(|(unit, summary)| {
                    (
                        unit,
                        crate::infer::semantics::publication::PublishedSummary::from(summary),
                    )
                })
                .collect::<std::collections::HashMap<_, _>>()
        })
        .unwrap_or_default();
    let mut output = None;
    let mut query_cache = Default::default();
    let profiling = session.as_deref().is_some_and(|s| s.profile_queries);
    let analysis_units = std::sync::Arc::new(
        units
            .iter()
            .copied()
            .chain(imports.keys().copied())
            .collect::<std::collections::BTreeSet<_>>(),
    );
    let started = Instant::now();
    let indexes = EffectIndexes::new(&input, control).map_err(EffectPipelineError::Interrupted)?;
    if let Some(session) = session.as_deref_mut() {
        session.current.indexes_ns += started.elapsed().as_nanos() as u64;
    }
    let solved = etas_utils::FixpointEngine::default().try_solve(input, |input| {
        if let Some(control) = control {
            control
                .checkpoint()
                .map_err(EffectPipelineError::Interrupted)?;
        }
        let mut phase = Instant::now();
        let mut semantics = EffectSemantics::with_transfers(
            input.clone(),
            &indexes,
            type_queries.clone(),
            std::mem::take(&mut query_cache),
            previous.as_mut().map(|(t, _)| t),
        );
        if let Some(session) = session.as_deref_mut() {
            session.current.indexes_ns += phase.elapsed().as_nanos() as u64;
        }
        phase = Instant::now();
        semantics.analysis_units = analysis_units.clone();
        semantics.relink = std::mem::take(&mut relink);
        semantics.query_control = control;
        semantics.callable_summaries.get_mut().metrics.enabled = profiling;
        let first = previous.is_none() && imports.is_empty();
        let mut cached = previous.take().map(|(prior, solved)| {
            semantics.summary_changes.previous = semantics.reuse_clean(prior, &dirty);
            solved
        });
        if cached.is_none() && !imports.is_empty() {
            // Keep immutable boundary vertices in the graph so ordinary
            // discovery and SCC checks run for every edited component.
            use etas_hir_analysis::interprocedural::{
                ComponentConvergence, SummarySolverResult, SummaryStore,
            };
            let mut call_graph = CallGraph::new();
            let mut summaries = SummaryStore::new();
            let mut convergence = Vec::new();
            for (&unit, summary) in &imports {
                call_graph.add_unit(unit);
                summaries.insert(unit, summary.clone());
                semantics.published.insert(unit, summary.clone());
                convergence.push(ComponentConvergence {
                    units: vec![unit],
                    status: etas_utils::ConvergenceStatus::Converged,
                    stats: etas_utils::FixpointStats {
                        iterations: 0,
                        changes: 0,
                    },
                });
            }
            dirty.extend(units.iter().filter_map(|u| u.owner()));
            cached = Some(SummarySolverResult {
                summaries,
                call_graph,
                convergence,
                diagnostics: Vec::new(),
            });
        }
        let result = SummarySolver::default()
            .solve_partitioned(
                units.iter().copied().chain(imports.keys().copied()),
                &mut semantics,
                cached,
                |unit| first || unit.owner().is_some_and(|item| dirty.contains(&item)),
                &|| control.map_or(Ok(()), |control| control.checkpoint()),
                |semantics, graph, components| {
                    if let Some(session) = session.as_deref_mut() {
                        session.current.discovery_ns += phase.elapsed().as_nanos() as u64;
                    }
                    phase = Instant::now();
                    if !first {
                        return Ok(Vec::new());
                    }
                    let mut stats = super::parallel::Stats::default();
                    let batches = super::parallel::solve(
                        input, &indexes, semantics, graph, components, control, &mut stats,
                    )?;
                    if let Some(session) = session.as_deref_mut() {
                        session.current.parallel_solve_ns +=
                            phase.elapsed().as_nanos() as u64 - stats.serial_ns;
                        session.current.serial_solve_ns += stats.serial_ns;
                        session.current.peak_wave_units =
                            session.current.peak_wave_units.max(stats.peak_wave_units);
                        session.current.peak_wave_imports = session
                            .current
                            .peak_wave_imports
                            .max(stats.peak_wave_imports);
                        session.current.shared_imports += stats.shared_imports;
                        session.current.parallel_candidates += stats.candidates;
                        session.current.parallel_rejected_cost += stats.cost;
                        session.current.parallel_rejected_dependency += stats.dependency;
                        session.current.parallel_rejected_semantics += stats.semantics;
                        session.current.parallel_waves += stats.waves;
                        session.current.parallel_pending_after_narrow += stats.pending_after_narrow;
                        session.current.parallel_attempted += stats.attempted;
                        session.current.parallel_rejected_isolation += stats.rejected;
                        session.current.serial_ready_components += stats.serial_ready;
                        session.current.parallel_components +=
                            stats.attempted - stats.rejected - stats.serial_ready;
                    }
                    phase = Instant::now();
                    Ok(batches)
                },
            )
            .map_err(EffectPipelineError::Interrupted)?;
        if let Some(session) = session.as_deref_mut() {
            session.current.serial_solve_ns += phase.elapsed().as_nanos() as u64;
            session.current.sweeps += 1;
            for component in &result.convergence {
                session.current.max_component_units = session
                    .current
                    .max_component_units
                    .max(component.units.len());
                if component.units.iter().all(|u| imports.contains_key(u)) {
                    continue;
                }
                if first
                    || component
                        .units
                        .iter()
                        .any(|unit| unit.owner().is_some_and(|item| dirty.contains(&item)))
                {
                    session.current.solved_components += 1;
                } else {
                    session.current.reused_components += 1;
                    if session.current.sweeps == 1 {
                        session.current.reused_from_previous_round += 1;
                    }
                }
            }
        }
        semantics.select_reader(None);
        if let Some(interruption) = semantics
            .callable_summaries
            .borrow_mut()
            .interruption
            .take()
        {
            return Err(EffectPipelineError::Interrupted(interruption));
        }
        phase = Instant::now();
        let changed = std::mem::take(&mut semantics.summary_changes).finish(&semantics.published);
        let mut delta = super::delta::EffectDelta::publish(input, &semantics, changed);
        delta.callbacks(&semantics, &indexes);
        let mut causes = profiling.then(super::dependencies::Causes::default);
        let stable_inputs =
            delta.changed_inputs() == 0 && !semantics.dependencies.pending_recipes();
        let only_origins = delta.only_value_origins();
        if let Some(session) = session.as_deref_mut() {
            session.current.changed_facts += delta.changed_inputs() + delta.summaries.len();
            delta.record_outcomes(input.hir, &mut session.current);
        }
        // No changed input and no summary notification can affect this sweep.
        // In particular, do not rebuild the invalidation closure at convergence.
        let pending_summaries = if stable_inputs && delta.summaries.is_empty() {
            false
        } else {
            let (next_dirty, pending, refresh) = semantics.dependencies.invalidated(
                delta,
                input,
                &result.call_graph,
                &dirty,
                &result.convergence,
                causes.as_mut(),
            );
            relink = refresh;
            dirty = next_dirty;
            pending
        };
        if let Some(session) = session.as_deref_mut() {
            session.current.delta_ns += phase.elapsed().as_nanos() as u64;
        }
        // An unread local value origin used to force a final empty sweep:
        // the graph, every transfer, and every summary were simply reused.
        // Publish the new origins for output queries and finish immediately.
        if !pending_summaries
            && (stable_inputs
                || (only_origins && dirty.is_empty() && result.diagnostics.is_empty()))
        {
            semantics.call_results = input.call_results.clone();
            phase = Instant::now();
            if let Some(session) = session.as_deref_mut() {
                if result.diagnostics.is_empty()
                    && semantics.ready_for_refinement()
                    && session.try_task_refinement(input, &semantics.generic_effect_rows.borrow())
                {
                    semantics
                        .callable_summaries
                        .get_mut()
                        .publish(&mut session.current);
                    session.current.callable_index_builds += indexes.callable_index_builds();
                    session.current.descriptor_graphs_validated +=
                        indexes.descriptor_graphs_validated();
                    session.retry = super::retry::Retry::capture(
                        &mut semantics,
                        input,
                        &initial,
                        units,
                        std::borrow::Cow::Owned(result),
                    );
                    session.current.materialize_ns += phase.elapsed().as_nanos() as u64;
                    return Err(EffectPipelineError::TaskRowRefinementRequired);
                }
                if session.save_revision || session.checking_slice {
                    session.revision_barriers = semantics
                        .dependencies
                        .revision_barriers(input, &result.call_graph);
                }
                session.retry = super::retry::Retry::capture(
                    &mut semantics,
                    input,
                    &initial,
                    units,
                    std::borrow::Cow::Borrowed(&result),
                );
            }
            output = Some((semantics, result, phase));
            return Ok(false);
        }
        if !result.diagnostics.is_empty() {
            dirty.extend(
                result
                    .call_graph
                    .units()
                    .into_iter()
                    .filter_map(EffectUnit::owner),
            );
        }
        if let Some(session) = session.as_deref_mut() {
            session.current.invalidated_owners += dirty.len();
            if let Some(causes) = causes {
                semantics.dependencies.record_invalidations(
                    &mut session.current,
                    &dirty,
                    causes,
                    !result.diagnostics.is_empty(),
                );
            }
        }
        query_cache = semantics.callable_summaries.get_mut().next_sweep();
        previous = Some((semantics.take_transfers(), result));
        Ok(true)
    })?;
    if solved.status != etas_utils::ConvergenceStatus::Converged {
        return Err(EffectPipelineError::AnalysisDidNotConverge {
            stage: crate::EffectStage::SolveSummaries,
            iterations: solved.stats.iterations,
        });
    }
    let (mut semantics, result, phase) =
        output.ok_or(EffectPipelineError::MissingStageArtifact {
            stage: crate::EffectStage::SolveSummaries,
            artifact: "converged effect analysis",
        })?;
    // Any retry now owns its dependency graph. Retire the solver's input
    // versions and reverse edges before constructing the full node tables.
    let parameters = solved.value.parameter_effects.clone();
    drop((solved, initial, type_queries, imports, analysis_units));
    semantics.dependencies = Default::default();
    semantics.inputs.inferred_parameter_effects = std::sync::Arc::unwrap_or_clone(parameters);
    let materialized = output_from_result(
        semantics,
        result,
        capture_summaries,
        session.as_deref_mut().map(|s| &mut s.current),
    );
    if let Some(session) = session {
        session.current.materialize_ns += phase.elapsed().as_nanos() as u64;
        session.current.callable_index_builds += indexes.callable_index_builds();
        session.current.descriptor_graphs_validated += indexes.descriptor_graphs_validated();
    }
    materialized
}
