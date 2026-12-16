//! Independent sink SCCs can solve before the serial sweep. A component
//! with cross-owner captures, late binding or shared evidence stays serial.
use etas_hir::{HirExpr, HirFlowBody, HirItem};
use etas_hir_analysis::interprocedural::{CallGraph, SummarySolver, SummarySolverResult};
use etas_utils::{PipelineExecutionControl, PipelineInterruption};
use std::collections::HashSet;
use std::sync::Arc;

use super::EffectAnalysisInput;
use crate::infer::semantics::{
    engine::{EffectIndexes, EffectSemantics},
    type_queries::EffectTypeQueries,
};
use crate::{EffectSummary, EffectUnit};

pub(crate) fn solve<'a>(
    input: &EffectAnalysisInput<'a>,
    indexes: &EffectIndexes,
    semantics: &mut EffectSemantics<'_>,
    graph: &CallGraph<EffectUnit>,
    components: &[Vec<EffectUnit>],
    control: Option<&'a dyn PipelineExecutionControl>,
) -> Result<Vec<SummarySolverResult<EffectUnit, EffectSummary>>, PipelineInterruption> {
    let workers = crate::pipeline::effect_workers();
    if workers < 2 || components.len() < 64 || !input.frozen_calls.is_empty() {
        return Ok(Vec::new());
    }
    let mut excluded = HashSet::new();
    for unit in semantics.analysis_units.iter() {
        if !matches!(unit, EffectUnit::Item(_)) {
            excluded.extend(unit.owner());
        }
    }
    let index = input.hir.index();
    for (id, expr) in input.hir.exprs.iter() {
        let allowed = match expr {
            HirExpr::Call { .. } => input.types.facts.source_flow_calls.contains_key(&id),
            HirExpr::MethodCall { .. }
            | HirExpr::SpecMethodCall { .. }
            | HirExpr::Perform { .. }
            | HirExpr::Infer { .. }
            | HirExpr::Handle { .. }
            | HirExpr::Handler { .. }
            | HirExpr::Lambda { .. }
            | HirExpr::Reflect(_) => false,
            _ => true,
        };
        if !allowed {
            excluded.extend(index.expr_item.get(&id));
        }
    }
    let candidates = components
        .iter()
        .filter(|component| {
            component.iter().all(|unit| {
                let EffectUnit::Item(item) = unit else {
                    return false;
                };
                let HirItem::Flow(flow) = &input.hir.items[*item] else {
                    return false;
                };
                !excluded.contains(item)
                    && flow.type_params.is_empty()
                    && matches!(flow.body, HirFlowBody::Block(_) | HirFlowBody::Expr { .. })
                    && graph
                        .dependencies(*unit)
                        .iter()
                        .all(|target| component.contains(target))
            })
        })
        .collect::<Vec<_>>();
    // Amortize worker-local lookup indexes and trace caches.
    let workers = workers.min(candidates.len() / 16);
    if workers < 2 {
        return Ok(Vec::new());
    }
    let shapes = &semantics.latent_type_shapes;
    let units = &semantics.analysis_units;
    let batches = std::thread::scope(|scope| {
        let mut handles = Vec::new();
        for chunk in candidates.chunks(candidates.len().div_ceil(workers)) {
            let worker = std::thread::Builder::new()
                .stack_size(8 << 20)
                .spawn_scoped(scope, move || {
                    let _fingerprints = crate::infer::domain::TraceFingerprintScope::enter();
                    let checkpoint = || control.map_or(Ok(()), |control| control.checkpoint());
                    checkpoint()?;
                    let mut worker = EffectSemantics::from_input(
                        input.clone(),
                        indexes,
                        EffectTypeQueries::read_only().into(),
                    );
                    worker.latent_type_shapes = Arc::clone(shapes);
                    worker.analysis_units = Arc::clone(units);
                    worker.query_control = control;
                    let units = chunk.iter().flat_map(|c| c.iter().copied());
                    let owners = units
                        .clone()
                        .filter_map(EffectUnit::owner)
                        .collect::<HashSet<_>>();
                    let result = SummarySolver::default().solve_incremental(
                        units,
                        &mut worker,
                        None,
                        |_| true,
                        &checkpoint,
                    )?;
                    worker.select_reader(None);
                    if let Some(error) = worker.callable_summaries.borrow_mut().interruption.take()
                    {
                        return Err(error);
                    }
                    if !result.diagnostics.is_empty()
                        || !worker.independent(&owners)
                        || result.convergence.len() != chunk.len()
                        || result
                            .call_graph
                            .units()
                            .iter()
                            .any(|&u| result.call_graph.dependencies(u) != graph.dependencies(u))
                    {
                        return Ok(None);
                    }
                    Ok(Some((worker.take_transfers(), result)))
                });
            // Resource pressure can reduce parallelism without changing the solve.
            if let Ok(handle) = worker {
                handles.push(handle);
            }
        }
        handles
            .into_iter()
            .map(|handle| handle.join().expect("effect worker panicked"))
            .collect::<Result<Vec<_>, PipelineInterruption>>()
    })?;
    Ok(batches
        .into_iter()
        .flatten()
        .map(|(transfers, result)| {
            semantics.merge_independent(transfers);
            result
        })
        .collect())
}
