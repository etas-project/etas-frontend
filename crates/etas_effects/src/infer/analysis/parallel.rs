//! Independent sink SCCs can solve before the serial sweep. A component
//! with cross-owner captures, late binding or shared evidence stays serial.
use etas_hir::{HirExpr, HirFlowBody, HirItem};
use etas_hir_analysis::interprocedural::{CallGraph, ComponentSolutions, SummarySolver};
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
) -> Result<Vec<ComponentSolutions<EffectUnit, EffectSummary>>, PipelineInterruption> {
    let executor = etas_utils::CompilerExecutor::for_request(8);
    if executor.jobs() < 2 || components.len() < 64 || !input.frozen_calls.is_empty() {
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
        .map(Vec::as_slice)
        .collect::<Vec<_>>();
    // Amortize worker-local lookup indexes and trace caches.
    let workers = executor.jobs().min(candidates.len() / 16);
    if workers < 2 {
        return Ok(Vec::new());
    }
    let shapes = &semantics.latent_type_shapes;
    let units = &semantics.analysis_units;
    let chunks: Vec<_> = candidates
        .chunks(candidates.len().div_ceil(workers))
        .collect();
    let batches = executor.try_map(chunks, control, |chunk| {
        let _fingerprints = crate::infer::domain::TraceFingerprintScope::enter();
        let checkpoint = || control.map_or(Ok(()), |control| control.checkpoint());
        let mut worker = EffectSemantics::from_input(
            input.clone(),
            indexes,
            EffectTypeQueries::read_only().into(),
        );
        worker.latent_type_shapes = Arc::clone(shapes);
        worker.analysis_units = Arc::clone(units);
        worker.query_control = control;
        let owners = chunk
            .iter()
            .flat_map(|c| c.iter().copied())
            .filter_map(EffectUnit::owner)
            .collect::<HashSet<_>>();
        let result =
            SummarySolver::default().solve_independent(&mut worker, graph, chunk, &checkpoint)?;
        worker.select_reader(None);
        if let Some(error) = worker.callable_summaries.borrow_mut().interruption.take() {
            return Err(error);
        }
        if !result.diagnostics.is_empty() || !worker.independent(&owners) {
            return Ok(None);
        }
        Ok(Some((worker.take_transfers(), result)))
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
