//! Only a complete, converged set of closed bindings may bypass provisional
//! fact projection. Final rounds and consumers without a retry loop always
//! run the full pipeline.
use super::EffectRoundSession;
use crate::{EffectRegistry, EffectRow, infer::analysis::EffectAnalysisInput};
use etas_hir::{HirExprId, HirRevision};
use etas_types::{
    ResolvedEffectRowInstantiation, TypeOutput, pipeline::finalize::task_rows::value_row,
};
use std::collections::HashMap;

type Rows = HashMap<HirExprId, Vec<(String, EffectRow)>>;

#[derive(Default)]
pub(super) enum EarlyRefinement {
    #[default]
    Disabled,
    Requested,
    Ready(Vec<ResolvedEffectRowInstantiation>),
}

fn open_tail(types: &TypeOutput, call: HirExprId) -> Option<&str> {
    let ty = *types.facts.expr_types.get(&call)?;
    value_row(&types.store, &types.facts, ty)?.tail.as_deref()
}

impl EffectRoundSession {
    /// Allow one early handoff on the initial solve. Taking the bindings
    /// consumes the request even if ordinary projection was needed.
    pub fn enable_task_refinement(&mut self) {
        self.task_rows = EarlyRefinement::Requested;
    }

    pub fn take_task_refinement(&mut self) -> Option<Vec<ResolvedEffectRowInstantiation>> {
        match std::mem::take(&mut self.task_rows) {
            EarlyRefinement::Ready(solved) => Some(solved),
            _ => None,
        }
    }

    pub(crate) fn try_task_refinement(
        &mut self,
        input: &EffectAnalysisInput<'_>,
        rows: &Rows,
    ) -> bool {
        if !matches!(self.task_rows, EarlyRefinement::Requested)
            || self.checking_slice
            || !self.rounds.is_empty()
        {
            return false;
        }
        let types = input.types;
        let mut closes_result = false;
        for (&call, fact) in &types.facts.generic_instantiations {
            let Some(tail) = open_tail(types, call) else {
                continue;
            };
            // Contextual projection can still supply missing latent bindings.
            // Keep the ordinary path when any open result depends on it.
            let Some(bindings) = rows.get(&call) else {
                if !fact.deferred_effect_row_obligations.is_empty() {
                    return false;
                }
                continue;
            };
            closes_result |= bindings
                .iter()
                .any(|(name, row)| name == tail && row.open.is_none());
        }
        if !closes_result {
            return false;
        }
        let Ok(solved) = Self::solved_task_rows(input.hir, types, input.registry, rows) else {
            return false;
        };
        self.task_rows = EarlyRefinement::Ready(solved);
        true
    }

    /// Collect the same typed bindings before or after fact projection.
    pub fn solved_task_rows(
        hir: &HirRevision,
        types: &TypeOutput,
        registry: &EffectRegistry,
        rows: &Rows,
    ) -> Result<Vec<ResolvedEffectRowInstantiation>, String> {
        let mut solved = Vec::new();
        for (&call, rows) in rows {
            if open_tail(types, call).is_none() {
                continue;
            }
            if !hir.index().expr_item.contains_key(&call) {
                return Err("task result has no checked expression owner".into());
            }
            let bindings = rows
                .iter()
                .filter(|(_, row)| row.open.is_none())
                .map(|(name, row)| {
                    // A closed row cannot refer to a lexical tail parameter.
                    Ok((
                        name.clone(),
                        crate::facts::checked_type_effect_row(row, registry, &[])?,
                    ))
                })
                .collect::<Result<_, String>>()?;
            solved.push(ResolvedEffectRowInstantiation { call, bindings });
        }
        solved.sort_unstable_by_key(|item| item.call);
        Ok(solved)
    }
}
