//! Only closed transfers may seed a new typed round. Shared input equations
//! restart from the original external seeds, so provisional callback behavior
//! cannot be joined back into a refined result.
use std::collections::HashSet;
use std::sync::Arc;

use etas_hir::{HirItemId, HirRevision, SymbolDef};
use etas_hir_analysis::interprocedural::SummarySolverResult;
use etas_types::pipeline::finalize::task_rows::TaskRowChanges;

use super::EffectAnalysisInput;
use crate::infer::semantics::{engine::EffectSemantics, incremental::Transfers};
use crate::{EffectSummary, EffectUnit};

type Solved = SummarySolverResult<EffectUnit, EffectSummary>;

pub(crate) struct Retry {
    projection_ids: crate::infer::semantics::type_queries::ExternalProjectionIds,
    hir: HirRevision,
    units: Vec<EffectUnit>,
    transfers: Transfers,
    solved: Solved,
    dirty: HashSet<HirItemId>,
    origins: Option<Arc<crate::infer::memory_provenance::MemoryProvenance>>,
}

impl Retry {
    pub(crate) fn capture(
        semantics: &mut EffectSemantics<'_>,
        input: &EffectAnalysisInput<'_>,
        initial: &EffectAnalysisInput<'_>,
        units: &[EffectUnit],
        solved: &Solved,
    ) -> Option<Self> {
        let types = input.types;
        if !solved.diagnostics.is_empty()
            || !input.frozen_calls.is_empty()
            || (!semantics.needs_types()
                && !types.facts.generic_instantiations.keys().any(|call| {
                    types.facts.expr_types.get(call).is_some_and(|ty| {
                        etas_types::source_execution::task(
                            &types.store,
                            &types.facts.known_std_types,
                            *ty,
                        )
                        .is_some()
                    })
                }))
        {
            return None;
        }
        let mut baseline = initial.clone();
        baseline.call_results = Arc::new(super::super::semantics::state::LatentEnv {
            values: input.call_results.values.clone(),
            value_projections: input.call_results.value_projections.clone(),
            ..Default::default()
        });
        let (mut dirty, _) = semantics.dependencies.invalidated(
            input,
            &baseline,
            &solved.call_graph,
            &HashSet::new(),
            &HashSet::new(),
            &solved.convergence,
        );
        // Recreate frames, projections and late-bound targets in their
        // original solve order. Their IDs can be local to one solver sweep.
        semantics.dependencies.add_shared_inputs(&mut dirty);
        dirty.extend(input.captured_values.keys().filter_map(|unit| unit.owner()));
        dirty.extend(input.spec_unit_targets.keys().copied());
        for call in input
            .spec_method_targets
            .keys()
            .chain(semantics.inputs.dynamic_call_sources.keys())
            .chain(semantics.inputs.iteration_call_sources.keys())
        {
            dirty.insert(*input.hir.index().expr_item.get(call)?);
        }
        for (unit, summary) in solved.summaries.iter() {
            if summary.escaping_effects.open.is_some()
                || summary.requested_actions.open.is_some()
                || summary.default_actions.open.is_some()
                || summary.handled_actions.open.is_some()
                || !summary.residual_checks.is_empty()
            {
                dirty.insert(unit.owner()?);
            }
        }
        let projection_ids =
            std::mem::take(&mut *semantics.type_queries.external_projection_ids.borrow_mut());
        Some(Self {
            projection_ids,
            hir: input.hir.clone(),
            units: units.to_vec(),
            transfers: semantics.snapshot(),
            solved: solved.clone(),
            dirty,
            origins: input.memory_provenance.solved(),
        })
    }

    pub(crate) fn invalidate(&mut self, changes: Option<&TaskRowChanges>) -> usize {
        // ABI changes have already forced a fresh solve. Closing a Task
        // row without changing its payload representation cannot change
        // record field names, memory places, PTY selectors or call targets,
        // the complete set of typed inputs to MemoryOracle. Appending an
        // arbitrary requested representation does not have that guarantee.
        if changes.is_none() {
            self.origins = None;
        }
        if let Some(changes) = changes {
            let index = self.hir.index();
            let mut invalidate = |expr| {
                if let Some(&owner) = index.expr_item.get(&expr) {
                    self.dirty.insert(owner);
                } else {
                    self.dirty
                        .extend(self.units.iter().filter_map(|unit| unit.owner()));
                }
            };
            for &call in changes.bindings.iter().chain(changes.expressions.keys()) {
                invalidate(call);
            }
            for &symbol in changes.locals.keys() {
                if let SymbolDef::Local {
                    initializer: Some(expr),
                    ..
                } = self.hir.symbols.get(symbol).unwrap().def
                {
                    invalidate(expr);
                }
            }
        }
        self.transfers.dependencies.include_peers(
            &self.hir,
            &mut self.dirty,
            &self.solved.convergence,
        );
        self.units
            .iter()
            .filter(|unit| {
                unit.owner()
                    .is_some_and(|owner| self.dirty.contains(&owner))
            })
            .count()
    }

    pub(crate) fn resume(
        mut self,
        input: &mut EffectAnalysisInput<'_>,
        units: &[EffectUnit],
        dirty: &mut HashSet<HirItemId>,
        queries: &crate::infer::semantics::type_queries::EffectTypeQueries,
    ) -> Option<(Transfers, Solved)> {
        if !Arc::ptr_eq(self.hir.shared_program(), input.hir.shared_program())
            || units != self.units
            || !input.frozen_calls.is_empty()
        {
            return None;
        }
        *queries.external_projection_ids.borrow_mut() = self.projection_ids;
        if let Some(origins) = self.origins {
            input.memory_provenance.reuse(origins);
        }
        self.transfers.resume_values(input, &self.dirty);
        *dirty = self.dirty;
        Some((self.transfers, self.solved))
    }
}
