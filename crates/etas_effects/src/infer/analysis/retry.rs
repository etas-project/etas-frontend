//! A closed local task row continues the same fixpoint. Type requests,
//! parameter equations, signature and representation changes take the
//! general retry path with the original external seeds.
use crate::infer::semantics::publication::PublishedSummary;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::Arc;

use etas_hir::{HirItemId, HirRevision, SymbolDef};
use etas_hir_analysis::interprocedural::SummarySolverResult;
use etas_types::pipeline::finalize::task_rows::TaskRowChanges;

use super::EffectAnalysisInput;
use crate::EffectUnit;
use crate::infer::semantics::{engine::EffectSemantics, incremental::Transfers};

type Solved = SummarySolverResult<EffectUnit, PublishedSummary>;

/// A local task row only closes an effect variable. Reuse immutable
/// definition inputs, and retain equations disjoint from the changed
/// owners. New types, signature changes and ABI changes take the general path.
struct LocalRows {
    origins: Arc<crate::infer::semantics::state::LatentEnv>,
    globals: Arc<crate::infer::semantics::state::LatentEnv>,
    frames: super::input::CallableEnvironments,
    projections: Arc<BTreeMap<etas_code::CodeFingerprint, crate::facts::NativeParameterProjection>>,
    external: Arc<BTreeMap<etas_code::CodeFingerprint, crate::facts::ExternalParameterProjection>>,
    evidence:
        Arc<BTreeMap<etas_code::CodeFingerprint, Arc<crate::facts::MetadataSpecMethodDefinition>>>,
    captures: Arc<HashMap<EffectUnit, crate::infer::semantics::state::LatentEnv>>,
    targets: Arc<HashMap<etas_hir::HirExprId, BTreeSet<EffectUnit>>>,
    unit_targets: Arc<HashMap<HirItemId, BTreeSet<EffectUnit>>>,
}

impl LocalRows {
    fn capture(input: &EffectAnalysisInput<'_>) -> Self {
        Self {
            origins: input.call_results.clone(),
            globals: input.global_values.clone(),
            frames: input.callable_environments.clone(),
            projections: input.parameter_projections.clone(),
            external: input.external_parameter_projections.clone(),
            evidence: input.method_evidence.clone(),
            captures: input.captured_values.clone(),
            targets: input.spec_method_targets.clone(),
            unit_targets: input.spec_unit_targets.clone(),
        }
    }

    fn restore(self, input: &mut EffectAnalysisInput<'_>) {
        input.call_results = self.origins;
        input.global_values = self.globals;
        input.captured_values = self.captures;
        input.spec_method_targets = self.targets;
        input.spec_unit_targets = self.unit_targets;
        input.method_evidence = self.evidence;
        input.parameter_projections = self.projections;
        input.external_parameter_projections = self.external;
        input.callable_environments = self.frames;
    }
}

pub(crate) struct Retry {
    local: Option<LocalRows>,
    bindings: HashSet<etas_hir::HirExprId>,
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
        solved: std::borrow::Cow<'_, Solved>,
    ) -> Option<Self> {
        let handoff = matches!(solved, std::borrow::Cow::Owned(_));
        let types = input.types;
        if !solved.diagnostics.is_empty()
            || !input.frozen_calls.is_empty()
            || (!semantics.needs_types()
                && !types.facts.generic_instantiations.keys().any(|call| {
                    types.facts.expr_types.get(call).is_some_and(|ty| {
                        etas_types::pipeline::finalize::task_rows::value_row(
                            &types.store,
                            &types.facts,
                            *ty,
                        )
                        .is_some_and(|row| row.tail.is_some())
                    })
                }))
        {
            return None;
        }
        let (mut dirty, _, _) = semantics.dependencies.invalidated(
            super::delta::EffectDelta::reset(input, initial),
            initial,
            &solved.call_graph,
            &HashSet::new(),
            &solved.convergence,
            None,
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
            local: (handoff
                && input.parameter_effects.is_empty()
                && semantics.diagnostics.is_empty())
            .then(|| LocalRows::capture(input)),
            bindings: HashSet::new(),
            projection_ids,
            hir: input.hir.clone(),
            units: units.to_vec(),
            transfers: if handoff {
                semantics.take_transfers()
            } else {
                semantics.snapshot()
            },
            solved: solved.into_owned(),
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
        if changes.is_none_or(|c| !c.signatures.is_empty() || c.payload_abi_changed) {
            self.local = None;
        }
        if let (Some(_), Some(changes)) = (&self.local, changes) {
            self.bindings.clone_from(&changes.bindings);
            self.dirty.clear();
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
        if self.local.is_some() && !self.transfers.matches_bindings(input, &self.bindings) {
            return None;
        }
        *queries.external_projection_ids.borrow_mut() = self.projection_ids;
        if let Some(origins) = self.origins {
            input.memory_provenance.reuse(origins);
        }
        if let Some(local) = self.local {
            local.restore(input);
        } else {
            self.transfers.reset_recipes();
            self.transfers.resume_values(input, &self.dirty);
        }
        *dirty = self.dirty;
        Some((self.transfers, self.solved))
    }
}
