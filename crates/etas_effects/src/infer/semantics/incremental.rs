use super::engine::EffectSemantics;
use crate::{EffectSummary, EffectUnit, infer::analysis::dependencies::InputFact};
use etas_hir::{HirExprId, HirItemId};
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet};

/// Attribute descriptor roots to the transfer which selected a witness.
/// The lexical owner of the invocation may be different from its reader.
pub(super) type MethodSources =
    RefCell<BTreeSet<(Option<HirItemId>, crate::MetadataCallableSource)>>;

// An application may select a witness for an expression in a different
// body. Retain each contribution until its actual reader is restarted.
pub(super) type SpecTargets =
    RefCell<HashMap<(Option<HirItemId>, HirExprId), BTreeSet<EffectUnit>>>;

/// A transfer snapshot has no references to the type store or projector.
/// Each sweep binds the current inputs and reuses only facts of clean owners.
pub(crate) struct Transfers {
    published: HashMap<EffectUnit, super::publication::PublishedSummary>,
    pub(crate) inputs: crate::EffectMaterializationInputs,
    pure_exprs: super::pure_sites::PureSites<HirExprId>,
    pure_stmts: super::pure_sites::PureSites<etas_hir::HirStmtId>,
    generic_effect_rows: RefCell<HashMap<HirExprId, Vec<(String, crate::EffectRow)>>>,
    frozen_call_targets: HashMap<HirExprId, HirItemId>,
    pub(super) recipes: Option<super::parameter_projection::NativeParameterProjectionIndex>,
    discovered_external_method_sources: MethodSources,
    discovered_spec_targets: SpecTargets,
    discovered_call_results: RefCell<super::state::DiscoveredCallResults>,
    trace_equations: crate::infer::recursive_trace::TraceEquations,
    pub(crate) dependencies: crate::infer::analysis::dependencies::RoundDependencies,
}

impl EffectSemantics<'_> {
    pub(crate) fn take_transfers(&mut self) -> Transfers {
        use std::mem::take;
        Transfers {
            published: take(&mut self.published),
            inputs: take(&mut self.inputs),
            recipes: Some(take(self.parameter_projection_index.get_mut())),
            pure_exprs: take(&mut self.pure_exprs),
            pure_stmts: take(&mut self.pure_stmts),
            generic_effect_rows: take(&mut self.generic_effect_rows),
            frozen_call_targets: take(&mut self.frozen_call_targets),
            discovered_external_method_sources: take(&mut self.discovered_external_method_sources),
            discovered_spec_targets: take(&mut self.discovered_spec_targets),
            discovered_call_results: take(&mut self.discovered_call_results),
            trace_equations: take(&mut self.trace_equations),
            dependencies: take(&mut self.dependencies),
        }
    }

    /// A ready batch is speculative until all its transfers prove local.
    /// Non-local writes, postponed queries or diagnostics require the ordinary
    /// traversal with the complete shared state and normal source ordering.
    pub(crate) fn independent(
        &self,
        owners: &HashSet<HirItemId>,
        imported: &HashSet<HirItemId>,
    ) -> bool {
        let results = self.discovered_call_results.borrow();
        let origins = &results.origins;
        self.dependencies.independent(self.hir, owners, imported)
            && self.diagnostics.is_empty()
            && self.diagnostic_materialization_errors.is_empty()
            && !self.needs_types()
            && origins.heap_arguments.is_empty()
            && origins.heap_states.is_empty()
            && origins.heap_argument_edges.is_empty()
            && origins.heap_argument_projections.is_empty()
            && origins.value_projections.is_empty()
            && origins.symbols.is_empty()
            && origins.symbol_projections.is_empty()
            && origins.values.keys().all(|expr| {
                self.hir
                    .index()
                    .expr_item
                    .get(expr)
                    .is_some_and(|item| owners.contains(item))
            })
            && self.discovered_global_values == Default::default()
            && self.discovered_value_captures.is_empty()
            && self.discovered_spec_targets.borrow().is_empty()
            && self.discovered_spec_unit_targets.borrow().is_empty()
            && self.discovered_external_method_sources.borrow().is_empty()
            && self.frozen_call_targets.is_empty()
            && self.inputs.inferred_parameter_effects.is_empty()
            && self.inputs.deferred_first_class_calls.is_empty()
            && self.inputs.unresolved_parameter_calls.is_empty()
            && self.inputs.dynamic_call_sources.is_empty()
            && self.inputs.iteration_call_sources.is_empty()
            && self.inputs.metadata_call_targets.is_empty()
            && self.inputs.latent_realizations.is_empty()
    }

    pub(crate) fn merge_independent(&mut self, worker: Transfers) -> bool {
        // Checked callable reads (including the path in a direct call)
        // belong to the expression's owner. Their origins become visible at
        // the next sweep and still share the ordinary metadata node budget.
        let incoming = worker.discovered_call_results.into_inner();
        let results = self.discovered_call_results.get_mut();
        if results.value_nodes + incoming.value_nodes
            > etas_package_metadata::MAX_METADATA_GRAPH_NODES
        {
            return false;
        }
        results.value_nodes += incoming.value_nodes;
        results.touched_values.extend(incoming.touched_values);
        results.origins.values.extend(incoming.origins.values);
        self.pure_exprs.extend(worker.pure_exprs);
        self.pure_stmts.extend(worker.pure_stmts);
        self.generic_effect_rows
            .get_mut()
            .extend(worker.generic_effect_rows.into_inner());
        self.dependencies.merge_reads(worker.dependencies);
        self.trace_equations.merge_closed(worker.trace_equations);
        macro_rules! merge {
            ($($field:ident),+ $(,)?) => {$(self.inputs.$field.extend(worker.inputs.$field);)+};
        }
        self.published.extend(worker.published);
        merge!(
            expr_effects,
            stmt_effects,
            native_call_targets,
            source_call_arguments,
            contract_method_calls,
            latent_effects,
            std_action_calls,
            try_captures,
            handled_body_requests,
            performed_actions,
            handler_values,
            handle_applications,
            handler_action_effects,
        );
        true
    }

    pub(crate) fn ready_for_refinement(&self) -> bool {
        self.diagnostic_materialization_errors.is_empty() && !self.needs_types()
    }

    pub(crate) fn needs_types(&self) -> bool {
        !self.requested_types.borrow().is_empty()
    }

    pub(crate) fn snapshot(&mut self) -> Transfers {
        // Only the fields needed by output projection remain live.
        Transfers {
            published: self.published.clone(),
            inputs: self.inputs.clone(),
            // A new typed round starts from its original projection seeds.
            recipes: None,
            pure_exprs: self.pure_exprs.clone(),
            pure_stmts: self.pure_stmts.clone(),
            generic_effect_rows: self.generic_effect_rows.clone(),
            frozen_call_targets: self.frozen_call_targets.clone(),
            discovered_external_method_sources: self.discovered_external_method_sources.clone(),
            discovered_spec_targets: self.discovered_spec_targets.clone(),
            discovered_call_results: self.discovered_call_results.clone(),
            trace_equations: self.trace_equations.clone(),
            dependencies: std::mem::take(&mut self.dependencies),
        }
    }
}

impl EffectSemantics<'_> {
    pub(crate) fn select_reader(&mut self, owner: Option<HirItemId>) {
        self.dependencies.select(
            owner,
            (
                self.diagnostics.len(),
                self.diagnostic_materialization_errors.len(),
                self.requested_types.get_mut().len(),
            ),
        );
    }

    pub(super) fn read_unit(&self, unit: EffectUnit) {
        if let Some(owner) = unit.owner() {
            self.dependencies.read(InputFact::Owner(owner));
        }
    }

    pub(super) fn unit_summary(&self, unit: &EffectUnit) -> Option<&EffectSummary> {
        self.read_unit(*unit);
        self.published
            .get(unit)
            .map(|summary| &**summary)
            .or_else(|| self.inputs.unit_effects.get(unit))
    }

    pub(super) fn read_expr_owner(&self, expr: HirExprId) {
        if let Some(owner) = self.hir.index().expr_item.get(&expr) {
            self.dependencies.read(InputFact::BodyFacts(*owner));
        }
    }

    pub(super) fn read_arm_owner(&self, arm: etas_hir::HirHandlerArmId) {
        if let Some(etas_hir::HirOwner::Expr(expr)) = self.hir.index().handler_arm_owner.get(&arm) {
            self.read_expr_owner(*expr);
        }
    }

    /// Reuse the facts published by clean bodies. Start dirty bodies with the
    /// same empty local outputs as a fresh solve, including optional facts
    /// which may disappear once a callback target is known.
    pub(crate) fn reuse_clean(
        &mut self,
        mut old: Transfers,
        dirty: &HashSet<HirItemId>,
    ) -> HashMap<EffectUnit, super::publication::PublishedSummary> {
        let index = self.hir.index();
        let filter = !dirty.is_empty();
        let clean_expr =
            |expr: &HirExprId| !index.expr_item.get(expr).is_some_and(|i| dirty.contains(i));
        let clean_stmt = |stmt: &etas_hir::HirStmtId| {
            !index.stmt_item.get(stmt).is_some_and(|i| dirty.contains(i))
        };
        let clean_unit = |unit: &EffectUnit| !unit.owner().is_some_and(|i| dirty.contains(&i));

        macro_rules! retain_exprs {
            ($($field:ident),+ $(,)?) => {$(
                if filter { old.inputs.$field.retain(|key, _| clean_expr(key)); }
                if self.inputs.$field.is_empty() {
                    self.inputs.$field = old.inputs.$field;
                } else {
                    self.inputs.$field.extend(old.inputs.$field);
                }
            )+};
        }
        retain_exprs!(
            handled_body_requests,
            native_call_targets,
            contract_method_calls,
            source_call_arguments,
            dynamic_call_sources,
            iteration_call_sources,
            metadata_call_targets,
            expr_effects,
            handler_values,
            handle_applications,
            performed_actions,
            try_captures,
            latent_effects,
            std_callable_values,
            std_action_calls
        );
        self.inputs.stmt_effects = old.inputs.stmt_effects;
        let invalidated_summaries = if filter {
            self.inputs.stmt_effects.retain(|key, _| clean_stmt(key));
            let (clean, stale) = old
                .published
                .into_iter()
                .partition(|(unit, _)| clean_unit(unit));
            self.published = clean;
            stale
        } else {
            self.published = old.published;
            HashMap::new()
        };
        self.inputs.handler_action_effects = old.inputs.handler_action_effects;
        self.inputs.handler_action_effects.retain(|arm, _| matches!(
            index.handler_arm_owner.get(arm), Some(etas_hir::HirOwner::Expr(expr)) if clean_expr(expr)
        ));
        self.inputs.deferred_first_class_calls = old.inputs.deferred_first_class_calls;
        self.inputs
            .deferred_first_class_calls
            .retain(|unit, _| clean_unit(unit));
        self.inputs.unresolved_parameter_calls = old.inputs.unresolved_parameter_calls;
        self.inputs.unresolved_parameter_calls.retain(|_, calls| {
            calls.retain(clean_expr);
            !calls.is_empty()
        });
        self.inputs.latent_realizations = old.inputs.latent_realizations;
        self.inputs.latent_realizations.retain(|_, calls| {
            calls.retain(clean_expr);
            !calls.is_empty()
        });
        self.pure_exprs = old.pure_exprs;
        self.pure_stmts = old.pure_stmts;
        if filter {
            self.pure_exprs.retain(clean_expr);
            self.pure_stmts.retain(clean_stmt);
        }
        self.generic_effect_rows = old.generic_effect_rows;
        self.generic_effect_rows
            .get_mut()
            .retain(|key, _| clean_expr(key));
        self.frozen_call_targets = old.frozen_call_targets;
        self.frozen_call_targets.retain(|key, _| clean_expr(key));
        old.discovered_external_method_sources
            .get_mut()
            .retain(|(owner, _)| owner.is_some_and(|owner| !dirty.contains(&owner)));
        self.discovered_external_method_sources
            .get_mut()
            .append(old.discovered_external_method_sources.get_mut());
        self.discovered_spec_targets = old.discovered_spec_targets;
        self.discovered_spec_targets
            .get_mut()
            .retain(|(owner, _), _| owner.is_some_and(|id| !dirty.contains(&id)));
        self.discovered_call_results = old.discovered_call_results;
        if filter {
            self.discovered_call_results
                .get_mut()
                .retain_values(clean_expr);
        }
        self.trace_equations
            .reuse_closed_equations(old.trace_equations, dirty);
        self.dependencies = old.dependencies;
        self.dependencies.retain(dirty);
        {
            // Preserve the numbering and reverse projection uses of live
            // recipes. Discard unobserved scratch inputs of restarted bodies
            // so their new transfer does not join stale alternatives.
            self.parameter_projection_index
                .get_mut()
                .retain_live(|id| self.dependencies.has_recipe_reader(id));
        }
        invalidated_summaries
    }
}

impl Transfers {
    /// Closing a local row must agree with the earlier solution. A changed
    /// callee binding could otherwise retain a provisional closure frame.
    pub(crate) fn matches_bindings(
        &self,
        input: &crate::infer::analysis::EffectAnalysisInput<'_>,
        calls: &HashSet<HirExprId>,
    ) -> bool {
        let rows = self.generic_effect_rows.borrow();
        for call in calls {
            let Some(binding) = input.types.facts.generic_instantiations.get(call) else {
                return false;
            };
            for (name, row) in &binding.effect_row_bindings {
                if row.tail.is_some() {
                    continue;
                }
                let prior = rows
                    .get(call)
                    .and_then(|rows| rows.iter().find(|(n, _)| n == name))
                    .and_then(|(_, old)| {
                        crate::facts::checked_type_effect_row(old, input.registry, &[]).ok()
                    });
                if prior.as_ref() != Some(row) {
                    return false;
                }
            }
        }
        true
    }

    pub(crate) fn reset_recipes(&mut self) {
        self.recipes = None;
    }
    pub(crate) fn resume_values(
        &mut self,
        input: &mut crate::infer::analysis::EffectAnalysisInput<'_>,
        dirty: &HashSet<HirItemId>,
    ) {
        let results = self.discovered_call_results.get_mut();
        results.origins.heap_arguments.clear();
        results.origins.heap_states.clear();
        results.origins.heap_argument_edges.clear();
        results.origins.heap_argument_projections.clear();
        results.retain_values(|expr| {
            input
                .hir
                .index()
                .expr_item
                .get(expr)
                .is_some_and(|owner| !dirty.contains(owner))
        });
        input.call_results = std::sync::Arc::new(results.origins.clone());
    }
}
