//! Publish one transfer sweep. Monotone equations update just the contributed
//! keys. The remaining replaceable tables (including removed value origins)
//! are diffed once, only if their copy-on-write snapshot changed.
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use etas_hir::HirItemId;

use super::{EffectAnalysisInput, dependencies::InputFact};
use crate::EffectUnit;
use crate::infer::semantics::publication::PublishedSummary;
use crate::infer::semantics::{engine::EffectSemantics, state::LatentEnv};

#[derive(Default)]
pub(super) struct EffectDelta {
    pub facts: HashSet<InputFact>,
    pub summaries: HashSet<HirItemId>,
    pub topology: HashSet<HirItemId>,
    pub remote_edges: HashSet<HirItemId>,
    pub endpoints: HashSet<EffectUnit>,
    frames_changed: bool,
    targets_changed: usize,
}

macro_rules! diff {
    ($facts:expr, $before:expr, $after:expr, |$key:pat_param| $fact:expr) => {{
        let before = &$before;
        let after = &$after;
        for (key, value) in after.iter() {
            if before.get(key) != Some(value) {
                let $key = key;
                $facts.insert($fact);
            }
        }
        for key in before.keys().filter(|key| !after.contains_key(*key)) {
            let $key = key;
            $facts.insert($fact);
        }
    }};
}

impl EffectDelta {
    pub fn changed_inputs(&self) -> usize {
        self.facts.len() + self.targets_changed + usize::from(self.frames_changed)
    }

    /// A method definition can add nested callback roots. Re-resolve them
    /// only after a publication, and invalidate only the keys that changed
    /// (including a missing or newly ambiguous graph).
    pub fn callbacks(
        &mut self,
        semantics: &EffectSemantics<'_>,
        indexes: &crate::infer::semantics::engine::EffectIndexes<'_>,
    ) {
        if self.facts.contains(&InputFact::MethodEvidence) {
            let next = indexes.callbacks.get(semantics);
            diff!(self.facts, semantics.method_callback_graphs, next, |id| {
                InputFact::CallbackGraph(*id)
            });
        }
    }

    pub fn only_value_origins(&self) -> bool {
        !self.frames_changed
            && self.targets_changed == 0
            && self
                .facts
                .iter()
                .all(|fact| matches!(fact, InputFact::Value(_) | InputFact::ValueProjections(_)))
    }

    pub fn publish(
        input: &mut EffectAnalysisInput<'_>,
        semantics: &EffectSemantics<'_>,
        old_summaries: HashMap<EffectUnit, PublishedSummary>,
    ) -> Self {
        let mut delta = Self::default();
        for (unit, old) in old_summaries {
            if semantics.published.get(&unit) != Some(&old) {
                delta.summaries.extend(unit.owner());
            }
        }
        for (&symbol, observed) in &semantics.inputs.inferred_parameter_effects {
            let current = input.parameter_effects.get(&symbol);
            let mut summary = observed.clone();
            if let Some(current) = current {
                summary.join_branch(current);
            }
            summary.stabilize_for_fixpoint(current);
            if current != Some(&summary) {
                Arc::make_mut(&mut input.parameter_effects).insert(symbol, summary);
                delta.facts.insert(InputFact::Parameter(symbol));
            }
        }
        for (&unit, captures) in &semantics.discovered_value_captures {
            // No origins enter an empty lexical closure. An absent capture
            // already denotes bottom for the reader and its initial state.
            if captures == &LatentEnv::default() {
                continue;
            }
            if !input
                .captured_values
                .get(&unit)
                .is_some_and(|old| captures.less_equal(old))
            {
                Arc::make_mut(&mut input.captured_values)
                    .entry(unit)
                    .or_default()
                    .join_assign(captures);
                delta.facts.insert(InputFact::Capture(unit));
            }
        }
        let before_globals = delta.facts.len();
        let globals = &semantics.discovered_global_values;
        for (&symbol, sources) in &globals.symbols {
            if !input
                .global_values
                .symbols
                .get(&symbol)
                .is_some_and(|old| sources.is_subset(old))
            {
                delta.facts.insert(InputFact::Global(symbol));
            }
        }
        for (key, sources) in &globals.symbol_projections {
            if !input
                .global_values
                .symbol_projections
                .get(key)
                .is_some_and(|old| sources.is_subset(old))
            {
                delta.facts.insert(InputFact::GlobalProjections(key.0));
            }
        }
        if delta.facts.len() != before_globals {
            Arc::make_mut(&mut input.global_values).join_assign(globals);
        }
        for (&owner, targets) in semantics.discovered_spec_unit_targets.borrow().iter() {
            if !input
                .spec_unit_targets
                .get(&owner)
                .is_some_and(|old| targets.is_subset(old))
            {
                let old = Arc::make_mut(&mut input.spec_unit_targets)
                    .entry(owner)
                    .or_default();
                delta.endpoints.extend(targets.difference(old));
                old.extend(targets);
                delta.topology.insert(owner);
                delta.targets_changed += 1;
            }
        }
        let mut local_edges = delta.topology.clone();
        for (&(by, expr), targets) in semantics.discovered_spec_targets.borrow().iter() {
            if input
                .spec_method_targets
                .get(&expr)
                .is_some_and(|old| targets.is_subset(old))
            {
                continue;
            }
            let old = Arc::make_mut(&mut input.spec_method_targets)
                .entry(expr)
                .or_default();
            delta.endpoints.extend(targets.difference(old));
            old.extend(targets);
            if let Some(&owner) = input.hir.index().expr_item.get(&expr) {
                delta.topology.insert(owner);
                if by.is_some_and(|reader| reader != owner) {
                    delta.remote_edges.insert(owner);
                } else {
                    local_edges.insert(owner);
                }
            }
            delta.targets_changed += 1;
        }
        delta
            .remote_edges
            .retain(|owner| !local_edges.contains(owner));
        let mut results = semantics.discovered_call_results.borrow_mut();
        let before = delta.facts.len();
        let mut origins_changed = false;
        for id in std::mem::take(&mut results.touched_values) {
            if input.call_results.values.get(&id) != results.origins.values.get(&id) {
                origins_changed = true;
                // Only notify transfers if the value they can read changed.
                // Metadata publication still needs unresolved origins below.
                if input.call_results.checked_value_sources(id)
                    != results.origins.checked_value_sources(id)
                {
                    delta.facts.insert(InputFact::Value(id));
                }
            }
        }
        if std::mem::take(&mut results.touched_projections) {
            diff!(
                delta.facts,
                input.call_results.value_projections,
                results.origins.value_projections,
                |(id, _)| InputFact::ValueProjections(*id)
            );
        }
        delta.heap_origins(&input.call_results, &results.origins);
        if origins_changed || delta.facts.len() != before {
            input.call_results = Arc::new(results.origins.clone());
        }
        let old = input.clone();
        input.callable_environments = semantics.callable_environments.borrow().clone();
        input.parameter_projections = semantics.parameter_projections.borrow().clone();
        input.external_parameter_projections =
            semantics.external_parameter_projections.borrow().clone();
        input.method_evidence = semantics.method_evidence.borrow().clone();
        delta.projections(&old, input);
        delta
    }

    /// A typed retry resets shared inputs to their initial seeds. Unlike a
    /// transfer sweep it can retract entries in all of the input equations.
    pub fn reset(old: &EffectAnalysisInput<'_>, new: &EffectAnalysisInput<'_>) -> Self {
        let mut delta = Self::default();
        diff!(
            delta.facts,
            old.parameter_effects,
            new.parameter_effects,
            |s| InputFact::Parameter(*s)
        );
        diff!(delta.facts, old.captured_values, new.captured_values, |u| {
            InputFact::Capture(*u)
        });
        diff!(
            delta.facts,
            old.global_values.symbols,
            new.global_values.symbols,
            |s| InputFact::Global(*s)
        );
        diff!(
            delta.facts,
            old.global_values.symbol_projections,
            new.global_values.symbol_projections,
            |(s, _)| InputFact::GlobalProjections(*s)
        );
        // A resumed retry keeps expression origins. Only the heap graph
        // is rebuilt. No temporary copy of the retained values is needed.
        delta.heap_origins(&old.call_results, &new.call_results);
        delta.projections(old, new);
        for (owner, targets) in new.spec_unit_targets.iter() {
            if old.spec_unit_targets.get(owner) != Some(targets) {
                delta.topology.insert(*owner);
            }
        }
        for (expr, targets) in new.spec_method_targets.iter() {
            if old.spec_method_targets.get(expr) != Some(targets) {
                delta.topology.extend(new.hir.index().expr_item.get(expr));
            }
        }
        delta
    }

    fn heap_origins(&mut self, old: &LatentEnv, new: &LatentEnv) {
        diff!(self.facts, old.heap_arguments, new.heap_arguments, |s| {
            InputFact::HeapArgument(*s)
        });
        diff!(
            self.facts,
            old.heap_argument_edges,
            new.heap_argument_edges,
            |(s, _)| InputFact::HeapArgument(*s)
        );
        diff!(
            self.facts,
            old.heap_argument_projections,
            new.heap_argument_projections,
            |(s, _)| InputFact::HeapArgument(*s)
        );
        diff!(self.facts, old.heap_states, new.heap_states, |(ty, _)| {
            InputFact::HeapState(*ty)
        });
    }

    fn projections(&mut self, old: &EffectAnalysisInput<'_>, new: &EffectAnalysisInput<'_>) {
        self.frames_changed = !Arc::ptr_eq(&old.callable_environments, &new.callable_environments)
            && old.callable_environments != new.callable_environments;
        if !Arc::ptr_eq(&old.parameter_projections, &new.parameter_projections) {
            diff!(
                self.facts,
                old.parameter_projections,
                new.parameter_projections,
                |id| InputFact::Projection(*id)
            );
            let before = old
                .parameter_projections
                .values()
                .flat_map(|p| &p.call_inputs)
                .collect::<HashMap<_, _>>();
            let after = new
                .parameter_projections
                .values()
                .flat_map(|p| &p.call_inputs)
                .collect::<HashMap<_, _>>();
            diff!(self.facts, before, after, |id| InputFact::CallInput(**id));
        }
        if !Arc::ptr_eq(
            &old.external_parameter_projections,
            &new.external_parameter_projections,
        ) {
            // An external projection has a content-derived ID. Interning
            // publishes it immediately, so consumers that already saw the
            // projection need no second transfer for this insertion.
            diff!(
                self.facts,
                old.external_parameter_projections,
                new.external_parameter_projections,
                |id| if old.external_parameter_projections.contains_key(id) {
                    InputFact::ExternalProjection(*id)
                } else {
                    InputFact::MissingExternalProjection(*id)
                }
            );
        }
        if !Arc::ptr_eq(&old.method_evidence, &new.method_evidence)
            && old.method_evidence != new.method_evidence
        {
            self.facts.insert(InputFact::MethodEvidence);
        }
    }
}
