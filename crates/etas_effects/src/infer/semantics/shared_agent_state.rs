//! Shared Agent fields are weak, position-preserving value-flow equations.
//! Calls retain their lexical parameter identities; this graph closes those
//! identities only when a mutable Agent field is read across a task boundary.
use std::collections::{BTreeMap, BTreeSet};

use etas_code::descriptor::ValueProjectionStep as Step;
use etas_hir::{HirExprId, SymbolId};
use etas_types::TypeId;

use super::{
    engine::EffectSemantics,
    specialize::{TraceArgumentBinding, TraceArgumentBindings},
    state::{EffectState, LatentSource},
};
use crate::infer::analysis::dependencies::InputFact;
use crate::{EffectUnit, ParameterCallTarget as Target};

impl EffectSemantics<'_> {
    // The solver can revisit an already published heap fact without
    // changing it. An absent slot and a known empty slot remain distinct.
    fn extend_shared_origins<K: Ord, V: Ord + Clone>(
        &self,
        slot: std::collections::btree_map::Entry<'_, K, crate::SharedSet<V>>,
        incoming: impl IntoIterator<Item = V>,
    ) {
        use std::collections::btree_map::Entry;
        let before = match &slot {
            Entry::Occupied(slot) => Some(slot.get().len()),
            Entry::Vacant(_) => None,
        };
        let values = slot.or_default();
        values.extend(incoming);
        if before != Some(values.len()) {
            self.loop_traces.input_changed();
        }
    }

    pub(super) fn observe_heap_arguments(
        &self,
        callee: EffectUnit,
        bindings: &TraceArgumentBindings,
        state: &EffectState,
    ) {
        let Some(parameters) = self.unit_params(callee) else {
            return;
        };
        for symbol in parameters {
            // Only inputs reached from a shared field need whole-program
            // value-flow equations. Register the read before skipping so a
            // newly demanded input reschedules its callers.
            self.dependencies.read(InputFact::HeapArgument(symbol));
            if !self.call_results.heap_arguments.contains_key(&symbol)
                && !self
                    .discovered_call_results
                    .borrow()
                    .origins
                    .heap_arguments
                    .contains_key(&symbol)
            {
                continue;
            }
            let target = Target::Native(symbol);
            let Some(binding) = bindings.get(&target) else {
                continue;
            };
            let Some(ty) = self.symbol_value_type(symbol) else {
                continue;
            };
            let layout = self
                .types
                .facts
                .agent_state_type(&self.types.store, ty)
                .ok()
                .flatten()
                .unwrap_or(ty);
            if !self.type_contains_flow(layout) && !self.type_has_parameters(layout) {
                continue;
            }
            if let Ok(sources) = self.trace_argument_origins(binding, state) {
                self.extend_shared_origins(
                    self.discovered_call_results
                        .borrow_mut()
                        .origins
                        .heap_arguments
                        .entry(symbol),
                    sources,
                );
            }
            let mut paths = self.value_input_paths(ty).unwrap_or_default();
            if let Some(etas_hir::SymbolDef::Param { owner, .. }) =
                self.hir.symbols.get(symbol).map(|symbol| &symbol.def)
                && let Ok(actual) = self.bound_input_paths(
                    &[LatentSource::Parameter {
                        owner: *owner,
                        symbol,
                    }]
                    .into(),
                    bindings,
                )
            {
                paths.extend(actual);
            }
            for path in paths {
                let Some(selected) =
                    self.intern_external_parameter_projection(target, path.clone())
                else {
                    continue;
                };
                if let Ok(Some(binding)) =
                    self.trace_argument(selected, "shared Agent input", bindings, state)
                {
                    if let TraceArgumentBinding::ProjectedOrigins {
                        sources,
                        path: suffix,
                    } = &binding
                    {
                        self.extend_shared_origins(
                            self.discovered_call_results
                                .borrow_mut()
                                .origins
                                .heap_argument_edges
                                .entry((symbol, path.clone())),
                            sources.iter().map(|source| (*source, suffix.clone())),
                        );
                    }
                    if let Ok(sources) = self.trace_argument_origins(&binding, state) {
                        self.extend_shared_origins(
                            self.discovered_call_results
                                .borrow_mut()
                                .origins
                                .heap_argument_projections
                                .entry((symbol, path)),
                            sources,
                        );
                    }
                }
            }
        }
    }

    pub(super) fn observe_shared_agent_construction(&self, value: HirExprId, state: &EffectState) {
        let Some(etas_hir::HirExpr::Record(_)) = self.hir.exprs.get(value) else {
            return;
        };
        let Some(component) = self.types.facts.expression_producer_type(value) else {
            return;
        };
        let Some(layout) = self
            .types
            .facts
            .agent_state_type(&self.types.store, component)
            .ok()
            .flatten()
        else {
            return;
        };
        for path in self.value_payload_paths(layout).unwrap_or_default() {
            if let Some(sources) = self.projected_sources(value, &path, state) {
                self.dependencies.produces_input();
                self.extend_shared_origins(
                    self.discovered_call_results
                        .borrow_mut()
                        .origins
                        .heap_states
                        .entry((component, path)),
                    sources,
                );
            }
        }
    }

    pub(super) fn observe_shared_agent_write(&self, state: &EffectState, symbol: SymbolId) {
        let Some(owner) = state.owner else {
            return;
        };
        let Some((receiver, _)) = self.agent_receiver_parameter(owner) else {
            return;
        };
        if symbol != receiver {
            return;
        }
        let Some(component) = self.symbol_value_type(symbol) else {
            return;
        };
        let mut discovered = self.discovered_call_results.borrow_mut();
        for ((value, path), sources) in state
            .local_latent_values
            .symbol_projections
            .range((symbol, Vec::new())..)
        {
            if *value != symbol {
                break;
            }
            self.dependencies.produces_input();
            self.extend_shared_origins(
                discovered
                    .origins
                    .heap_states
                    .entry((component, path.clone())),
                sources.iter().copied(),
            );
        }
    }

    fn shared_agent_root(&self, component: TypeId) -> Option<(etas_hir::HirItemId, SymbolId)> {
        if let Some(root) = self
            .type_queries
            .shared_agent_roots
            .borrow()
            .get(&component)
        {
            return *root;
        }
        let root = self.find_shared_agent_root(component);
        self.type_queries
            .shared_agent_roots
            .borrow_mut()
            .insert(component, root);
        root
    }

    fn find_shared_agent_root(&self, component: TypeId) -> Option<(etas_hir::HirItemId, SymbolId)> {
        let base = match self.types.store.get(component)? {
            etas_types::Type::Applied { constructor, .. } => TypeId(constructor.0),
            _ => component,
        };
        let method = self
            .types
            .facts
            .agent_methods
            .values()
            .filter(|method| method.component == base)
            .min_by_key(|method| method.body)?;
        let (receiver, _) = self.agent_receiver_parameter(method.body)?;
        Some((method.body, receiver))
    }

    pub(super) fn shared_agent_projection(
        &self,
        component: TypeId,
        path: &[Step],
    ) -> Option<crate::facts::Origins> {
        if path.is_empty() {
            return None;
        }
        self.types
            .facts
            .agent_state_type(&self.types.store, component)
            .ok()
            .flatten()?;
        let (owner, symbol) = self.shared_agent_root(component)?;
        let id = self
            .intern_parameter_projection(owner, symbol, path.to_vec())
            .ok()?;
        Some([LatentSource::Projection(id)].into())
    }

    pub(super) fn shared_projection_position(
        &self,
        id: etas_code::CodeFingerprint,
    ) -> Option<(TypeId, Vec<Step>)> {
        let projection = self.parameter_projection(id)?;
        let (receiver, _) = self.agent_receiver_parameter(projection.owner)?;
        if receiver != projection.parameter {
            return None;
        }
        Some((self.symbol_value_type(receiver)?, projection.path))
    }

    pub(super) fn shared_projection_sources(
        &self,
        id: etas_code::CodeFingerprint,
        state: &EffectState,
        application: Option<HirExprId>,
    ) -> Option<crate::facts::Origins> {
        let (component, path) = self.shared_projection_position(id)?;
        self.dependencies.read(InputFact::HeapState(component));
        let mut initial = crate::facts::Origins::default();
        let mut known = false;
        for values in [
            &self.call_results.heap_states,
            &self.discovered_call_results.borrow().origins.heap_states,
        ] {
            if let Some(sources) = values.get(&(component, path.clone())) {
                known = true;
                initial.extend(sources);
            }
        }
        if !known {
            return None;
        }
        let mut pending = initial
            .into_iter()
            .map(|source| (source, Vec::new()))
            .collect::<Vec<_>>();
        let mut visited = BTreeSet::new();
        let mut resolved = crate::facts::Origins::default();
        while let Some((source, suffix)) = pending.pop() {
            if !visited.insert((source, suffix.clone())) {
                continue;
            }
            if let Some(control) = self.query_control {
                control.checkpoint().ok()?;
            }
            let (parameter, path) = match source {
                LatentSource::Parameter { symbol, .. } => (Some(symbol), suffix.clone()),
                LatentSource::Projection(id) => {
                    let projection = self.parameter_projection(id)?;
                    let mut path = projection.path;
                    path.extend_from_slice(&suffix);
                    (Some(projection.parameter), path)
                }
                _ => (None, suffix.clone()),
            };
            if let Some(parameter) = parameter {
                self.dependencies.read(InputFact::HeapArgument(parameter));
                self.extend_shared_origins(
                    self.discovered_call_results
                        .borrow_mut()
                        .origins
                        .heap_arguments
                        .entry(parameter),
                    std::iter::empty(),
                );
                if let Some(component) = self.symbol_value_type(parameter)
                    && self
                        .types
                        .facts
                        .agent_state_type(&self.types.store, component)
                        .ok()
                        .flatten()
                        .is_some()
                {
                    self.dependencies.read(InputFact::HeapState(component));
                    for values in [
                        &self.call_results.heap_states,
                        &self.discovered_call_results.borrow().origins.heap_states,
                    ] {
                        if let Some(sources) = values.get(&(component, path.clone())) {
                            pending.extend(sources.iter().map(|source| (*source, Vec::new())));
                        }
                    }
                }
                let mut positions = BTreeMap::<Vec<Step>, crate::facts::Origins>::new();
                for values in [
                    &*self.call_results,
                    &self.discovered_call_results.borrow().origins,
                ] {
                    if let Some(sources) = values.heap_arguments.get(&parameter) {
                        positions.entry(Vec::new()).or_default().extend(sources);
                    }
                    for ((symbol, selected), sources) in values
                        .heap_argument_projections
                        .range((parameter, Vec::new())..)
                    {
                        if *symbol != parameter {
                            break;
                        }
                        positions
                            .entry(selected.clone())
                            .or_default()
                            .extend(sources);
                    }
                }
                let selected = super::return_projection::returned_positions(
                    positions
                        .iter()
                        .map(|(path, sources)| (path.as_slice(), sources)),
                    &path,
                );
                for values in [
                    &self.call_results.heap_argument_edges,
                    &self
                        .discovered_call_results
                        .borrow()
                        .origins
                        .heap_argument_edges,
                ] {
                    for (edges, suffix) in super::return_projection::returned_positions(
                        values
                            .range((parameter, Vec::new())..)
                            .take_while(|((symbol, _), _)| *symbol == parameter)
                            .map(|((_, path), sources)| (path.as_slice(), sources)),
                        &path,
                    ) {
                        pending.extend(edges.iter().map(|(source, prefix)| {
                            let mut path = prefix.clone();
                            path.extend_from_slice(&suffix);
                            (*source, path)
                        }));
                    }
                }
                if selected.is_empty() {
                    continue;
                }
                for (sources, suffix) in selected {
                    pending.extend(sources.iter().map(|source| (*source, suffix.clone())));
                }
                continue;
            }
            if let LatentSource::Unavailable { expr } = source
                && let Some(sources) = self.checked_value_sources(expr)
                && !sources.contains(&source)
            {
                pending.extend(sources.iter().map(|source| (*source, suffix.clone())));
                continue;
            }
            if suffix.is_empty() {
                resolved.insert(source);
            } else if let Some(application) = application {
                resolved.extend(self.project_value_origins(
                    &[source].into(),
                    &suffix,
                    state,
                    application,
                )?);
            } else {
                resolved.extend(self.project_parameter_origins([source], &suffix)?);
            }
        }
        Some(resolved)
    }
}
