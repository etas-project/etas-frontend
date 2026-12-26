use std::sync::Arc;

use crate::{BodyTypeOutput, SignatureEnvironment, TypeInterner, TypeOutput, TypeStore};

pub fn merge_body_deltas<'a>(
    base: &SignatureEnvironment,
    bodies: impl IntoIterator<Item = &'a BodyTypeOutput>,
) -> Result<TypeOutput, String> {
    let output = TypeOutput {
        facts: base.facts.clone(),
        store: Arc::new(TypeStore::with_base(base.types.clone())),
        diagnostics: base.diagnostics.to_vec(),
    };
    output.extend_body_deltas(base, bodies)
}

impl TypeOutput {
    /// Extend the monotone reachability closure. Existing IDs and reified
    /// expression facts stay in place. Each new body still has its own local
    /// type namespace relative to the original frozen signatures.
    pub fn extend_body_deltas<'a>(
        mut self,
        base: &SignatureEnvironment,
        bodies: impl IntoIterator<Item = &'a BodyTypeOutput>,
    ) -> Result<Self, String> {
        if !self
            .store
            .base()
            .is_some_and(|owner| owner.ptr_eq(&base.types))
        {
            return Err("type facts belong to a different signature type base".into());
        }
        let mut interner = TypeInterner::from_store(Arc::unwrap_or_clone(self.store));
        for body in bodies {
            let body_facts = super::remap::remap_body_delta(body, base, &mut interner)?;
            merge_facts(Arc::make_mut(&mut self.facts), body_facts)?;
            self.diagnostics.extend(body.diagnostics.iter().cloned());
        }
        // Enum layouts and the global representation budget apply to the
        // entire result, even when a round adds a single body.
        super::runtime_layouts::materialize(&self.facts, &mut interner)
            .map_err(|error| error.to_string())?;
        self.store = Arc::new(interner.into_store());
        Ok(self)
    }
}

pub fn merge_body_deltas_with_application<'a>(
    base: &crate::SignatureEnvironment,
    bodies: impl IntoIterator<Item = &'a crate::BodyTypeOutput>,
    application: &crate::InstantiatedBodyOutput,
) -> Result<crate::TypeOutput, String> {
    let bodies = bodies.into_iter().collect::<Vec<_>>();
    if bodies.iter().any(|body| body.owner == application.owner()) {
        return Err("instantiated body cannot replace a separately checked generic body".into());
    }
    merge_body_deltas(
        base,
        bodies.into_iter().chain(std::iter::once(&application.body)),
    )
}

fn merge_facts(facts: &mut crate::TypeFacts, body: crate::TypeFacts) -> Result<(), String> {
    facts
        .body_spec_dependencies
        .extend(body.body_spec_dependencies);
    for conformance in body.trace_spec_conformances {
        let target = facts
            .trace_spec_conformances
            .iter_mut()
            .find(|fact| {
                fact.item == conformance.item
                    && fact.symbol == conformance.symbol
                    && fact.span == conformance.span
            })
            .ok_or("instantiated trace conformance has no declaration fact")?;
        *target = conformance;
    }
    facts
        .body_type_dependencies
        .extend(body.body_type_dependencies);
    facts.type_generics.extend(body.type_generics);
    facts
        .external_type_aliases
        .extend(body.external_type_aliases);
    facts
        .reflection_type_identities
        .extend(body.reflection_type_identities);
    facts.expr_types.extend(body.expr_types);
    facts
        .declared_call_arguments
        .extend(body.declared_call_arguments);
    facts.agent_method_calls.extend(body.agent_method_calls);
    facts.trusted_literals.extend(body.trusted_literals);
    facts.source_flow_calls.extend(body.source_flow_calls);
    facts.library_flow_calls.extend(body.library_flow_calls);
    facts.checked_method_calls.extend(body.checked_method_calls);
    facts.bound_method_values.extend(body.bound_method_values);
    facts.existential_packs.extend(body.existential_packs);
    facts.reflections.extend(body.reflections);
    facts.agent_inferences.extend(body.agent_inferences);
    facts.agent_controllers.extend(body.agent_controllers);
    facts.std_intrinsic_calls.extend(body.std_intrinsic_calls);
    facts.action_calls.extend(body.action_calls);
    facts
        .definition_operations
        .extend(body.definition_operations);
    facts.handler_actions.extend(body.handler_actions);
    facts
        .continuation_bindings
        .extend(body.continuation_bindings);
    facts.task_owners.extend(body.task_owners);
    facts
        .deferred_handler_instantiations
        .extend(body.deferred_handler_instantiations);
    facts.expr_memory_places.extend(body.expr_memory_places);
    facts.stmt_types.extend(body.stmt_types);
    facts.pattern_types.extend(body.pattern_types);
    facts.type_refs.extend(body.type_refs);
    facts.enum_layouts.extend(body.enum_layouts);
    facts.symbol_types.extend(body.symbol_types);
    facts.agent_components.extend(body.agent_components);
    if facts.known_std_types.index_error.is_none() {
        facts.known_std_types.index_error = body.known_std_types.index_error;
    }
    if facts.known_std_types.budget_exceeded.is_none() {
        facts.known_std_types.budget_exceeded = body.known_std_types.budget_exceeded;
    }
    if facts.known_std_types.text_error.is_none() {
        facts.known_std_types.text_error = body.known_std_types.text_error;
    }
    facts
        .known_std_types
        .runtime_types
        .extend(body.known_std_types.runtime_types);
    facts
        .known_std_types
        .runtime_values
        .extend(body.known_std_types.runtime_values);
    if facts.known_std_types.json_value.is_none() {
        facts.known_std_types.json_value = body.known_std_types.json_value;
    }
    if facts.known_std_types.message.is_none() {
        facts.known_std_types.message = body.known_std_types.message;
    }
    if facts.known_std_types.source_iterator.is_none() {
        facts.known_std_types.source_iterator = body.known_std_types.source_iterator;
    }
    if facts.known_std_types.source_slice.is_none() {
        facts.known_std_types.source_slice = body.known_std_types.source_slice;
    }
    facts
        .known_std_types
        .trust_wrappers
        .extend(body.known_std_types.trust_wrappers);
    facts
        .known_std_types
        .storage_resources
        .extend(body.known_std_types.storage_resources);
    facts
        .known_std_types
        .execution
        .merge_missing(body.known_std_types.execution);
    if facts.known_std_types.priority_queue.is_none() {
        facts.known_std_types.priority_queue = body.known_std_types.priority_queue;
    }
    if facts.known_std_types.ordered_map.is_none() {
        facts.known_std_types.ordered_map = body.known_std_types.ordered_map;
    }
    if facts.known_std_types.ordered_set.is_none() {
        facts.known_std_types.ordered_set = body.known_std_types.ordered_set;
    }
    facts
        .known_std_types
        .support_constraints
        .extend(body.known_std_types.support_constraints);
    facts
        .known_std_types
        .iterables
        .extend(body.known_std_types.iterables);
    facts.resource_handles.extend(body.resource_handles);
    facts.item_signatures.extend(body.item_signatures);
    facts.action_signatures.extend(body.action_signatures);
    facts
        .qualified_action_signatures
        .extend(body.qualified_action_signatures);
    facts.index_facts.extend(body.index_facts);
    facts.field_projections.extend(body.field_projections);
    facts.slice_facts.extend(body.slice_facts);
    facts.checked_index_errors.extend(body.checked_index_errors);
    facts
        .generic_instantiations
        .extend(body.generic_instantiations);
    facts.try_facts.extend(body.try_facts);
    Ok(())
}
