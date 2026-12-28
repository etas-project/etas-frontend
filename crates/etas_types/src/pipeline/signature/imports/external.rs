use std::collections::HashMap;

mod constructors;
mod enums;
mod implementation_methods;
mod methods;
mod specs;
#[cfg(test)]
mod tests;
mod types;

use crate::{
    CallableSignature, ExternalCallableSpecSatisfactionFact, ExternalPackageKey,
    ExternalSignatureInput, ExternalTraceSpecConformanceFact, ExternalTraceSpecConformanceTarget,
    SpecImplFact, SpecKind, SpecMethodFact, SpecMethodIdentity, SpecSignature, SpecSuperBoundFact,
    SymbolTypeFact, Type, TypeConstructorId, TypeId, TypeSpecSatisfactionFact,
    lower::external::{
        lower_external_action_signature, lower_external_callable_generic_params,
        lower_external_effect_row, lower_external_type, lower_external_type_declaration,
        resolve_external_spec,
    },
    pipeline::context::TypePipelineContext,
};

#[derive(Clone, Debug, Default, serde::Serialize, serde::Deserialize, etas_core::RetainedSize)]
pub struct ExternalBindingState {
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    symbols: HashMap<(ExternalPackageKey, Vec<String>), SymbolTypeFact>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    scoped:
        HashMap<(ExternalPackageKey, Vec<String>), crate::facts::concurrency::ScopedCallbackFact>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    actions: HashMap<(ExternalPackageKey, Vec<String>), crate::EffectActionSignature>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    trace_specs: HashMap<(ExternalPackageKey, Vec<String>), ()>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    spec_signatures: HashMap<(ExternalPackageKey, Vec<String>), crate::ExternalSpecSignatureInput>,
}

impl ExternalBindingState {
    /// Partition only exact-path lookups in bind_external_signature_input.
    /// Alias and method resolution continue to use the complete declaration index.
    pub fn into_modules(self) -> std::collections::BTreeMap<Vec<String>, Self> {
        let mut modules = std::collections::BTreeMap::<Vec<String>, Self>::new();
        macro_rules! split {
            ($($field:ident),*) => {$(
                for (key, value) in self.$field {
                    let module = key.1[..key.1.len().saturating_sub(1)].to_vec();
                    modules.entry(module).or_default().$field.insert(key, value);
                }
            )*};
        }
        split!(symbols, scoped, actions, trace_specs, spec_signatures);
        modules
    }

    pub fn append_module(&mut self, module: Self) {
        self.symbols.extend(module.symbols);
        self.scoped.extend(module.scoped);
        self.actions.extend(module.actions);
        self.trace_specs.extend(module.trace_specs);
        self.spec_signatures.extend(module.spec_signatures);
    }
}

pub fn apply_external_signature_input(
    ctx: &mut TypePipelineContext<'_>,
    input: &ExternalSignatureInput,
) {
    let Some(state) = prepare_external_signature_input(ctx, input) else {
        return;
    };
    bind_external_signature_input(ctx, input, &state);
    apply_external_spec_facts(ctx, input);
}

pub(super) fn prepare_external_signature_input(
    ctx: &mut TypePipelineContext<'_>,
    input: &ExternalSignatureInput,
) -> Option<ExternalBindingState> {
    let mut state = ExternalBindingState::default();
    constructors::declare(ctx, input);
    specs::declare(ctx, input);
    if !types::prepare(ctx, input) {
        return None;
    }
    specs::prepare(ctx, input);
    let ExternalBindingState {
        symbols,
        scoped,
        actions,
        trace_specs,
        spec_signatures,
    } = &mut state;

    for metadata in &input.metadata {
        let Some(span) = package_binding_span(input, metadata.package) else {
            continue;
        };
        methods::prepare(ctx, metadata, span);
        for method in &metadata.methods {
            if let Some(role) = ctx
                .std_registry
                .execution_role(&etas_code::CallableId::method(method.identity.clone()))
            {
                ctx.signature_facts
                    .external_execution_roles
                    .insert(method.identity.clone(), role);
            }
        }
        for contract in &metadata.scoped_callbacks {
            if let etas_package_metadata::CallableContractTarget::Method(identity) =
                &contract.target
            {
                ctx.signature_facts
                    .external_scoped_methods
                    .insert(identity.clone(), contract.parameters.clone());
                ctx.signature_facts
                    .external_resource_boundaries
                    .insert(identity.clone(), contract.resource_boundaries.clone());
            }
        }
        for ty in &metadata.behavior_types {
            lower_external_type(ctx, span, ty);
        }
        for item in &metadata.types {
            let owner = ctx
                .signature_facts
                .reflection_declaration_identities
                .get(&item.path)
                .cloned()
                .map(etas_code::descriptor::GenericOwner::Declaration);
            let Some(parameters) = crate::lower::external::lower_external_scoped_generic_params(
                ctx,
                span,
                metadata.package,
                &item.path.join("."),
                &item.generic_params,
                owner.clone(),
            ) else {
                continue;
            };
            let previous = ctx.external_type_parameters.clone();
            ctx.external_type_parameters.extend(
                parameters
                    .iter()
                    .map(|parameter| (parameter.name.clone(), parameter.subject)),
            );
            let ty = lower_external_type_declaration(
                ctx,
                span,
                &item.path,
                &item.generic_params,
                item.ty.as_ref(),
            );
            ctx.external_type_parameters = previous;
            if !parameters.is_empty()
                && let Some(etas_code::descriptor::GenericOwner::Declaration(identity)) = owner
            {
                if matches!(
                    ctx.interner.store().get(ty),
                    Some(Type::Nominal(_) | Type::Enum(_))
                ) && let Err(reason) = ctx.interner.bind_canonical_nominal(ty, identity.clone())
                {
                    incomplete_external_type_facts(
                        ctx,
                        span,
                        format!(
                            "{reason}: import {}, requested {identity:?}, existing {:?}",
                            item.path.join("."),
                            ctx.interner.store().nominal_identity(ty)
                        ),
                    );
                    continue;
                }
            }
            let fact = match item.ty.as_ref() {
                Some(crate::ExternalTypeInput::Alias { .. }) => SymbolTypeFact::TypeAlias {
                    target: ty,
                    params: parameters.clone(),
                },
                _ if ctx.std_registry.lookup_qualified(&item.path).is_some_and(|symbol|
                    ctx.std_registry.declaration_key(symbol.id).is_some()
                    && matches!(&symbol.decl, etas_std::StdDecl::Type(declaration) if declaration.runtime_role.is_some())) => SymbolTypeFact::Type { constructor: TypeConstructorId(ty.0) },
                _ => {
                    let representation = match ctx.interner.store().get(ty) {
                        Some(Type::Nominal(nominal)) => nominal.representation,
                        _ => None,
                    };
                    SymbolTypeFact::NominalType {
                        constructor: TypeConstructorId(ty.0),
                        params: nominal_params(ctx, ty),
                        representation,
                    }
                }
            };
            if !matches!(
                item.ty.as_ref(),
                Some(crate::ExternalTypeInput::Alias { .. })
            ) {
                ctx.signature_facts.type_generics.insert(ty, parameters);
            }
            symbols.insert((metadata.package, item.path.clone()), fact);
        }
        for item in &metadata.values {
            if let Some(ty) = item
                .ty
                .as_ref()
                .map(|ty| lower_external_type(ctx, span, ty))
            {
                symbols.insert(
                    (metadata.package, item.path.clone()),
                    SymbolTypeFact::Value { ty },
                );
            }
        }
        for item in &metadata.enums {
            if let Some(facts) = enums::lower(ctx, span, metadata.package, item) {
                symbols.extend(
                    facts
                        .into_iter()
                        .map(|(path, fact)| ((metadata.package, path), fact)),
                );
            }
        }
        for item in &metadata.flows {
            let Some(generic_params) = lower_external_callable_generic_params(
                ctx,
                span,
                metadata.package,
                &item.path,
                &item.generic_params,
            ) else {
                continue;
            };
            let mut signature = CallableSignature {
                parameter_interface: Some(item.parameter_interface.clone()),
                generic_params,
                params: item
                    .params
                    .iter()
                    .map(|ty| lower_external_type(ctx, span, ty))
                    .collect(),
                output: lower_external_type(ctx, span, &item.output),
                effects: item
                    .effects
                    .as_ref()
                    .map(|row| lower_external_effect_row(ctx, span, row)),
                requested_actions: None,
            };
            if let Some(definition) = &item.definition {
                // Each overload keeps the checked public signature, including
                // source spec identities and its own parameter interface.
                let callable = etas_code::CallableId::declaration(definition.clone())
                    .expect("checked external flow definition");
                // The generated std query carries the bundle's checked
                // requested-action contract separately from its public row.
                signature.requested_actions = ctx
                    .signature_facts
                    .library_callable_signatures
                    .get(&callable)
                    .and_then(|checked| checked.requested_actions.clone());
                ctx.signature_facts
                    .library_callable_signatures
                    .insert(callable, signature.clone());
            }
            if let Some(contract) = metadata.scoped_callbacks.iter().find(|contract|
                matches!(&contract.target, etas_package_metadata::CallableContractTarget::Item(path) if path == &item.path))
            {
                if item.param_names.len() == signature.params.len()
                    && !contract.parameters.is_empty()
                    && contract.parameters.windows(2).all(|pair| pair[0] < pair[1])
                    && contract.resource_boundaries.windows(2).all(|pair| pair[0] < pair[1])
                    && contract.resource_boundaries.iter().all(|slot| contract.parameters.contains(slot))
                    && contract.parameters.iter().all(|slot| signature.params.get(*slot as usize)
                        .is_some_and(|ty| matches!(ctx.interner.store().get(*ty), Some(Type::Function(_)))))
                {
                    scoped.insert((metadata.package, item.path.clone()), crate::facts::concurrency::ScopedCallbackFact {
                        parameters: contract.parameters.clone(), parameter_names: item.param_names.clone(),
                        resource_boundaries: contract.resource_boundaries.clone(),
                    });
                } else {
                    incomplete_external_type_facts(ctx, span, "scoped callback contract differs from its imported signature".into());
                }
            }
            symbols.insert(
                (metadata.package, item.path.clone()),
                SymbolTypeFact::Flow {
                    signature: Box::new(signature),
                },
            );
        }
        for item in &metadata.agents {
            let contract = metadata
                .constructor_contracts
                .iter()
                .find(|contract| contract.agent && contract.path == item.path);
            let parameters = match contract.map(constructors::parameters).transpose() {
                Ok(Some(parameters)) => parameters,
                Ok(None) => item.generic_params.clone(),
                Err(error) => {
                    incomplete_external_type_facts(ctx, span, error.message);
                    continue;
                }
            };
            let owner = ctx
                .signature_facts
                .reflection_declaration_identities
                .get(&item.path)
                .cloned()
                .map(etas_code::descriptor::GenericOwner::Declaration);
            let Some(owner_parameters) =
                crate::lower::external::lower_external_scoped_generic_params(
                    ctx,
                    span,
                    metadata.package,
                    &item.path.join("."),
                    &parameters,
                    owner.clone(),
                )
            else {
                continue;
            };
            let Some(entry_parameters) = lower_external_callable_generic_params(
                ctx,
                span,
                metadata.package,
                &item.path,
                &item.generic_params,
            ) else {
                continue;
            };
            let component =
                lower_external_type_declaration(ctx, span, &item.path, &parameters, None);
            if !owner_parameters.is_empty()
                && let Some(etas_code::descriptor::GenericOwner::Declaration(identity)) = owner
            {
                if let Err(reason) = ctx
                    .interner
                    .bind_canonical_nominal(component, identity.clone())
                {
                    incomplete_external_type_facts(
                        ctx,
                        span,
                        format!(
                            "{reason}: import {}, requested {identity:?}, existing {:?}",
                            item.path.join("."),
                            ctx.interner.store().nominal_identity(component)
                        ),
                    );
                    continue;
                }
            }
            ctx.signature_facts
                .type_generics
                .insert(component, owner_parameters.clone());
            let previous = ctx.external_type_parameters.clone();
            ctx.external_type_parameters.extend(
                owner_parameters
                    .iter()
                    .map(|parameter| (parameter.name.clone(), parameter.subject)),
            );
            let state_result = contract
                .map(|contract| constructors::state(ctx, span, contract))
                .transpose();
            ctx.external_type_parameters = previous;
            let state = match state_result {
                Ok(state) => state,
                Err(error) => {
                    incomplete_external_type_facts(ctx, span, error.message);
                    continue;
                }
            };
            let default_entry = item.output.as_ref().map(|output| {
                let signature = CallableSignature {
                    parameter_interface: metadata.parameter_interfaces.get(&item.path).cloned(),
                    generic_params: entry_parameters,
                    params: item
                        .input
                        .iter()
                        .map(|ty| lower_external_type(ctx, span, ty))
                        .collect(),
                    output: lower_external_type(ctx, span, output),
                    effects: item
                        .effects
                        .as_ref()
                        .map(|row| lower_external_effect_row(ctx, span, row)),
                    requested_actions: None,
                };
                let callable_type = ctx.interner.intern(crate::Type::Function(crate::FlowType {
                    input: signature.params.clone(),
                    output: signature.output,
                    effects: signature.effects.clone(),
                }));
                std::sync::Arc::new(crate::AgentEntrySignature {
                    method: None,
                    callable_type,
                    callable: signature,
                })
            });
            let definition_type = crate::lower::code::agent_definition_type(
                &mut ctx.interner,
                &ctx.signature_facts.known_std_types.code,
                component,
            );
            let signature = crate::AgentSignature {
                component,
                state,
                definition_type,
                default_entry,
            };
            symbols.insert(
                (metadata.package, item.path.clone()),
                SymbolTypeFact::Agent {
                    signature: Box::new(signature),
                },
            );
        }
        for item in &metadata.tools {
            let Some(generic_params) = lower_external_callable_generic_params(
                ctx,
                span,
                metadata.package,
                &item.path,
                &item.generic_params,
            ) else {
                continue;
            };
            let signature = CallableSignature {
                parameter_interface: metadata.parameter_interfaces.get(&item.path).cloned(),
                generic_params,
                params: item
                    .input
                    .iter()
                    .map(|ty| lower_external_type(ctx, span, ty))
                    .collect(),
                output: lower_external_type(ctx, span, &item.output),
                effects: item
                    .effects
                    .as_ref()
                    .map(|row| lower_external_effect_row(ctx, span, row)),
                requested_actions: None,
            };
            symbols.insert(
                (metadata.package, item.path.clone()),
                SymbolTypeFact::Tool {
                    signature: Box::new(signature),
                },
            );
        }
        for item in &metadata.effects {
            symbols.insert(
                (metadata.package, item.path.clone()),
                SymbolTypeFact::Effect {
                    symbol: etas_hir::SymbolId(0),
                },
            );
        }
        for item in &metadata.trace_specs {
            trace_specs.insert((metadata.package, item.path.clone()), ());
        }
        for item in &metadata.spec_signatures {
            spec_signatures.insert((metadata.package, item.path.clone()), item.clone());
        }
        for action in &metadata.actions {
            if let Some(signature) =
                lower_external_action_signature(ctx, span, metadata.package, action)
            {
                ctx.signature_facts
                    .qualified_action_signatures
                    .insert(action.path.join("."), signature.clone());
                actions.insert((metadata.package, action.path.clone()), signature);
            }
        }
    }

    Some(state)
}

pub(super) fn bind_external_signature_input(
    ctx: &mut TypePipelineContext<'_>,
    input: &ExternalSignatureInput,
    state: &ExternalBindingState,
) {
    let ExternalBindingState {
        symbols,
        scoped,
        actions,
        trace_specs,
        spec_signatures,
    } = state;
    specs::bind_aliases(ctx, input);
    for binding in &input.symbol_bindings {
        if let Some(fact) = symbols
            .get(&(binding.package, binding.path.clone()))
            .cloned()
        {
            if let Some(role) = ctx
                .std_registry
                .lookup_qualified(&binding.path)
                .and_then(|symbol| ctx.std_registry.body_binding(symbol.id))
                .and_then(|body| ctx.std_registry.execution_role(&body.callable))
            {
                ctx.signature_facts
                    .source_execution_roles
                    .insert(binding.symbol, role);
            }
            if let Some(contract) = scoped.get(&(binding.package, binding.path.clone())) {
                ctx.signature_facts
                    .scoped_callbacks
                    .insert(binding.symbol, contract.clone());
            }
            if let SymbolTypeFact::Flow { signature } = &fact
                && let Some(standard) = ctx.std_registry.lookup_qualified(&binding.path)
                && ctx.std_registry.body_binding(standard.id).is_some()
            {
                // The SDK query and imported callable share the same checked
                // generic/nominal types; retaining a second std-lowered shape
                // would give returned values incompatible arena identities.
                ctx.signature_facts
                    .std_callable_signatures
                    .insert(standard.id, signature.as_ref().clone());
            }
            if matches!(&fact, SymbolTypeFact::Agent { .. }) {
                ctx.signature_facts.external_agent_reflections.insert(
                    binding.symbol,
                    crate::facts::reflection::ExternalAgentReflectionFact::Unavailable,
                );
            }
            ctx.signature_facts
                .symbol_types
                .insert(binding.symbol, fact);
        } else if let Some(signature) =
            spec_signatures.get(&(binding.package, binding.path.clone()))
        {
            ctx.signature_facts.symbol_types.insert(
                binding.symbol,
                SymbolTypeFact::Spec {
                    symbol: binding.symbol,
                },
            );
            if let Some(lowered) = lower_external_spec_signature(
                ctx,
                binding.package,
                binding.symbol,
                binding.span,
                signature,
            ) {
                ctx.signature_facts
                    .spec_signatures
                    .insert(binding.symbol, lowered);
            }
        } else if trace_specs.contains_key(&(binding.package, binding.path.clone())) {
            ctx.signature_facts.symbol_types.insert(
                binding.symbol,
                SymbolTypeFact::Spec {
                    symbol: binding.symbol,
                },
            );
            if let Some(signature) = empty_external_trace_spec_signature(
                binding.symbol,
                &binding.path,
                binding.span,
                ctx,
            ) {
                ctx.signature_facts
                    .spec_signatures
                    .insert(binding.symbol, signature);
            }
        }
    }
    ctx.signature_facts
        .external_definition_bindings
        .extend(input.definition_bindings.iter().cloned());
    ctx.signature_facts.external_type_declarations.extend(
        ctx.external_type_paths
            .iter()
            .map(|(path, ty)| (path.clone(), *ty)),
    );
    for (symbol, reflection) in &input.agent_reflections {
        if let crate::facts::reflection::ExternalAgentReflectionFact::Available { header, .. } =
            reflection
            && ctx.signature_facts.external_definition_bindings.get(symbol)
                != Some(&header.identity)
        {
            if let Some(binding) = input
                .symbol_bindings
                .iter()
                .find(|binding| binding.symbol == *symbol)
            {
                incomplete_external_type_facts(
                    ctx,
                    binding.span,
                    "external agent reflection disagrees with its canonical import identity".into(),
                );
            }
            continue;
        }
        if matches!(
            ctx.signature_facts.symbol_types.get(symbol),
            Some(SymbolTypeFact::Agent { .. })
        ) {
            ctx.signature_facts
                .external_agent_reflections
                .insert(*symbol, reflection.clone());
        } else if let Some(binding) = input
            .symbol_bindings
            .iter()
            .find(|binding| binding.symbol == *symbol)
        {
            incomplete_external_type_facts(
                ctx,
                binding.span,
                "external agent reflection has no checked agent signature".into(),
            );
        }
    }
    for binding in &input.action_bindings {
        if let Some(signature) = actions
            .get(&(binding.package, binding.path.clone()))
            .cloned()
        {
            ctx.signature_facts.symbol_types.insert(
                binding.symbol,
                SymbolTypeFact::EffectAction {
                    signature: Box::new(signature.clone()),
                },
            );
            ctx.signature_facts
                .action_signatures
                .insert(binding.symbol, signature);
        }
    }
}

pub(super) fn apply_external_spec_facts(
    ctx: &mut TypePipelineContext<'_>,
    input: &ExternalSignatureInput,
) {
    for metadata in &input.metadata {
        let Some(package_span) = package_binding_span(input, metadata.package) else {
            continue;
        };
        methods::apply(ctx, metadata, package_span);
        for implementation in &metadata.spec_impls {
            let generic_params = if let Some(owner) = &implementation.owner {
                let Some(parameters) = crate::lower::external::lower_external_scoped_generic_params(
                    ctx,
                    package_span,
                    metadata.package,
                    "spec implementation",
                    &implementation.generic_params,
                    Some(etas_code::descriptor::GenericOwner::Implementation(
                        owner.clone(),
                    )),
                ) else {
                    continue;
                };
                parameters
            } else {
                match implementation_methods::owner_parameters(ctx, &implementation.methods) {
                    Ok(parameters) => parameters,
                    Err(reason) => {
                        incomplete_external_type_facts(ctx, package_span, reason);
                        continue;
                    }
                }
            };
            let spec = match resolve_external_spec(
                ctx,
                metadata.package,
                &implementation.spec,
                implementation.args.len(),
            ) {
                Ok(spec) => spec,
                Err(reason) => {
                    incomplete_external_type_facts(
                        ctx,
                        package_span,
                        format!(
                            "external spec implementation references `{}`: {reason}",
                            implementation.spec.join(".")
                        ),
                    );
                    continue;
                }
            };
            let span =
                binding_span(input, metadata.package, &implementation.spec).unwrap_or(package_span);
            let self_type = lower_external_type(ctx, span, &implementation.self_type);
            let args = implementation
                .args
                .iter()
                .map(|arg| lower_external_type(ctx, span, arg))
                .collect::<Vec<_>>();
            if !implementation_methods::apply(
                ctx,
                metadata.package,
                package_span,
                self_type,
                &spec,
                &args,
                &implementation.methods,
            ) {
                continue;
            }
            let spec_symbol = match spec {
                crate::CheckedSpecRef::Source(symbol) => symbol,
                crate::CheckedSpecRef::Std(path) => {
                    record_std_spec_evidence(ctx, self_type, path, args, generic_params);
                    continue;
                }
                crate::CheckedSpecRef::External(spec) => {
                    ctx.signature_facts.external_specs.impls.push(
                        crate::facts::specs::ExternalSpecImplFact {
                            generic_params,
                            self_type,
                            spec,
                            args,
                        },
                    );
                    continue;
                }
                crate::CheckedSpecRef::Canonical(spec) => {
                    ctx.signature_facts.canonical_specs.impls.push(
                        crate::facts::specs::CanonicalSpecImplFact {
                            generic_params,
                            self_type,
                            spec,
                            args,
                        },
                    );
                    continue;
                }
            };
            ctx.signature_facts.spec_impls.push(SpecImplFact {
                implementation: None,
                generic_params,
                self_type,
                spec_symbol,
                args,
                methods: Vec::new(),
                impl_group: ctx.signature_facts.spec_impls.len() as u32,
                span,
            });
        }
        for fact in &metadata.type_spec_satisfactions {
            let span = binding_span(input, metadata.package, &fact.spec).unwrap_or(package_span);
            let spec =
                match resolve_external_spec(ctx, metadata.package, &fact.spec, fact.args.len()) {
                    Ok(spec) => spec,
                    Err(reason) => {
                        incomplete_external_type_facts(
                            ctx,
                            package_span,
                            format!(
                                "external type satisfaction references `{}`: {reason}",
                                fact.spec.join(".")
                            ),
                        );
                        continue;
                    }
                };
            let self_type = lower_external_type(ctx, span, &fact.self_type);
            let args = fact
                .args
                .iter()
                .map(|arg| lower_external_type(ctx, span, arg))
                .collect();
            let spec_symbol = match spec {
                crate::CheckedSpecRef::Source(symbol) => symbol,
                crate::CheckedSpecRef::Std(path) => {
                    record_std_spec_evidence(ctx, self_type, path, args, Vec::new());
                    continue;
                }
                crate::CheckedSpecRef::External(spec) => {
                    ctx.signature_facts.external_specs.impls.push(
                        crate::facts::specs::ExternalSpecImplFact {
                            generic_params: Vec::new(),
                            self_type,
                            spec,
                            args,
                        },
                    );
                    continue;
                }
                crate::CheckedSpecRef::Canonical(spec) => {
                    ctx.signature_facts.canonical_specs.impls.push(
                        crate::facts::specs::CanonicalSpecImplFact {
                            generic_params: Vec::new(),
                            self_type,
                            spec,
                            args,
                        },
                    );
                    continue;
                }
            };
            ctx.signature_facts
                .type_spec_satisfactions
                .push(TypeSpecSatisfactionFact {
                    self_type,
                    spec_symbol,
                    args,
                    impl_group: ctx.signature_facts.type_spec_satisfactions.len() as u32,
                    span,
                });
        }
        for fact in &metadata.callable_spec_satisfactions {
            let span = contract_span(input, metadata.package, &fact.item, package_span);
            let args = fact
                .args
                .iter()
                .map(|arg| lower_external_type(ctx, span, arg))
                .collect();
            ctx.signature_facts
                .external_callable_spec_satisfactions
                .push(ExternalCallableSpecSatisfactionFact {
                    item: fact.item.clone(),
                    spec: fact.spec.clone(),
                    args,
                    span,
                });
        }
        for fact in &metadata.trace_spec_conformances {
            let span = contract_span(input, metadata.package, &fact.item, package_span);
            let target = match &fact.target {
                crate::ExternalTraceSpecConformanceTargetInput::Inline => {
                    ExternalTraceSpecConformanceTarget::Inline
                }
                crate::ExternalTraceSpecConformanceTargetInput::Named {
                    spec,
                    definition,
                    args,
                } => ExternalTraceSpecConformanceTarget::Named {
                    spec: spec.clone(),
                    definition: definition.clone(),
                    args: args
                        .iter()
                        .map(|arg| lower_external_type(ctx, span, arg))
                        .collect(),
                },
            };
            ctx.signature_facts.external_trace_spec_conformances.push(
                ExternalTraceSpecConformanceFact {
                    package: metadata.package.0,
                    item: fact.item.clone(),
                    target,
                    span,
                },
            );
        }
    }
}

fn contract_span(
    input: &ExternalSignatureInput,
    package: ExternalPackageKey,
    target: &etas_package_metadata::CallableContractTarget,
    package_span: etas_core::Span,
) -> etas_core::Span {
    match target {
        etas_package_metadata::CallableContractTarget::Item(path) => {
            binding_span(input, package, path).unwrap_or(package_span)
        }
        etas_package_metadata::CallableContractTarget::Method(_) => package_span,
    }
}

fn binding_span(
    input: &ExternalSignatureInput,
    package: ExternalPackageKey,
    path: &[String],
) -> Option<etas_core::Span> {
    input
        .symbol_bindings
        .iter()
        .find(|binding| binding.package == package && binding.path == path)
        .map(|binding| binding.span)
        .or_else(|| {
            input
                .action_bindings
                .iter()
                .find(|binding| binding.package == package && binding.path == path)
                .map(|binding| binding.span)
        })
}

fn package_binding_span(
    input: &ExternalSignatureInput,
    package: ExternalPackageKey,
) -> Option<etas_core::Span> {
    if let Some((_, span)) = input
        .package_anchors
        .iter()
        .find(|(key, _)| *key == package)
    {
        return Some(*span);
    }
    input
        .symbol_bindings
        .iter()
        .find(|binding| binding.package == package)
        .map(|binding| binding.span)
        .or_else(|| {
            input
                .action_bindings
                .iter()
                .find(|binding| binding.package == package)
                .map(|binding| binding.span)
        })
}

fn record_std_spec_evidence(
    ctx: &mut TypePipelineContext<'_>,
    self_type: TypeId,
    spec: Vec<String>,
    args: Vec<TypeId>,
    generic_params: Vec<crate::CallableGenericParam>,
) {
    let evidence = crate::CheckedStdSpecImplFact {
        generic_params,
        self_type,
        spec,
        args,
    };
    // Metadata may contain both an impl and its materialized satisfaction.
    if !ctx.signature_facts.std_spec_impls.contains(&evidence) {
        ctx.signature_facts.std_spec_impls.push(evidence);
    }
}

fn lower_external_spec_signature(
    ctx: &mut TypePipelineContext<'_>,
    package: ExternalPackageKey,
    symbol: etas_hir::SymbolId,
    span: etas_core::Span,
    signature: &crate::ExternalSpecSignatureInput,
) -> Option<SpecSignature> {
    let Some(name) = signature.path.last().cloned() else {
        incomplete_external_type_facts(
            ctx,
            span,
            "external spec signature has an empty canonical path".to_owned(),
        );
        return None;
    };
    let identity = crate::facts::specs::ExternalSpecIdentity {
        package: package.0,
        path: signature.path.clone(),
    };
    let Some(checked) = ctx.signature_facts.external_specs.signatures.get(&identity) else {
        incomplete_external_type_facts(
            ctx,
            span,
            "external spec has no checked signature facts".into(),
        );
        return None;
    };
    if checked.methods.len() != signature.methods.len()
        || checked.methods.iter().zip(&signature.methods).any(|(checked, input)| {
            checked.name != input.name
                || !matches!(&checked.identity, SpecMethodIdentity::External { package: owner, path } if *owner == package.0 && *path == input.path)
                || checked.signature.is_some() != input.signature.is_some()
        })
    {
        incomplete_external_type_facts(ctx, span, "external spec method facts do not match checked metadata".into());
        return None;
    }
    let methods = checked.methods.clone();
    let mut super_specs = Vec::with_capacity(signature.super_specs.len());
    for bound in &signature.super_specs {
        let super_spec = match resolve_external_spec(ctx, package, &bound.spec, bound.args.len()) {
            Ok(spec) => spec,
            Err(reason) => {
                incomplete_external_type_facts(ctx, span, reason);
                return None;
            }
        };
        super_specs.push(SpecSuperBoundFact {
            spec_symbol: symbol,
            super_spec,
            args: bound
                .args
                .iter()
                .map(|arg| lower_external_type(ctx, span, arg))
                .collect(),
        });
    }
    Some(SpecSignature {
        symbol,
        name,
        kind: match signature.kind {
            crate::ExternalSpecKindInput::Type => SpecKind::TypeSpec,
            crate::ExternalSpecKindInput::Callable => SpecKind::CallableSpec,
            crate::ExternalSpecKindInput::Trace => SpecKind::TraceSpec,
        },
        params: Vec::new(),
        param_names: signature.param_names.clone(),
        callable: signature.callable.as_ref().and_then(|callable| {
            let generic_params = lower_external_callable_generic_params(
                ctx,
                span,
                package,
                &callable.path,
                &callable.generic_params,
            )?;
            Some(CallableSignature {
                parameter_interface: Some(callable.parameter_interface.clone()),
                generic_params,
                params: callable
                    .params
                    .iter()
                    .map(|ty| lower_external_type(ctx, span, ty))
                    .collect(),
                output: lower_external_type(ctx, span, &callable.output),
                effects: callable
                    .effects
                    .as_ref()
                    .map(|row| lower_external_effect_row(ctx, span, row)),
                requested_actions: None,
            })
        }),
        methods,
        super_specs,
    })
}

fn lower_external_spec_methods(
    ctx: &mut TypePipelineContext<'_>,
    package: ExternalPackageKey,
    span: etas_core::Span,
    signature: &crate::ExternalSpecSignatureInput,
) -> Option<Vec<SpecMethodFact>> {
    let mut methods = Vec::with_capacity(signature.methods.len());
    for method in &signature.methods {
        let callable = if let Some(signature) = &method.signature {
            let generic_params = lower_external_callable_generic_params(
                ctx,
                span,
                package,
                &signature.path,
                &signature.generic_params,
            )?;
            Some(CallableSignature {
                parameter_interface: Some(signature.parameter_interface.clone()),
                generic_params,
                params: signature
                    .params
                    .iter()
                    .map(|ty| lower_external_type(ctx, span, ty))
                    .collect(),
                output: lower_external_type(ctx, span, &signature.output),
                effects: signature
                    .effects
                    .as_ref()
                    .map(|row| lower_external_effect_row(ctx, span, row)),
                requested_actions: None,
            })
        } else {
            None
        };
        methods.push(SpecMethodFact {
            identity: SpecMethodIdentity::External {
                package: package.0,
                path: method.path.clone(),
            },
            name: method.name.clone(),
            parameter_names: method
                .signature
                .as_ref()
                .map(|signature| signature.param_names.clone())
                .unwrap_or_default(),
            updating_receiver: method.updating_receiver,
            receiver_param: method.receiver_param,
            signature: callable,
        });
    }
    Some(methods)
}

fn empty_external_trace_spec_signature(
    symbol: etas_hir::SymbolId,
    path: &[String],
    span: etas_core::Span,
    ctx: &mut TypePipelineContext<'_>,
) -> Option<SpecSignature> {
    let Some(name) = path.last().cloned() else {
        incomplete_external_type_facts(
            ctx,
            span,
            "external trace spec has an empty canonical path".to_owned(),
        );
        return None;
    };
    Some(SpecSignature {
        symbol,
        name,
        kind: SpecKind::TraceSpec,
        params: Vec::new(),
        param_names: Vec::new(),
        callable: None,
        methods: Vec::new(),
        super_specs: Vec::new(),
    })
}

fn incomplete_external_type_facts(
    ctx: &mut TypePipelineContext<'_>,
    span: etas_core::Span,
    message: String,
) {
    ctx.diagnostics.push(etas_core::Diagnostic::type_check(
        etas_core::TypeDiagnosticCode::IncompleteTypeFacts,
        span,
        message,
    ));
}

fn nominal_params(ctx: &TypePipelineContext<'_>, ty: crate::TypeId) -> Vec<String> {
    match ctx.interner.store().get(ty) {
        Some(crate::Type::Nominal(nominal)) => nominal.params.clone(),
        _ => Vec::new(),
    }
}
