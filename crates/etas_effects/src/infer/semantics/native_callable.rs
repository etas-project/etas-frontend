use etas_hir::{HirExpr, HirExprId, SymbolDef};
use std::collections::{BTreeMap, BTreeSet};

use super::{
    callable_summary::{CallableSummaryInstantiation, CallableSummaryMode, CallableSummaryPlan},
    engine::EffectSemantics,
    specialize::{EffectSpecializationError, TraceArgumentBinding, TraceArgumentBindings},
    state::{EffectState, LatentSource},
};
use crate::{
    EffectUnit, ParameterCallTarget,
    facts::{CallableEnvironment, CallableEnvironmentId},
};

fn invalid(reason: &str) -> EffectSpecializationError {
    EffectSpecializationError::InvalidCallableEnvironment {
        reason: reason.into(),
    }
}

impl EffectSemantics<'_> {
    pub(crate) fn capture_native_callable(
        &self,
        unit: EffectUnit,
        application: HirExprId,
        bindings: &TraceArgumentBindings,
        state: &EffectState,
        environment: Option<CallableEnvironmentId>,
    ) -> Result<LatentSource, EffectSpecializationError> {
        if !matches!(unit, EffectUnit::AnonymousFlow { .. }) {
            return Ok(LatentSource::Unit(unit));
        }
        let generics = self.native_creation_generics(
            unit.owner()
                .ok_or_else(|| invalid("captured lambda has no owner"))?,
            application,
            state,
            environment,
        )?;
        self.capture_native_callable_with_generics(
            unit,
            application,
            bindings,
            state,
            Some(generics),
        )
    }

    pub(super) fn capture_native_callable_with_generics(
        &self,
        unit: EffectUnit,
        application: HirExprId,
        bindings: &TraceArgumentBindings,
        state: &EffectState,
        generics: Option<super::callable_generics::GenericValues>,
    ) -> Result<LatentSource, EffectSpecializationError> {
        let EffectUnit::AnonymousFlow { value, .. } = unit else {
            return Ok(LatentSource::Unit(unit));
        };
        let Some(HirExpr::Lambda { scope, .. }) = self.hir.exprs.get(value) else {
            return Ok(LatentSource::Unit(unit));
        };
        let mut ancestor_scopes = BTreeSet::new();
        let mut parent = self
            .hir
            .scopes
            .get(*scope)
            .ok_or_else(|| invalid("lambda lexical scope is missing"))?
            .parent;
        while let Some(scope) = parent {
            if !ancestor_scopes.insert(scope) {
                return Err(invalid("lambda lexical scope graph is cyclic"));
            }
            parent = self
                .hir
                .scopes
                .get(scope)
                .ok_or_else(|| invalid("lambda parent lexical scope is missing"))?
                .parent;
        }
        let mut pending = Vec::new();
        let symbols = self.lambda_referenced_symbols(value).map_err(invalid)?;
        for symbol in symbols {
            let data = self
                .hir
                .symbols
                .get(symbol)
                .ok_or_else(|| invalid("captured symbol is missing"))?;
            if !matches!(
                data.def,
                SymbolDef::Param { .. }
                    | SymbolDef::Local { .. }
                    | SymbolDef::PatternBinding { .. }
            ) {
                continue;
            }
            if !self.symbol_type_contains_flow(symbol)
                && !self
                    .symbol_value_type(symbol)
                    .is_some_and(|ty| self.type_has_parameters(ty))
            {
                continue;
            }
            let scope = self
                .symbol_lexical_scopes
                .get(&symbol)
                .copied()
                .flatten()
                .ok_or_else(|| {
                    invalid("captured symbol has no unique lexical declaration scope")
                })?;
            if !ancestor_scopes.contains(&scope) {
                continue;
            }
            match data.def {
                SymbolDef::Param { owner, .. } => {
                    pending.push(LatentSource::Parameter { owner, symbol })
                }
                SymbolDef::Local { .. } | SymbolDef::PatternBinding { .. } => {
                    use crate::infer::analysis::dependencies::InputFact;
                    // A published capture is immutable during this sweep. Its
                    // consumers depend on that value, independently of other
                    // expression facts in the closure's enclosing item.
                    self.dependencies.read(InputFact::Capture(unit));
                    let sources = self
                        .captured_values
                        .get(&unit)
                        .and_then(|capture| capture.symbol_sources(symbol))
                        .or_else(|| {
                            if let Some(owner) = unit.owner() {
                                self.dependencies.read(InputFact::BodyFacts(owner));
                            }
                            self.discovered_value_captures
                                .get(&unit)
                                .and_then(|capture| capture.symbol_sources(symbol))
                        })
                        .ok_or_else(|| {
                            invalid("lambda's creation-time callable source is missing")
                        })?;
                    pending.extend(sources);
                }
                _ => {}
            }
        }
        let parameters = pending
            .iter()
            .filter_map(|source| match source {
                LatentSource::Parameter { symbol, .. } => Some(*symbol),
                LatentSource::Projection(id) => self
                    .parameter_projection(*id)
                    .map(|projection| projection.parameter),
                _ => None,
            })
            .collect();
        // Select captured fields at this application boundary, while the complete
        // argument expression is available. Joining a record's callbacks first
        // would lose which checked field is used by this or a nested closure.
        pending.extend(
            self.lambda_projected_captures(value, state, &parameters)
                .map_err(invalid)?,
        );
        let mut visited = BTreeSet::new();
        let mut parameters = BTreeMap::new();
        while let Some(source) = pending.pop() {
            if !visited.insert(source) {
                continue;
            }
            match source {
                LatentSource::Projection(id) => {
                    let target = ParameterCallTarget::Projection(id);
                    let projection = self
                        .parameter_projection(id)
                        .ok_or_else(|| invalid("captured projection has no checked type"))?;
                    let mut ty = projection.ty;
                    if let Some(generics) = &generics
                        && self.native_generic_interface(projection.owner).is_some_and(
                            |parameters| {
                                parameters.iter().all(|(key, _)| generics.contains_key(key))
                            },
                        )
                    {
                        let (types, rows) =
                            self.native_environment_generics(projection.owner, generics)?;
                        let parameters =
                            self.native_environment_type_parameters(projection.owner, generics)?;
                        let names = types.into_iter().collect();
                        let rows = self.type_row_arguments(&rows, state.owner)?;
                        ty = self
                            .type_substitution(&names)
                            .with_type_parameters(&parameters)
                            .with_effect_arguments(&rows)
                            .substitute(ty)?;
                    }
                    if !self.type_contains_flow(ty) && !self.type_has_parameters(ty) {
                        parameters.insert(target, BTreeSet::new());
                        continue;
                    }
                    let origins = match self.trace_argument(
                        target,
                        "captured projected parameter",
                        bindings,
                        state,
                    )? {
                        Some(binding) => {
                            self.trace_argument_origins_at(&binding, state, application)?
                        }
                        None => [source].into(),
                    };
                    parameters.insert(target, origins);
                }

                LatentSource::Parameter { owner, symbol } => {
                    let target = ParameterCallTarget::Native(symbol);
                    let origins = match bindings.get(&target) {
                        Some(binding) => {
                            self.trace_argument_origins_at(binding, state, application)?
                        }
                        None if state.owner == Some(owner) => [source].into(),
                        None => {
                            return Err(invalid(
                                "captured callback parameter has no checked invocation binding",
                            ));
                        }
                    };
                    parameters.insert(target, origins);
                    let ty = self
                        .symbol_value_type(symbol)
                        .ok_or_else(|| invalid("captured parameter has no checked type"))?;
                    let declared = self.value_payload_paths(ty).ok_or_else(|| {
                        invalid("captured parameter payload exceeds the analysis budget")
                    })?;
                    let mut paths = declared.clone();
                    paths.extend(self.bound_input_paths(&[source].into(), bindings)?);
                    for path in paths {
                        let target = if declared.contains(&path) {
                            ParameterCallTarget::Projection(self.intern_parameter_projection(
                                owner,
                                symbol,
                                path.clone(),
                            )?)
                        } else {
                            self.intern_external_parameter_projection(
                                ParameterCallTarget::Native(symbol),
                                path.clone(),
                            )
                            .ok_or_else(|| {
                                invalid("captured argument projection has no checked identity")
                            })?
                        };
                        let origins = match self.trace_argument(
                            target,
                            "captured parameter payload",
                            bindings,
                            state,
                        )? {
                            Some(binding) => {
                                self.trace_argument_origins_at(&binding, state, application)?
                            }
                            None => [LatentSource::Projection(
                                self.intern_parameter_projection(owner, symbol, path)?,
                            )]
                            .into(),
                        };
                        parameters.insert(target, origins);
                    }
                }
                LatentSource::Metadata(source) => {
                    if let Some(id) = source.environment {
                        for origins in self.callable_environment(id)?.parameters.into_values() {
                            pending.extend(origins);
                        }
                    }
                }
                LatentSource::FrozenContract {
                    environment: Some(environment),
                    ..
                }
                | LatentSource::Captured { environment, .. } => {
                    for origins in self
                        .callable_environment(environment)?
                        .parameters
                        .into_values()
                    {
                        pending.extend(origins);
                    }
                }
                LatentSource::MethodResultProjection(id) => {
                    let environment = self.method_result_environment(id).ok_or_else(|| {
                        invalid("captured method result has no checked environment")
                    })?;
                    pending.extend(
                        self.callable_environment(environment)?
                            .parameters
                            .into_values()
                            .flatten(),
                    );
                }
                LatentSource::Existential { environment, .. }
                | LatentSource::MetadataObject(crate::MetadataObjectSource {
                    environment: Some(environment),
                    ..
                }) => {
                    for origins in self
                        .callable_environment(environment)?
                        .parameters
                        .into_values()
                    {
                        pending.extend(origins);
                    }
                }
                _ => {}
            }
        }
        // An invocation already binds its lexical generics. Only an actual
        // free-parameter capture needs a separate creation environment here.
        if parameters.is_empty() && generics.as_ref().is_none_or(|values| values.is_empty()) {
            return Ok(LatentSource::Unit(unit));
        }
        let generics = match generics {
            Some(generics) => generics,
            None => self.lexical_generic_values(
                unit.owner()
                    .ok_or_else(|| invalid("captured lambda has no owner"))?,
            )?,
        };
        let owner = state
            .owner
            .ok_or_else(|| invalid("captured callable has no current checked owner"))?;
        let id = CallableEnvironmentId {
            generic_context: CallableEnvironment::generic_identity(&generics),
            instance: None,
            scope: Some(self.callable_environment_scope(owner)?),
            origin: self.callable_environment_site(value)?,
            application: self.callable_environment_site(application)?,
        };
        self.record_callable_environment(
            id,
            CallableEnvironment {
                invocation_origin: None,
                invocation_inputs: Default::default(),
                owner,
                parameters,
                generics,
            },
        )?;
        Ok(LatentSource::Captured {
            unit,
            environment: id,
        })
    }

    pub(super) fn prepare_native_value_summary(
        &self,
        unit: EffectUnit,
        environment: CallableEnvironmentId,
        span: etas_core::Span,
        mode: CallableSummaryMode,
    ) -> Result<CallableSummaryPlan, EffectSpecializationError> {
        let snapshot = self.callable_environment(environment)?;
        let owner = unit
            .owner()
            .ok_or_else(|| invalid("captured callable has no checked owner"))?;
        let (types, rows) = self.native_environment_generics(owner, &snapshot.generics)?;
        let type_parameters = self.native_environment_type_parameters(owner, &snapshot.generics)?;
        let template = self
            .latent_leaf_summary(LatentSource::Unit(unit), span)
            .ok_or_else(|| invalid("captured callable has no solved template summary"))?;
        let mut template = self.specialize_summary_with_residual_bindings(
            &template,
            &[],
            &types,
            &type_parameters,
            &rows,
            None,
            Some(snapshot.owner),
        )?;
        let mut bindings = snapshot
            .parameters
            .into_iter()
            .map(|(target, sources)| (target, TraceArgumentBinding::Origins(sources)))
            .collect::<TraceArgumentBindings>();
        let mut invocation_state = EffectState::for_unit(unit);
        invocation_state.owner = Some(snapshot.owner);
        invocation_state.application = Some(Self::callable_invocation_context(environment));
        self.observe_heap_arguments(unit, &bindings, &invocation_state);
        let mut symbolic_parameters = self
            .unit_params(unit)
            .ok_or_else(|| invalid("captured callable has no checked parameter interface"))?
            .into_iter()
            .map(ParameterCallTarget::Native)
            .collect::<BTreeSet<_>>();
        if mode == CallableSummaryMode::Descriptor
            && matches!(unit, EffectUnit::AnonymousFlow { .. })
        {
            symbolic_parameters.extend(self.lexical_callable_parameters(unit)?);
        }
        self.bind_spec_method_arguments(
            &template,
            &mut bindings,
            || Ok(environment.application),
            &invocation_state,
            super::callable_generics::ScopedGenericArguments {
                types: &types,
                parameters: Some(&type_parameters),
                rows: &rows,
            },
            &mut symbolic_parameters,
            true,
        )?;
        if mode == CallableSummaryMode::Descriptor {
            let type_arguments = types.iter().cloned().collect();
            let mut substitution = self
                .type_substitution(&type_arguments)
                .with_type_parameters(&type_parameters);
            let mut remap = |sources: &mut BTreeSet<crate::CallableReturnSource>| -> Result<(), EffectSpecializationError> {
                let mapped = sources.iter().map(|source| {
                    use crate::CallableReturnSource as S;
                    if let S::Projection(id) = source {
                        let projection = self.parameter_projection(*id).ok_or_else(|| invalid("returned callback projection is missing"))?;
                        // Generic adapters may return data after instantiation.
                        // Its checked type proves an empty callable payload,
                        // without trying to invoke a data-producing callback.
                        let ty = substitution.substitute(projection.ty).map_err(|error| {
                            if let etas_types::TypeSubstitutionError::UnmaterializedType(ty) = &error {
                                self.requested_types.borrow_mut().push(ty.clone());
                            }
                            EffectSpecializationError::from(error)
                        })?;
                        if !self.type_contains_flow(ty) && !self.type_has_parameters(ty) {
                            return Ok(BTreeSet::new());
                        }
                        let target = ParameterCallTarget::Projection(*id);
                        let actual_application = !projection.call_inputs.is_empty();
                        if bindings.contains_key(&target) || bindings.contains_key(&ParameterCallTarget::Native(projection.parameter)) {
                            if let Some(binding) = self.trace_argument(target, "captured returned payload", &bindings, &invocation_state)?
                                && (actual_application || matches!(&binding, TraceArgumentBinding::Origins(origins) if !origins.iter().any(|origin| matches!(origin, LatentSource::Unavailable { .. }))))
                            {
                                let origins = if let Some(application) = projection.call_inputs.values().next().map(|inputs| inputs.call) {
                                    self.trace_argument_origins_at(&binding, &invocation_state, application)?
                                } else if let TraceArgumentBinding::ProjectedOrigins { sources, path } = &binding {
                                    self.descriptor_projected_origins(sources, path, &invocation_state).ok_or_else(|| invalid("captured returned payload has no checked selected origins"))?
                                } else { self.trace_argument_origins(&binding, &invocation_state)? };
                                let origins = origins.into_iter().collect::<Vec<_>>();
                                return self.returned_callable_sources(&invocation_state, &origins)
                                    .ok_or_else(|| invalid(&format!("captured callback result {id} has unavailable checked origins: {:?}", origins.iter().take(8).collect::<Vec<_>>())));
                            }
                        }
                    }
                    let mut source = source.clone();
                    let captured = match &mut source {
                        S::Captured { environment, .. } | S::Existential { environment, .. } => Some(environment),
                        S::FrozenContract { environment, .. } => environment.as_mut(),
                        S::Metadata(source) => source.environment.as_mut(),
                        S::MetadataObject(source) => source.environment.as_mut(),
                        S::Reference(reference) => reference.environment.as_mut(),
                        _ => None,
                    };
                    if let Some(captured) = captured {
                        *captured = self.instantiate_returned_callable_environment(
                            *captured, environment.application, &bindings, &invocation_state,
                            super::callable_generics::ScopedGenericArguments {
                                types: &types, parameters: Some(&type_parameters), rows: &rows,
                            },
                        )?;
                    }
                    Ok(BTreeSet::from([source]))
                }).collect::<Result<Vec<_>, EffectSpecializationError>>()?;
                *sources = mapped.into_iter().flatten().collect();
                Ok(())
            };
            if let Some(exits) = &mut template.exits {
                for exit in &mut exits.exits {
                    let observation = match &mut exit.outcome {
                        crate::CallableOutcome::Returned { observation, .. }
                        | crate::CallableOutcome::HandlerFinished { observation, .. }
                        | crate::CallableOutcome::HandlerResumed { observation, .. } => {
                            Some(observation)
                        }
                        _ => None,
                    };
                    if let Some(crate::ReturnObservation::CallableSources(sources)) = observation {
                        remap(sources)?;
                    }
                }
                for sources in exits.value_projections.values_mut() {
                    if let crate::ProjectedReturnSources::Known(sources) = sources {
                        remap(sources)?;
                    }
                }
            }
        }
        // The suspension and metadata passes consume the same checked capture
        // facts; retain projected invocation bindings resolved above.
        let mut captured_facts = self.callable_environment(environment)?;
        for (target, binding) in &bindings {
            if let TraceArgumentBinding::Origins(origins) = binding {
                captured_facts.parameters.insert(*target, origins.clone());
            }
        }
        self.record_callable_environment(environment, captured_facts)?;
        let bindings = bindings
            .into_iter()
            .map(|(target, binding)| match binding {
                TraceArgumentBinding::Origins(sources) => Ok((target, sources)),
                _ => Err(invalid(
                    "captured invocation contains an unbound expression",
                )),
            })
            .collect::<Result<BTreeMap<_, _>, _>>()?;
        Ok(CallableSummaryPlan::Captured(
            CallableSummaryInstantiation {
                template,
                bindings,
                own_parameters: symbolic_parameters,
                type_bindings: types,
            },
        ))
    }

    fn lexical_callable_parameters(
        &self,
        unit: EffectUnit,
    ) -> Result<BTreeSet<ParameterCallTarget>, EffectSpecializationError> {
        let EffectUnit::AnonymousFlow { value, .. } = unit else {
            return Err(invalid(
                "callable descriptor has no anonymous lexical scope",
            ));
        };
        let Some(HirExpr::Lambda { scope, .. }) = self.hir.exprs.get(value) else {
            return Err(invalid("callable descriptor expression is not a lambda"));
        };
        let mut ancestors = BTreeSet::new();
        let mut parent = Some(*scope);
        while let Some(scope) = parent {
            if !ancestors.insert(scope) {
                return Err(invalid("callable descriptor lexical scope graph is cyclic"));
            }
            parent = self
                .hir
                .scopes
                .get(scope)
                .ok_or_else(|| invalid("callable descriptor lexical scope is missing"))?
                .parent;
        }
        let mut parameters = BTreeSet::new();
        for symbol in self.lambda_referenced_symbols(value).map_err(invalid)? {
            if self.checked_callable_contract_parameter(symbol).is_none() {
                continue;
            }
            let scope = self
                .symbol_lexical_scopes
                .get(&symbol)
                .copied()
                .flatten()
                .ok_or_else(|| {
                    invalid("callable descriptor parameter has no unique lexical scope")
                })?;
            if ancestors.contains(&scope) {
                parameters.insert(ParameterCallTarget::Native(symbol));
            }
        }
        Ok(parameters)
    }

    pub(crate) fn native_environment_bindings(
        &self,
        id: CallableEnvironmentId,
    ) -> Result<TraceArgumentBindings, EffectSpecializationError> {
        Ok(self
            .callable_environment(id)?
            .parameters
            .into_iter()
            .map(|(parameter, sources)| (parameter, TraceArgumentBinding::Origins(sources)))
            .collect())
    }
}
