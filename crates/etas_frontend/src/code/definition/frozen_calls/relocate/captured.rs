use super::*;
use etas_effects::facts::{CallableEnvironment, CallableEnvironmentId, CallableValueOrigin};
use std::collections::BTreeSet;

impl Relocation<'_> {
    pub(super) fn value_origin(
        &self,
        origin: CallableValueOrigin,
        pending: &mut Vec<CallableEnvironmentId>,
        method_environments: &mut BTreeSet<CallableEnvironmentId>,
        metadata_environments: &mut HashMap<
            CallableEnvironmentId,
            (CodeFingerprint, CallableEnvironmentId),
        >,
    ) -> Result<CallableValueOrigin, ProjectionError> {
        Ok(match origin {
            CallableValueOrigin::Projection(id) => {
                CallableValueOrigin::Projection(self.parameter_projection(id)?)
            }
            CallableValueOrigin::MethodResultProjection(id) => {
                let target = ParameterCallTarget::ExternalProjection(id);
                let Some(projection) = self
                    .original
                    .compiler_effects()
                    .map_err(|error| invalid(&error.to_string()))?
                    .external_parameter_projections
                    .get(&id)
                else {
                    return Err(invalid("method result has no captured projection"));
                };
                if let ParameterCallTarget::SpecMethod { environment, .. } = projection.root {
                    method_environments.insert(environment);
                    pending.push(environment);
                }
                let ParameterCallTarget::ExternalProjection(id) =
                    self.parameter_target(target, None)?
                else {
                    return Err(invalid(
                        "relocated method result has no captured projection",
                    ));
                };
                CallableValueOrigin::MethodResultProjection(id)
            }
            CallableValueOrigin::Existential { pack, environment } => {
                pending.push(environment);
                CallableValueOrigin::Existential {
                    pack: self.captured_expr(pack)?,
                    environment,
                }
            }
            CallableValueOrigin::ExternalReference { .. } => {
                return Err(invalid(
                    "captured external callable reference lacks checked relocation facts",
                ));
            }
            CallableValueOrigin::ExternalFrozen { reflection } => {
                let target = self.captured_expr(reflection)?;
                let original = self
                    .original
                    .types
                    .reflections
                    .get(&reflection)
                    .ok_or_else(|| {
                        invalid("captured external reflection has no checked source target")
                    })?;
                let relocated =
                    self.target.types.reflections.get(&target).ok_or_else(|| {
                        invalid("captured external reflection has no checked target")
                    })?;
                if original.target != relocated.target {
                    return Err(invalid("captured external reflection target changed"));
                }
                CallableValueOrigin::ExternalFrozen { reflection: target }
            }
            CallableValueOrigin::FrozenContract {
                unit,
                reference,
                environment,
            } => {
                pending.extend(environment);
                CallableValueOrigin::FrozenContract {
                    unit: self.captured_unit(unit)?,
                    reference: reference
                        .map(|value| self.captured_expr(value))
                        .transpose()?,
                    environment,
                }
            }
            CallableValueOrigin::MetadataSpecMethod {
                invocation,
                environment,
            } => {
                let (invocation, target_environment) =
                    self.metadata_method_environment(invocation, environment)?;
                if metadata_environments
                    .insert(environment, (invocation, target_environment))
                    .is_some_and(|previous| previous != (invocation, target_environment))
                {
                    return Err(invalid(
                        "frozen method environment has conflicting target identities",
                    ));
                }
                method_environments.insert(environment);
                pending.push(environment);
                CallableValueOrigin::MetadataSpecMethod {
                    invocation,
                    environment: target_environment,
                }
            }
            CallableValueOrigin::Unit(unit) => CallableValueOrigin::Unit(self.captured_unit(unit)?),
            CallableValueOrigin::Captured { unit, environment } => {
                pending.push(environment);
                CallableValueOrigin::Captured {
                    unit: self.captured_unit(unit)?,
                    environment,
                }
            }
            CallableValueOrigin::SpecMethod { call, environment } => {
                method_environments.insert(environment);
                pending.push(environment);
                CallableValueOrigin::SpecMethod {
                    call: self.captured_expr(call)?,
                    environment,
                }
            }
            CallableValueOrigin::Metadata(source) => {
                pending.extend(source.environment);
                CallableValueOrigin::Metadata(source)
            }
            CallableValueOrigin::MetadataObject(source) => {
                pending.extend(source.environment);
                CallableValueOrigin::MetadataObject(source)
            }
            CallableValueOrigin::Parameter { owner, symbol } => CallableValueOrigin::Parameter {
                owner: *self
                    .returned_items
                    .get(&owner)
                    .ok_or_else(|| invalid("captured parameter has no target owner"))?,
                symbol: *self
                    .parameters
                    .get(&symbol)
                    .ok_or_else(|| invalid("captured parameter has no target symbol"))?,
            },
            CallableValueOrigin::EnumConstructor(symbol) => {
                CallableValueOrigin::EnumConstructor(self.variant(symbol)?)
            }
            CallableValueOrigin::DerivedResponseDecoder(_) => {
                return Err(invalid(
                    "captured response decoder requires its checked inference handler",
                ));
            }
            CallableValueOrigin::StdReference { value, environment } => {
                pending.extend(environment);
                CallableValueOrigin::StdReference {
                    value: self.captured_expr(value)?,
                    environment,
                }
            }
            CallableValueOrigin::Reference {
                unit,
                value,
                environment,
            } => {
                pending.extend(environment);
                CallableValueOrigin::Reference {
                    unit: self.captured_unit(unit)?,
                    value: self.captured_expr(value)?,
                    environment,
                }
            }
            CallableValueOrigin::Unavailable { expr } => CallableValueOrigin::Unavailable {
                expr: self.captured_expr(expr)?,
            },
        })
    }

    pub fn captured_environments(
        &self,
        summary: &EffectSummary,
    ) -> Result<BTreeMap<CallableEnvironmentId, CallableEnvironment>, ProjectionError> {
        let mut pending = self.input_environments.borrow().clone();
        let mut method_environments = self.input_method_environments.borrow().clone();
        let mut metadata_environments = self.input_metadata_environments.borrow().clone();
        let mut traces = vec![&summary.action_trace];
        traces.extend(
            summary
                .exits
                .iter()
                .flat_map(|exits| exits.exits.iter().map(|exit| &exit.trace)),
        );
        for trace in traces {
            for reference in trace.parameter_calls() {
                if let ParameterCallTarget::SpecMethod { environment, .. } = reference.target {
                    method_environments.insert(environment);
                    pending.push(environment);
                }
            }
        }
        if let etas_effects::RequestInstantiationSummary::Available { parameters, .. } =
            &summary.handler_requests
        {
            for request in parameters {
                if let ParameterCallTarget::SpecMethod { environment, .. } = request.target {
                    method_environments.insert(environment);
                    pending.push(environment);
                }
            }
        }
        for exit in summary.exits.iter().flat_map(|exits| &exits.exits) {
            if let CallableOutcome::Returned {
                observation: ReturnObservation::CallableSources(sources),
                ..
            } = &exit.outcome
            {
                for source in sources {
                    match source {
                        CallableReturnSource::Existential { environment, .. } => {
                            pending.push(*environment);
                        }
                        CallableReturnSource::FrozenContract { environment, .. } => {
                            pending.extend(environment)
                        }
                        CallableReturnSource::Captured { environment, .. } => {
                            pending.push(*environment)
                        }
                        CallableReturnSource::Metadata(source) => {
                            pending.extend(source.environment)
                        }
                        CallableReturnSource::Reference(reference) => {
                            pending.extend(reference.environment)
                        }
                        _ => {}
                    }
                }
            }
        }
        let mut environments = BTreeMap::new();
        let mut visited = BTreeSet::new();
        loop {
            pending.extend(std::mem::take(&mut *self.input_environments.borrow_mut()));
            method_environments.extend(self.input_method_environments.borrow().iter().copied());
            metadata_environments.extend(
                self.input_metadata_environments
                    .borrow()
                    .iter()
                    .map(|(id, value)| (*id, *value)),
            );
            let Some(id) = pending.pop() else { break };
            if !visited.insert(id) {
                continue;
            }
            if environments.len() >= etas_package_metadata::MAX_METADATA_GRAPH_NODES {
                return Err(invalid("frozen captured environment exceeds graph budget"));
            }
            let source = self
                .original
                .compiler_callable_proofs()
                .map_err(invalid)?
                .environments
                .get(&id)
                .ok_or_else(|| invalid("frozen callable's capture environment is missing"))?;
            let owner = *self
                .returned_items
                .get(&source.owner)
                .ok_or_else(|| invalid("captured environment has no canonical target owner"))?;
            let generic_scope = self
                .from
                .callables
                .iter()
                .find(|(_, item)| **item == source.owner)
                .map(|(id, _)| super::projection::owner(id))
                .transpose()?;
            let mut parameters = etas_effects::facts::OriginBindings::default();
            for (parameter, origins) in &source.parameters {
                let parameter = match parameter {
                    ParameterCallTarget::Interface(_) if method_environments.contains(&id) => {
                        *parameter
                    }
                    _ => self.parameter_target(*parameter, generic_scope.as_ref())?,
                };
                let mut relocated = etas_effects::facts::Origins::default();
                for origin in origins {
                    let origin = self.value_origin(
                        *origin,
                        &mut pending,
                        &mut method_environments,
                        &mut metadata_environments,
                    )?;
                    relocated.insert(origin);
                }
                parameters.insert(parameter, relocated);
            }
            let mut generics = BTreeMap::new();
            for (parameter, value) in source
                .generics
                .iter()
                .filter(|_| !metadata_environments.contains_key(&id))
            {
                use etas_effects::facts::{
                    CallableGenericParameter as P, CallableGenericValue as V,
                };
                let parameter = match parameter {
                    P::Native { owner, position } => P::Native {
                        owner: *self.returned_items.get(owner).ok_or_else(|| {
                            invalid("captured generic has no canonical target owner")
                        })?,
                        position: *position,
                    },
                    P::Graph { .. } => *parameter,
                    P::TypeParameter { subject } => P::TypeParameter {
                        subject: self.ty(
                            generic_scope.as_ref().ok_or_else(|| {
                                invalid("captured type parameter has no checked relocation scope")
                            })?,
                            *subject,
                        )?,
                    },
                };
                let scope = generic_scope.as_ref().ok_or_else(|| {
                    invalid("captured generic value has no checked relocation scope")
                })?;
                let value = match value {
                    V::Type(ty) => V::Type(self.ty(scope, *ty)?),
                    V::EffectRow(row) => V::EffectRow(self.row(row, scope)?),
                    V::EffectRowFromCall { row, source } => V::EffectRowFromCall {
                        row: self.row(row, scope)?,
                        source: self.captured_expr(*source)?,
                    },
                };
                generics.insert(parameter, value);
            }
            let target_id = if let Some((invocation, target_id)) = metadata_environments.get(&id) {
                generics = self.metadata_method_formals(*invocation, owner)?;
                *target_id
            } else {
                id
            };
            environments.insert(
                target_id,
                CallableEnvironment {
                    invocation_origin: source.invocation_origin,
                    invocation_inputs: Default::default(),
                    owner,
                    parameters,
                    generics,
                },
            );
        }
        Ok(environments)
    }

    pub(super) fn captured_unit(&self, unit: EffectUnit) -> Result<EffectUnit, ProjectionError> {
        match unit {
            EffectUnit::Item(item) => self
                .returned_items
                .get(&item)
                .copied()
                .map(EffectUnit::Item),
            EffectUnit::AnonymousFlow { .. } => self.returned_anonymous.get(&unit).copied(),
            EffectUnit::HandlerArm { .. } | EffectUnit::ParameterDefault { .. } => None,
        }
        .ok_or_else(|| invalid("captured callable has no unchanged canonical target unit"))
    }

    pub(super) fn captured_expr(
        &self,
        expr: etas_hir::HirExprId,
    ) -> Result<etas_hir::HirExprId, ProjectionError> {
        self.native_exprs.get(&expr).copied().ok_or_else(|| {
            invalid("captured callable reference has no unchanged source expression")
        })
    }
}

pub(super) fn expression_bindings(
    original: &crate::CheckedProgram,
    target: DescriptorInput<'_>,
    items: &HashMap<HirItemId, HirItemId>,
    overlay: &crate::code::draft::DefaultBodyOverlay,
) -> HashMap<etas_hir::HirExprId, etas_hir::HirExprId> {
    let old_default = overlay.frozen().default_body();
    let target_default = old_default.and_then(|owner| items.get(&owner).copied());
    let mut targets = HashMap::new();
    for (expr, data) in target.hir.exprs.iter() {
        let Some(owner) = target.hir.index().expr_item.get(&expr).copied() else {
            continue;
        };
        if Some(owner) == target_default && !overlay.native_revision().unchanged {
            continue;
        }
        let mut span = data.span(&target.hir.blocks);
        if Some(owner) == target_default && span.source == overlay.relocated().source().id {
            span.source = overlay.slot().source;
        }
        targets
            .entry((owner, span, std::mem::discriminant(data)))
            .and_modify(|entry| *entry = None)
            .or_insert(Some(expr));
    }
    original
        .hir
        .exprs
        .iter()
        .filter_map(|(expr, data)| {
            let owner = items.get(original.hir.index().expr_item.get(&expr)?)?;
            targets
                .get(&(
                    *owner,
                    data.span(&original.hir.blocks),
                    std::mem::discriminant(data),
                ))
                .copied()
                .flatten()
                .map(|target| (expr, target))
        })
        .collect()
}
