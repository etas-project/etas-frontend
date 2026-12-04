use super::*;
use etas_effects::{ParameterCallTarget, facts::CallableEnvironmentId};
use etas_package_metadata::{
    CallableRequestTarget, SpecMethodGenericArgument, SpecMethodInvocation,
};

impl ProjectMetadataProjection<'_> {
    pub(in crate::package_metadata) fn callable_request_target(
        &self,
        target: ParameterCallTarget,
        labels: &BTreeMap<ParameterCallTarget, String>,
        type_names: &BTreeSet<String>,
    ) -> Result<CallableRequestTarget, PackageMetadataError> {
        match target {
            ParameterCallTarget::Projection(id) if !labels.contains_key(&target) => {
                let projection = self
                    .checked
                    .effects
                    .parameter_projections
                    .get(&id)
                    .ok_or_else(|| invalid("call projection has no checked source path"))?;
                let parameter = labels
                    .get(&ParameterCallTarget::Native(projection.parameter))
                    .ok_or_else(|| invalid("call projection has no exported root parameter"))?
                    .clone();
                Ok(CallableRequestTarget::ParameterProjection {
                    parameter,
                    path: projection.path.clone(),
                })
            }
            ParameterCallTarget::ExternalProjection(id) if !labels.contains_key(&target) => {
                let projection = self
                    .checked
                    .effects
                    .external_parameter_projections
                    .get(&id)
                    .ok_or_else(|| invalid("external call projection has no checked path"))?;
                match self.callable_request_target(projection.root, labels, type_names)? {
                    CallableRequestTarget::Parameter(parameter) => {
                        Ok(CallableRequestTarget::ParameterProjection {
                            parameter,
                            path: projection.path.clone(),
                        })
                    }
                    _ => Err(invalid(
                        "external call projection has no exported root parameter",
                    )),
                }
            }
            ParameterCallTarget::AgentTools(context) => {
                let mut context = self.metadata_type(context)?;
                normalize_generic_type(&mut context, type_names);
                Ok(CallableRequestTarget::AgentTools(Box::new(context)))
            }
            ParameterCallTarget::SpecMethod { call, environment } => self
                .spec_method_invocation(call, environment)
                .map(|method| CallableRequestTarget::SpecMethod(Box::new(method))),
            ParameterCallTarget::MetadataSpecMethod {
                invocation,
                environment,
            } => {
                let environment = environment.ok_or_else(|| {
                    invalid("exported method evidence has no checked invocation bindings")
                })?;
                self.external_method_invocation(invocation, environment)
                    .map(|method| CallableRequestTarget::SpecMethod(Box::new(method)))
            }
            _ => labels
                .get(&target)
                .cloned()
                .map(CallableRequestTarget::Parameter)
                .ok_or_else(|| invalid("call evidence has no checked exported parameter binding")),
        }
    }

    pub(crate) fn external_method_invocation(
        &self,
        invocation: etas_code::CodeFingerprint,
        environment: CallableEnvironmentId,
    ) -> Result<SpecMethodInvocation, PackageMetadataError> {
        use etas_effects::facts::{CallableGenericParameter, CallableGenericValue};
        let definition = self
            .checked
            .effects
            .method_evidence
            .get(&invocation)
            .ok_or_else(|| invalid("exported method evidence has no checked descriptor"))?;
        let snapshot = self
            .checked
            .compiler_callable_proofs()
            .map_err(invalid)?
            .environments
            .get(&environment)
            .ok_or_else(|| invalid("exported method evidence binding environment is missing"))?;
        let builder = Builder::new(self, snapshot.owner);
        let mut captured = builder.generic_context(Some(snapshot.owner))?;
        captured.owner_type_names.clear();
        for (parameter, value) in &snapshot.generics {
            if let (
                CallableGenericParameter::TypeParameter { subject },
                CallableGenericValue::Type(argument),
            ) = (parameter, value)
            {
                let identity = self
                    .checked
                    .type_store
                    .parameter_identity(*subject)
                    .ok_or_else(|| {
                        invalid("exported method type parameter has no canonical identity")
                    })?;
                let mut argument = self.metadata_type(*argument)?;
                normalize_generic_type(&mut argument, &captured.type_names);
                captured
                    .parameters
                    .insert((identity.owner().clone(), identity.index()), argument);
            }
        }
        for (position, (name, kind)) in definition.generics.iter().enumerate() {
            let value = snapshot
                .generics
                .get(&CallableGenericParameter::Graph {
                    graph: invocation,
                    scope: CallableValueScope::Root,
                    position: position as u32,
                })
                .ok_or_else(|| {
                    invalid("exported metadata method has an incomplete generic environment")
                })?;
            match (kind, value) {
                (etas_types::CallableGenericParamKind::Type, CallableGenericValue::Type(ty)) => {
                    captured.owner_type_names.insert(name.clone());
                    let mut ty = self.metadata_type(*ty)?;
                    normalize_generic_type(&mut ty, &captured.type_names);
                    captured.types.insert(name.clone(), ty);
                }
                (
                    etas_types::CallableGenericParamKind::Effect,
                    CallableGenericValue::EffectRow(row),
                ) => {
                    let row = self.effect_row_metadata(
                        row,
                        &captured.type_names,
                        &captured.effect_names,
                    )?;
                    captured.rows.insert(name.clone(), row);
                }
                _ => {
                    return Err(invalid(
                        "exported metadata method generic kind is inconsistent",
                    ));
                }
            }
        }
        let method = &definition.invocation;
        Ok(SpecMethodInvocation {
            receiver: captured.metadata_type(self, method.receiver)?,
            spec: method.spec.path.clone(),
            spec_args: method
                .spec_args
                .iter()
                .map(|ty| captured.metadata_type(self, *ty))
                .collect::<Result<_, _>>()?,
            method: method.method.clone(),
            arity: method.arity,
            generic_arguments: method
                .generic_arguments
                .iter()
                .map(|argument| {
                    Ok(match argument {
                        etas_effects::ExternalSpecMethodGenericArgument::Type(ty) => {
                            SpecMethodGenericArgument::Type(Box::new(
                                captured.metadata_type(self, *ty)?,
                            ))
                        }
                        etas_effects::ExternalSpecMethodGenericArgument::EffectRow(row) => {
                            SpecMethodGenericArgument::EffectRow(captured.effect_row(
                                metadata_effect_row_ref(
                                    row,
                                    &self.checked.type_store,
                                    &|spec| self.checked_spec_path(spec),
                                    self.identities,
                                )?,
                            )?)
                        }
                    })
                })
                .collect::<Result<_, PackageMetadataError>>()?,
            callable_arguments: self.method_callable_arguments(snapshot, None)?,
        })
    }

    fn spec_method_invocation(
        &self,
        call: etas_hir::HirExprId,
        environment: CallableEnvironmentId,
    ) -> Result<SpecMethodInvocation, PackageMetadataError> {
        let fact = self
            .checked
            .types
            .checked_method_calls
            .get(&call)
            .ok_or_else(|| invalid("method evidence has no checked call fact"))?;
        let etas_types::method::MethodTarget::BoundSpec { spec, member, .. } = &fact.target else {
            return Err(invalid(
                "method evidence has no checked bound witness recipe",
            ));
        };
        let etas_types::method::MethodEvidence::Bound {
            args: spec_args, ..
        } = &fact.evidence
        else {
            return Err(invalid("method evidence has no checked spec arguments"));
        };
        let (spec, methods) = match spec {
            etas_types::CheckedSpecRef::Source(symbol) => {
                let symbol = self
                    .checked
                    .hir
                    .canonical_source_symbol(*symbol)
                    .ok_or_else(|| invalid("method evidence has no canonical spec symbol"))?;
                let path = self
                    .symbol_canonical_path(symbol)
                    .ok_or_else(|| invalid("method evidence spec has no exportable identity"))?;
                let declaration = self
                    .checked
                    .types
                    .spec_signatures
                    .get(&symbol)
                    .ok_or_else(|| invalid("method evidence spec declaration is missing"))?;
                (path, &declaration.methods)
            }
            etas_types::CheckedSpecRef::External(identity) => {
                let declaration = self
                    .checked
                    .types
                    .external_specs
                    .signatures
                    .get(identity)
                    .ok_or_else(|| {
                        invalid("method evidence external spec declaration is missing")
                    })?;
                (identity.path.clone(), &declaration.methods)
            }
            _ => return Err(invalid("method evidence has no portable spec identity")),
        };
        let declaration = methods
            .iter()
            .find(|candidate| candidate.identity == *member)
            .ok_or_else(|| invalid("method evidence has no checked method declaration"))?;
        let signature = declaration
            .signature_in(&self.checked.types)
            .ok_or_else(|| invalid("method evidence has no checked callable signature"))?;
        let lexical_owner = *self
            .checked
            .hir
            .view()
            .index()
            .expr_item
            .get(&call)
            .ok_or_else(|| invalid("method evidence has no lexical owner"))?;
        let parameters = self
            .checked
            .types
            .item_signatures
            .get(&lexical_owner)
            .and_then(|signature| match signature {
                ItemSignature::Flow(signature) | ItemSignature::Tool(signature) => {
                    Some(signature.generic_params.as_slice())
                }
                ItemSignature::Agent(signature) => signature
                    .callable()
                    .map(|signature| signature.generic_params.as_slice()),
                _ => None,
            })
            .ok_or_else(|| invalid("method evidence has no lexical generic signature"))?;
        let snapshot = self
            .checked
            .compiler_callable_proofs()
            .map_err(invalid)?
            .environments
            .get(&environment)
            .ok_or_else(|| invalid("method evidence has no checked binding environment"))?;
        let builder = Builder::new(self, snapshot.owner);
        let captured = builder.captured_projection(lexical_owner, parameters, environment)?;
        let receiver = fact.receiver_type;
        let spec_args = spec_args
            .iter()
            .map(|ty| captured.metadata_type(self, *ty))
            .collect::<Result<_, _>>()?;
        let arguments = &fact.instantiation;
        let mut generic_arguments = Vec::new();
        for (position, parameter) in signature.generic_params.iter().enumerate() {
            if Some(position as u32) == declaration.receiver_param {
                continue;
            }
            generic_arguments.push(match parameter.kind {
                etas_types::CallableGenericParamKind::Type => {
                    let ty = *arguments
                        .type_bindings
                        .iter()
                        .find(|(name, _)| name == &parameter.name)
                        .map(|(_, ty)| ty)
                        .ok_or_else(|| invalid("method evidence type argument is missing"))?;
                    SpecMethodGenericArgument::Type(Box::new(captured.metadata_type(self, ty)?))
                }
                etas_types::CallableGenericParamKind::Effect => {
                    let row = arguments
                        .effect_row_bindings
                        .iter()
                        .find(|(name, _)| name == &parameter.name)
                        .map(|(_, row)| row)
                        .ok_or_else(|| invalid("method evidence effect argument is not solved"))?;
                    let row = metadata_effect_row_ref(
                        row,
                        &self.checked.type_store,
                        &|spec| self.checked_spec_path(spec),
                        self.identities,
                    )?;
                    SpecMethodGenericArgument::EffectRow(captured.effect_row(row)?)
                }
            });
        }
        let callable_arguments = self.method_callable_arguments(snapshot, Some(call))?;
        Ok(SpecMethodInvocation {
            receiver: captured.metadata_type(self, receiver)?,
            spec,
            spec_args,
            method: declaration.name.clone(),
            arity: u32::try_from(fact.signature.params.len())
                .map_err(|_| invalid("method arity exceeds u32"))?,
            generic_arguments,
            callable_arguments,
        })
    }

    fn method_callable_arguments(
        &self,
        snapshot: &etas_effects::facts::CallableEnvironment,
        call: Option<etas_hir::HirExprId>,
    ) -> Result<Vec<etas_package_metadata::SpecMethodCallableArgument>, PackageMetadataError> {
        let mut callable_arguments = Vec::new();
        for (target, origins) in &snapshot.parameters {
            // Instantiating generic data with a scalar leaves no callable
            // payload to publish as a method callback argument.
            if origins.is_empty() {
                continue;
            }
            let ParameterCallTarget::Interface(position) = target else {
                return Err(invalid(
                    "method evidence callback has no checked input position",
                ));
            };
            let mut builder = Builder::new(self, snapshot.owner);
            if let Some(parameters) = &self.invocation_parameters {
                builder
                    .parameters
                    .insert(CallableValueScope::Root, parameters.as_ref().clone());
            } else if let Some(call) = call
                && self.checked.hir.index().expr_item.get(&call) == Some(&snapshot.owner)
                && let Some(parameters) = self.method_invocation_lambda_parameters(call)
                && origins.iter().any(|origin| {
                    matches!(origin,
                    etas_effects::facts::CallableValueOrigin::Parameter { symbol, .. }
                        if parameters.contains(symbol))
                })
            {
                builder.parameters.insert(
                    CallableValueScope::Root,
                    parameters
                        .iter()
                        .enumerate()
                        .map(|(position, symbol)| (*symbol, position as u32))
                        .collect(),
                );
            }
            let mut sources = Vec::new();
            for origin in origins {
                let (source, environment) = builder
                    .checked_origin(*origin)?
                    .ok_or_else(|| {
                        invalid(&format!(
                            "method evidence callback has no exportable origin: {origin:?}, owner {:?}, call {call:?}, input {position}",
                            snapshot.owner,
                        ))
                    })?;
                sources.extend(
                    builder
                        .sources(&[source].into(), CallableValueScope::Root, environment)?
                        .ok_or_else(|| {
                            invalid(&format!(
                                "method evidence callback sources are incomplete: {origin:?}, owner {:?}, call {call:?}, input {position}, parameters {:?}",
                                snapshot.owner, builder.parameters,
                            ))
                        })?,
                );
            }
            sources.sort();
            sources.dedup();
            // Binding a checked projection can establish an empty callable
            // payload even when its symbolic origin set was nonempty.
            if sources.is_empty() {
                continue;
            }
            let graph = builder
                .finish(sources)?
                .ok_or_else(|| invalid("method evidence callback graph is incomplete"))?;
            callable_arguments.push(etas_package_metadata::SpecMethodCallableArgument {
                position: *position,
                sources: std::sync::Arc::unwrap_or_clone(graph.graph),
            });
        }
        Ok(callable_arguments)
    }

    fn method_invocation_lambda_parameters(
        &self,
        call: etas_hir::HirExprId,
    ) -> Option<&[etas_hir::SymbolId]> {
        use etas_hir::{HirBodyKind, HirOwner};
        let index = self.checked.hir.index();
        let mut owner = *index.expr_owner.get(&call)?;
        loop {
            owner = match owner {
                HirOwner::Body(body) => match body.kind {
                    HirBodyKind::Lambda(value) => match self.checked.hir.exprs.get(value)? {
                        etas_hir::HirExpr::Lambda { params, .. } => return Some(params),
                        _ => return None,
                    },
                    HirBodyKind::MatchArm { .. } => *index.body_owner.get(&body)?,
                    _ => return None,
                },
                HirOwner::Expr(expr) => *index.expr_owner.get(&expr)?,
                HirOwner::Block(block) => *index.block_owner.get(&block)?,
                HirOwner::Stmt(stmt) => *index.block_owner.get(index.stmt_block.get(&stmt)?)?,
                _ => return None,
            };
        }
    }
}
