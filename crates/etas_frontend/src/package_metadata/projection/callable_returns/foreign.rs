use super::*;
use etas_effects::{ParameterCallTarget, facts::MetadataCallableAnalysis};

impl Builder<'_, '_> {
    pub(super) fn reserve_foreign(
        &mut self,
        instance: ForeignInstance,
    ) -> Result<u32, PackageMetadataError> {
        if let Some(index) = self.foreign.get(&instance) {
            return Ok(*index);
        }
        if self.values.len() >= etas_package_metadata::MAX_METADATA_GRAPH_NODES {
            return Err(invalid(
                "composed callable graph exceeds the metadata node budget",
            ));
        }
        let index = u32::try_from(self.values.len())
            .map_err(|_| invalid("composed callable graph exceeds u32"))?;
        self.values.push(None);
        self.origins
            .push(crate::package_metadata::CallableGraphOrigin::Metadata(
                instance.source,
            ));
        self.foreign.insert(instance, index);
        self.parents.insert(index, instance.root);
        self.pending.push(Pending::Metadata(index, instance));
        Ok(index)
    }

    pub(super) fn foreign_scope(
        &mut self,
        instance: ForeignInstance,
        scope: CallableValueScope,
    ) -> Result<CallableValueScope, PackageMetadataError> {
        Ok(match scope {
            CallableValueScope::Root => instance.root,
            CallableValueScope::Value(value) => {
                CallableValueScope::Value(self.reserve_foreign(ForeignInstance {
                    source: etas_effects::MetadataCallableSource {
                        value,
                        ..instance.source
                    },
                    ..instance
                })?)
            }
        })
    }

    pub(super) fn foreign_parameter(
        &self,
        instance: ForeignInstance,
        parameter: CallableValueParameter,
        scope: CallableValueScope,
    ) -> Result<CallableValueParameter, PackageMetadataError> {
        let source = self
            .projection
            .effects
            .metadata_callable_graphs
            .get(&instance.source.graph)
            .ok_or_else(|| invalid("foreign parameter projection has no checked graph"))?;
        let mut path = source.graph.projection_path(parameter)?.to_vec();
        etas_code::descriptor::ValueProjectionStep::map_call_inputs(&mut path, &mut |id| {
            self.reserve_inputs(InputInstance::Foreign { id, instance })
        })?;
        self.with_portable_projection(
            CallableValueParameter {
                scope,
                position: parameter.position,
                projection: None,
            },
            &path,
        )
    }

    pub(super) fn foreign_node(
        &mut self,
        index: u32,
        instance: ForeignInstance,
    ) -> Result<Option<CallableValueNode>, PackageMetadataError> {
        let checked = self.projection.checked;
        let graph = checked
            .compiler_effects()
            .map_err(invalid)?
            .metadata_callable_graphs
            .get(&instance.source.graph)
            .ok_or_else(|| invalid("exported metadata callable has no checked graph fact"))?;
        let node = graph
            .graph
            .values
            .get(instance.source.value as usize)
            .ok_or_else(|| invalid("exported metadata callable has no graph node"))?;
        let signature = graph
            .signatures
            .get(instance.source.value as usize)
            .ok_or_else(|| invalid("exported metadata callable has no checked signature"))?;
        let analysis = checked
            .compiler_callable_proofs()
            .map_err(invalid)?
            .metadata
            .get(&instance.source)
            .ok_or_else(|| invalid("exported metadata callable has no materialized analysis"))?;
        let MetadataCallableAnalysis::Solved {
            summary,
            type_bindings,
            effect_row_bindings,
        } = analysis
        else {
            return Ok(None);
        };
        let parent_scope = self.foreign_scope(instance, node.parent_scope)?;
        self.parents.insert(index, parent_scope);
        let environment = instance
            .source
            .environment
            .map(|id| {
                checked
                    .compiler_callable_proofs()
                    .map_err(invalid)?
                    .environments
                    .get(&id)
                    .ok_or_else(|| invalid("exported metadata callable has no capture environment"))
            })
            .transpose()?;
        let mut generics =
            self.generic_context(environment.map(|environment| environment.owner))?;
        for binding in &node.generic_bindings {
            if let Some((_, ty)) = type_bindings
                .iter()
                .find(|(label, _)| label == &binding.label)
            {
                generics.owner_type_names.insert(binding.label.clone());
                let mut ty = self.projection.metadata_type(*ty)?;
                normalize_generic_type(&mut ty, &generics.type_names);
                generics.types.insert(binding.label.clone(), ty);
            } else if let Some((_, row)) = effect_row_bindings
                .iter()
                .find(|(label, _)| label == &binding.label)
            {
                generics.rows.insert(
                    binding.label.clone(),
                    self.projection.effect_row_metadata(
                        row,
                        &generics.type_names,
                        &generics.effect_names,
                    )?,
                );
            } else {
                let CallableValueScope::Value(value) = binding.scope else {
                    return Err(invalid(
                        "exported metadata callable has an unbound root generic",
                    ));
                };
                let parameter = graph
                    .graph
                    .values
                    .get(value as usize)
                    .and_then(|node| node.generic_params.get(binding.position as usize))
                    .ok_or_else(|| invalid("exported metadata generic has no checked binder"))?;
                if generics
                    .bindings
                    .iter()
                    .any(|current| current.label == binding.label)
                {
                    return Err(invalid(
                        "unbound metadata generic label conflicts with the caller binder namespace",
                    ));
                }
                generics
                    .bindings
                    .push(etas_package_metadata::CallableValueGenericBinding {
                        label: binding.label.clone(),
                        scope: self.foreign_scope(instance, binding.scope)?,
                        position: binding.position,
                    });
                match parameter.kind {
                    etas_package_metadata::GenericParamKind::Type => {
                        generics.type_names.insert(binding.label.clone());
                        generics.owner_type_names.insert(binding.label.clone());
                    }
                    etas_package_metadata::GenericParamKind::Effect => {
                        generics.effect_names.insert(binding.label.clone());
                    }
                }
            }
        }
        let scope = CallableValueScope::Value(index);
        let requests = std::iter::once((None, node.returned_sources.as_ref())).chain(
            node.returned_projections
                .iter()
                .map(|projection| (Some(&projection.path), projection.sources.as_ref())),
        );
        let mut returned_sources = None;
        let mut returned_projections = Vec::new();
        for (path, requested_sources) in requests {
            let converted = if let Some(returned) = requested_sources {
                let mut output = BTreeSet::new();
                for source in returned {
                    match *source {
                        CallableValueSource::Existential(object) => {
                            output.insert(CallableValueSource::Existential(
                                self.reserve_foreign_object(ForeignObjectInstance {
                                    source: etas_effects::MetadataObjectSource {
                                        graph: instance.source.graph,
                                        object,
                                        environment: instance.source.environment,
                                    },
                                    root: instance.root,
                                })?,
                            ));
                        }
                        CallableValueSource::Value(value)
                        | CallableValueSource::FrozenContract(value) => {
                            let index = self.reserve_foreign(ForeignInstance {
                                source: etas_effects::MetadataCallableSource {
                                    value,
                                    analysis: if matches!(
                                        source,
                                        CallableValueSource::FrozenContract(_)
                                    ) {
                                        etas_effects::CallableAnalysisKind::FrozenContract
                                    } else {
                                        etas_effects::CallableAnalysisKind::CheckedRevision
                                    },
                                    ..instance.source
                                },
                                ..instance
                            })?;
                            output.insert(
                                if matches!(source, CallableValueSource::FrozenContract(_)) {
                                    CallableValueSource::FrozenContract(index)
                                } else {
                                    CallableValueSource::Value(index)
                                },
                            );
                        }
                        CallableValueSource::Parameter(parameter) => {
                            if parameter.scope == CallableValueScope::Value(instance.source.value) {
                                output.insert(CallableValueSource::Parameter(
                                    self.foreign_parameter(instance, parameter, scope)?,
                                ));
                                continue;
                            }
                            let target = ParameterCallTarget::Graph {
                                graph: instance.source.graph,
                                parameter,
                            };
                            if let Some(origins) = environment
                                .and_then(|environment| environment.parameters.get(&target))
                            {
                                if origins.is_empty() {
                                    return Ok(None);
                                }
                                for origin in origins {
                                    let Some((source, environment)) =
                                        self.checked_origin(*origin)?
                                    else {
                                        return Ok(None);
                                    };
                                    let Some(sources) =
                                        self.sources(&[source].into(), scope, environment)?
                                    else {
                                        return Ok(None);
                                    };
                                    output.extend(sources);
                                }
                            } else {
                                if parameter.scope == CallableValueScope::Root {
                                    return Err(invalid(
                                        "returned metadata parameter has no checked root argument",
                                    ));
                                }
                                let scope = self.foreign_scope(instance, parameter.scope)?;
                                output.insert(CallableValueSource::Parameter(
                                    self.foreign_parameter(instance, parameter, scope)?,
                                ));
                            }
                        }
                    }
                }
                Some(output.into_iter().collect())
            } else {
                None
            };
            if let Some(path) = path {
                returned_projections.push(etas_package_metadata::CallableReturnedProjection {
                    path: path.clone(),
                    sources: converted,
                });
            } else {
                returned_sources = converted;
            }
        }
        let mut labels = BTreeMap::new();
        let mut parameters = BTreeMap::new();
        for target in self.projection.callable_trace_parameters(summary)? {
            if matches!(
                target,
                ParameterCallTarget::SpecMethod { .. }
                    | ParameterCallTarget::MetadataSpecMethod { .. }
                    | ParameterCallTarget::AgentTools(_)
            ) {
                // The trace projection serializes the checked method descriptor,
                // not a positional callback label.
                continue;
            }
            let parameter = match target {
                target @ (ParameterCallTarget::Native(_)
                | ParameterCallTarget::Projection(_)
                | ParameterCallTarget::ExternalProjection(_)) => {
                    match self.target_parameter(target, scope)? {
                        Some(parameter) => parameter,
                        None => return Ok(None),
                    }
                }
                ParameterCallTarget::Graph { graph, parameter }
                    if graph == instance.source.graph
                        && parameter.scope != CallableValueScope::Root =>
                {
                    let scope = self.foreign_scope(instance, parameter.scope)?;
                    self.foreign_parameter(instance, parameter, scope)?
                }
                _ => return Ok(None),
            };
            if !self.scope_contains(scope, parameter.scope) {
                return Ok(None);
            }
            let label = self.parameter_label(parameter);
            labels.insert(target, label.clone());
            parameters.insert(parameter, label);
        }
        let mut parameter_bindings = parameters
            .into_iter()
            .map(
                |(parameter, label)| etas_package_metadata::CallableValueParameterBinding {
                    label,
                    parameter,
                },
            )
            .collect();
        let invocation_parameters = self.invocation_parameters(scope, &mut parameter_bindings);
        let invocation_projection = self
            .projection
            .with_invocation_parameters(invocation_parameters);
        let Some(mut projected) = summary::project(
            &invocation_projection,
            summary,
            &generics.type_names,
            &generics.effect_names,
            &labels,
        )?
        else {
            return Ok(None);
        };
        projected.behavior.suspension = (instance.source.analysis
            == etas_effects::CallableAnalysisKind::CheckedRevision
            && !checked
                .compiler_effects()
                .map_err(invalid)?
                .frozen_callable_graphs
                .contains_key(&instance.source.graph))
        .then_some(node.behavior.suspension)
        .flatten();
        Ok(Some(CallableValueNode {
            residual_checks: summary.residual_checks.iter().cloned().collect(),
            handler_requests: projected.handler_requests,
            behavior: projected.behavior,
            parent_scope,
            generic_params: node.generic_params.clone(),
            generic_bindings: generics.bindings.clone(),
            param_names: node.param_names.clone(),
            params: signature
                .params
                .iter()
                .map(|ty| generics.metadata_type(self.projection, *ty))
                .collect::<Result<_, _>>()?,
            output: generics.metadata_type(self.projection, signature.output)?,
            public_effects: projected.public_effects,
            requested_actions: projected.requested_actions,
            handled_requested_actions: projected.handled_requested_actions,
            default_handler_effects: projected.default_handler_effects,
            parameter_bindings,
            action_trace: projected.action_trace,
            returned_sources,
            returned_projections,
        }))
    }
}
