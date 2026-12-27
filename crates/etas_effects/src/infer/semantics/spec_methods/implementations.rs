use super::super::{
    engine::EffectSemantics, specialize::EffectSpecializationError, state::LatentSource,
};
use crate::facts::{
    CallableEnvironment, CallableEnvironmentId, CallableGenericParameter, CallableGenericValue,
};
use etas_package_metadata::{CallableValueScope, CallableValueSource};
use etas_types::SpecMethodFact;

fn invalid(reason: &str) -> EffectSpecializationError {
    EffectSpecializationError::InvalidCallableEnvironment {
        reason: reason.into(),
    }
}

impl EffectSemantics<'_> {
    pub(super) fn external_method_graph(
        &self,
        identity: &etas_code::MethodId,
    ) -> Result<(&crate::ExternalSpecImplementationMetadata, u32), EffectSpecializationError> {
        let implementation = self
            .external
            .implementation_identities
            .get(identity)
            .and_then(|index| *index)
            .and_then(|index| self.external_implementations.get(index))
            .ok_or_else(|| {
                invalid(&format!(
                    "external method {identity:?} has no unique checked behavior graph"
                ))
            })?;
        let [CallableValueSource::Value(root)] = implementation.graph.sources.as_slice() else {
            return Err(invalid(
                "external implementation does not own its callable root",
            ));
        };
        Ok((implementation, *root))
    }

    pub(super) fn capture_external_spec_implementation(
        &self,
        implementation: &etas_types::method::MethodSignatureFact,
        invocation: CallableEnvironmentId,
        snapshot: CallableEnvironment,
        declaration: &etas_types::CallableSignature,
        method: &SpecMethodFact,
        arguments: super::MethodInstantiation,
    ) -> Result<LatentSource, EffectSpecializationError> {
        let etas_types::method::MethodTarget::External { identity } = &implementation.target else {
            return Err(invalid("external method witness does not target metadata"));
        };
        let owner_bindings = arguments.owner_bindings;
        let arguments = method
            .implementation_instantiation(
                declaration,
                &implementation.signature,
                &arguments.generics,
            )
            .map_err(|reason| invalid(&reason))?;
        self.capture_external_method(
            identity,
            &implementation.signature,
            invocation,
            snapshot,
            &owner_bindings,
            (
                arguments.type_bindings,
                arguments
                    .effect_row_bindings
                    .iter()
                    .map(|(name, row)| (name.clone(), self.row_from_type_ref(row)))
                    .collect(),
            ),
        )
    }

    pub(in crate::infer::semantics) fn capture_external_method(
        &self,
        identity: &etas_code::MethodId,
        signature: &etas_types::CallableSignature,
        invocation: CallableEnvironmentId,
        snapshot: CallableEnvironment,
        owner_bindings: &std::collections::HashMap<etas_types::TypeId, etas_types::TypeId>,
        arguments: super::super::callable_generics::GenericSubstitutions,
    ) -> Result<LatentSource, EffectSpecializationError> {
        let (graph, value) = self.external_method_graph(identity)?;
        let scope = CallableValueScope::Value(value);
        let mut generics = std::collections::BTreeMap::new();
        for (position, parameter) in graph.owner_params.iter().enumerate() {
            let argument = match parameter.kind {
                etas_types::CallableGenericParamKind::Type => CallableGenericValue::Type(
                    *owner_bindings
                        .get(&parameter.subject)
                        .ok_or_else(|| invalid("external method owner argument is missing"))?,
                ),
                etas_types::CallableGenericParamKind::Effect => CallableGenericValue::EffectRow(
                    arguments
                        .1
                        .iter()
                        .find(|(name, _)| name == &parameter.name)
                        .map(|(_, row)| row.clone())
                        .ok_or_else(|| {
                            invalid("external method owner effect argument is missing")
                        })?,
                ),
            };
            generics.insert(
                CallableGenericParameter::Graph {
                    graph: graph.graph_key,
                    scope: CallableValueScope::Root,
                    position: position as u32,
                },
                argument,
            );
        }
        for (position, parameter) in signature.generic_params.iter().enumerate() {
            let value = match parameter.kind {
                etas_types::CallableGenericParamKind::Type => CallableGenericValue::Type(
                    arguments
                        .0
                        .iter()
                        .find(|(name, _)| name == &parameter.name)
                        .map(|(_, ty)| *ty)
                        .ok_or_else(|| invalid("external method type argument is missing"))?,
                ),
                etas_types::CallableGenericParamKind::Effect => CallableGenericValue::EffectRow(
                    arguments
                        .1
                        .iter()
                        .find(|(name, _)| name == &parameter.name)
                        .map(|(_, row)| row.clone())
                        .ok_or_else(|| invalid("external method effect argument is missing"))?,
                ),
            };
            generics.insert(
                CallableGenericParameter::Graph {
                    graph: graph.graph_key,
                    scope,
                    position: position as u32,
                },
                value,
            );
        }
        let mut parameters = std::collections::BTreeMap::new();
        let names = arguments.0.iter().cloned().collect();
        let mut substitution = self
            .type_substitution(&names)
            .with_type_parameters(owner_bindings);
        for (position, ty) in signature.params.iter().enumerate() {
            let origins = snapshot
                .parameters
                .get(&crate::ParameterCallTarget::Interface(position as u32))
                .cloned()
                .or_else(|| {
                    // The wire representation omits empty callback graphs. Restore
                    // a known empty payload only for a checked data-only argument.
                    let concrete = substitution.substitute(*ty).ok()?;
                    self.known_data_payload(concrete).then(Default::default)
                });
            if let Some(origins) = origins {
                parameters.insert(
                    crate::ParameterCallTarget::Graph {
                        graph: graph.graph_key,
                        parameter: etas_package_metadata::CallableValueParameter {
                            projection: None,
                            scope,
                            position: position as u32,
                        },
                    },
                    origins,
                );
            }
        }
        for &parameter in self
            .external
            .projected_parameters(graph.graph_key, &graph.graph)
            .iter()
        {
            if parameter.scope != scope {
                continue;
            }
            let path = graph
                .graph
                .projection_path(parameter)
                .map_err(|error| invalid(&error.to_string()))?;
            let target = self
                .intern_external_parameter_projection(
                    crate::ParameterCallTarget::Interface(parameter.position),
                    path.to_vec(),
                )
                .ok_or_else(|| {
                    invalid("external method argument projection exceeds its checked graph budget")
                })?;
            if let Some(origins) = snapshot.parameters.get(&target) {
                parameters.insert(
                    crate::ParameterCallTarget::Graph {
                        graph: graph.graph_key,
                        parameter,
                    },
                    origins.clone(),
                );
            }
        }
        for (target, origins) in &snapshot.parameters {
            let Some((crate::ParameterCallTarget::Interface(position), path)) =
                self.parameter_projection_target(*target)
            else {
                continue;
            };
            let target = self
                .intern_external_parameter_projection(
                    crate::ParameterCallTarget::Graph {
                        graph: graph.graph_key,
                        parameter: etas_package_metadata::CallableValueParameter {
                            scope,
                            position,
                            projection: None,
                        },
                    },
                    path,
                )
                .ok_or_else(|| invalid("external method capture has no checked projection"))?;
            parameters.insert(target, origins.clone());
        }
        let environment = CallableEnvironmentId {
            generic_context: CallableEnvironment::generic_identity(&generics),
            instance: None,
            scope: None,
            origin: etas_code::CodeFingerprint::of_parts(
                "etas.effects.external-method-application.v1",
                [
                    graph.graph_key.as_bytes().as_slice(),
                    invocation.origin.as_bytes().as_slice(),
                ],
            ),
            application: invocation.application,
        };
        let generic_count = generics.len();
        self.record_callable_environment(
            environment,
            CallableEnvironment {
                invocation_origin: None,
                invocation_inputs: Default::default(),
                owner: snapshot.owner,
                parameters,
                generics,
            },
        )?;
        self.capture_site_expression(invocation.application)
            .ok_or_else(|| {
                invalid("external method application has no checked expression identity")
            })?;
        // All method arguments and projections have already been bound above.
        // Scope the joined frame directly. A join can add generic bindings but
        // cannot replace one, so only an enlarged frame needs a new fingerprint.
        let frame = self.shared_callable_environment(environment)?;
        self.callable_graph(graph.graph_key)
            .ok_or(EffectSpecializationError::InvalidCallableReturnSources)?;
        let environment = if frame.parameters.is_empty() && frame.generics.is_empty() {
            None
        } else {
            let scoped = CallableEnvironmentId {
                scope: Some(self.callable_environment_scope(frame.owner)?),
                generic_context: if frame.generics.len() == generic_count {
                    environment.generic_context
                } else {
                    CallableEnvironment::generic_identity(&frame.generics)
                },
                ..environment
            };
            self.record_callable_environment(scoped, std::sync::Arc::unwrap_or_clone(frame))?;
            Some(scoped)
        };
        let source = crate::MetadataCallableSource {
            analysis: crate::CallableAnalysisKind::CheckedRevision,
            graph: graph.graph_key,
            value,
            environment,
        };
        // A static method's materialization root travels with the reader.
        // Keep dynamic captures on the ordinary refinement path.
        let stable = graph
            .checked_body()
            .is_some_and(|node| node.parameter_bindings.is_empty())
            && environment.is_none_or(|id| {
                self.callable_environments
                    .borrow()
                    .get(&id)
                    .is_some_and(|frame| {
                        frame.parameters.values().all(|origins| origins.is_empty())
                    })
            });
        if !stable {
            self.dependencies.revisit_current("dynamic_method");
        }
        self.discovered_external_method_sources
            .borrow_mut()
            .insert((self.dependencies.reader(), source));
        Ok(LatentSource::Metadata(source))
    }
}
