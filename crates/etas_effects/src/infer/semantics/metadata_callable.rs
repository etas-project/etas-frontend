use super::{
    callable_summary::{CallableSummaryInstantiation, CallableSummaryMode, CallableSummaryPlan},
    engine::EffectSemantics,
    shared::*,
    specialize::EffectSpecializationError,
};
use etas_package_metadata::{CallableValueScope, CallableValueSource};
use etas_types::{Assignable, TypeRelation};
use std::collections::BTreeMap;

#[derive(Clone, Copy)]
pub(super) struct MetadataCallBindings<'a> {
    pub key: Option<etas_code::CodeFingerprint>,
    pub scope: CallableValueScope,
    pub environment: Option<crate::facts::CallableEnvironmentId>,
    pub arguments: &'a [Option<HirExprId>],
    pub generics: &'a [(String, etas_types::CallableGenericParamKind)],
    pub type_bindings: &'a [(String, TypeId)],
    pub effect_row_bindings: &'a [(String, EffectRow)],
}

/// A checked method with no callback inputs, requests or trace never embeds
/// a call-site span. Retain one declaration template per method. Its outcome
/// proof is valid only for the exact type bindings used by the descriptor.
pub(crate) struct MethodTemplate {
    types: Vec<(String, TypeId)>,
    summary: EffectSummary,
}

/// A unique checked implementation graph fixes its witness. Only a
/// data-only frame can drop the application identity. Keep the receiver's
/// type arguments separate from the method generics and preserve the lexical
/// owner when resolving open effect rows.
#[derive(PartialEq, Eq, Hash)]
pub(super) struct MethodKey {
    graph: etas_code::CodeFingerprint,
    value: u32,
    analysis: crate::CallableAnalysisKind,
    mode: CallableSummaryMode,
    types: Vec<(String, TypeId)>,
    receiver: Vec<(TypeId, TypeId)>,
    rows: Vec<(String, EffectRow)>,
    row_owner: Option<etas_hir::HirItemId>,
}

fn context_free(
    node: &etas_package_metadata::CallableValueNode,
    checked: &crate::ExternalCallableValueMetadata,
) -> bool {
    let no_parameters = |requests: &Option<crate::ExternalRequestInstantiationMetadata>| {
        requests
            .as_ref()
            .is_none_or(|requests| requests.parameters.is_empty())
    };
    node.parameter_bindings.is_empty()
        && matches!(
            checked.action_trace,
            crate::ExternalActionTraceMetadata::Empty
        )
        && checked.requested_actions.effects.is_empty()
        && no_parameters(&checked.handler_requests)
        && checked
            .default_handler_effects
            .behavior
            .as_ref()
            .is_none_or(|behavior| {
                no_parameters(&behavior.direct.handler_requests)
                    && behavior
                        .guarded
                        .iter()
                        .all(|(_, part)| no_parameters(&part.handler_requests))
            })
}

impl EffectSemantics<'_> {
    pub(crate) fn bind_frozen_graph_environment(
        &self,
        graph: etas_code::CodeFingerprint,
        application: HirExprId,
        bindings: &super::specialize::TraceArgumentBindings,
        state: &EffectState,
        inherited: Option<crate::facts::CallableEnvironmentId>,
    ) -> Result<Option<crate::facts::CallableEnvironmentId>, EffectSpecializationError> {
        let proof = self
            .frozen_graphs
            .get(&graph)
            .ok_or(EffectSpecializationError::InvalidCallableReturnSources)?;
        let mut parameters = crate::facts::OriginBindings::default();
        for (position, symbol) in self
            .unit_params(EffectUnit::Item(proof.identity.owner))
            .ok_or(EffectSpecializationError::InvalidCallableParameterInterface)?
            .iter()
            .enumerate()
        {
            if let Some(binding) = bindings.get(&crate::ParameterCallTarget::Native(*symbol)) {
                parameters.insert(
                    crate::ParameterCallTarget::Graph {
                        graph,
                        parameter: etas_package_metadata::CallableValueParameter {
                            projection: None,
                            scope: CallableValueScope::Root,
                            position: position as u32,
                        },
                    },
                    self.trace_argument_origins(binding, state)?,
                );
            }
        }
        let generics = self
            .native_creation_generics(proof.identity.owner, application, state, inherited)?
            .into_iter()
            .map(|(parameter, value)| match parameter {
                crate::facts::CallableGenericParameter::Native { position, .. } => Ok((
                    crate::facts::CallableGenericParameter::Graph {
                        graph,
                        scope: CallableValueScope::Root,
                        position,
                    },
                    value,
                )),
                _ => Err(EffectSpecializationError::InvalidCallableReturnSources),
            })
            .collect::<Result<_, _>>()?;
        let environment = crate::facts::CallableEnvironment {
            invocation_origin: None,
            invocation_inputs: Default::default(),
            owner: state
                .owner
                .ok_or(EffectSpecializationError::InvalidCallableReturnSources)?,
            parameters,
            generics,
        };
        if environment.parameters.is_empty() && environment.generics.is_empty() {
            return Ok(None);
        }
        let id = crate::facts::CallableEnvironmentId {
            generic_context: crate::facts::CallableEnvironment::generic_identity(
                &environment.generics,
            ),
            instance: None,
            scope: Some(self.callable_environment_scope(environment.owner)?),
            origin: graph,
            application: self.callable_environment_site(application)?,
        };
        self.record_callable_environment(id, environment)?;
        Ok(Some(id))
    }

    pub(super) fn callable_graph(
        &self,
        key: etas_code::CodeFingerprint,
    ) -> Option<(
        &etas_package_metadata::CallableValueGraph,
        &[crate::ExternalCallableValueMetadata],
        &[crate::ExternalExistentialValueMetadata],
        Span,
    )> {
        self.dependencies.read(
            crate::infer::analysis::dependencies::InputFact::CallbackGraph(std::sync::Arc::new(
                key,
            )),
        );
        if let Some(default) = self.external.default_graphs.get(&key).copied() {
            let graph = default.graph.as_ref()?;
            return (graph.values.len() == default.values.len()
                && graph.objects.len() == default.objects.len())
            .then_some((graph, &default.values, &default.objects, default.span));
        }
        if let Some(index) = self.external.implementation_graphs.get(&key) {
            if self.frozen_graphs.contains_key(&key)
                || self.external.metadata_callables.contains_key(&key)
                || self.method_callback_graphs.contains_key(&key)
            {
                return None;
            }
            let method = self.external_implementations.get((*index)?)?;
            return (method.graph.values.len() == method.values.len()
                && method.graph.objects.len() == method.objects.len())
            .then_some((&method.graph, &method.values, &method.objects, method.span));
        }
        if let Some(graph) = self.frozen_graphs.get(&key) {
            if self.external.metadata_callables.contains_key(&key) {
                return None;
            }
            return (graph.graph.values.len() == graph.values.len()
                && graph.graph.objects.len() == graph.objects.len()
                && graph.values.len() == graph.exits.len())
            .then_some((&graph.graph, &graph.values, &graph.objects, graph.anchor));
        }
        if let Some(graph) = self.method_callback_graphs.get(&key) {
            let graph = graph.as_ref()?;
            let argument = graph.argument()?;
            return (argument.sources.values.len() == argument.values.len()
                && argument.sources.objects.len() == argument.objects.len())
            .then_some((
                &argument.sources,
                &argument.values,
                &argument.objects,
                graph.span,
            ));
        }
        let index = self
            .external
            .metadata_callables
            .get(&key)
            .copied()
            .flatten()?;
        let metadata = self.external_summaries.get(index)?;
        let graph = metadata.returned_callables.as_ref()?;
        (graph.values.len() == metadata.callable_values.len()
            && graph.objects.len() == metadata.object_values.len())
        .then_some((
            graph,
            &metadata.callable_values,
            &metadata.object_values,
            metadata.span,
        ))
    }

    pub(crate) fn metadata_callable(
        &self,
        source: crate::MetadataCallableSource,
    ) -> Option<(
        &etas_package_metadata::CallableValueGraph,
        &etas_package_metadata::CallableValueNode,
        &crate::ExternalCallableValueMetadata,
    )> {
        let (graph, values, _, _) = self.callable_graph(source.graph)?;
        Some((
            graph,
            graph.values.get(source.value as usize)?,
            values.get(source.value as usize)?,
        ))
    }

    fn metadata_summary_template(
        &self,
        source: crate::MetadataCallableSource,
        span: Span,
        graph: &etas_package_metadata::CallableValueGraph,
        node: &etas_package_metadata::CallableValueNode,
        checked: &crate::ExternalCallableValueMetadata,
    ) -> Result<EffectSummary, EffectSpecializationError> {
        let parameter_targets = node
            .parameter_bindings
            .iter()
            .map(|binding| {
                (
                    binding.label.clone(),
                    crate::ParameterCallTarget::Graph {
                        graph: source.graph,
                        parameter: binding.parameter,
                    },
                )
            })
            .collect::<Vec<_>>();
        let symbolic_parameter_bounds = node
            .parameter_bindings
            .iter()
            .filter(|binding| {
                binding.parameter.scope == CallableValueScope::Value(source.value)
                    && node.handler_requests.as_ref().is_some_and(|requests| {
                        requests
                            .parameters
                            .iter()
                            .any(|request| matches!(&request.parameter, etas_package_metadata::CallableRequestTarget::Parameter(name) if name == &binding.label))
                    })
                    && metadata_trace_mentions_parameter(&node.action_trace, &binding.label)
            })
            .filter_map(|binding| {
                let ty = *checked.params.get(binding.parameter.position as usize)?;
                let ty = self
                    .project_value(ty, graph.projection_path(binding.parameter).ok()?)
                    .ok()??;
                let Some(etas_types::Type::Function(function)) = self.types.store.get(ty) else {
                    return None;
                };
                function
                    .effects
                    .as_ref()
                    .map(|row| self.row_from_type_ref(row))
            })
            .collect::<Vec<_>>();
        let mut summary = self
            .external_callable_summary(
                crate::pipeline::ExternalCallableEffectView {
                    generic_params: &self
                        .metadata_evidence_generics(source)
                        .ok_or(EffectSpecializationError::InvalidCallableReturnSources)?,
                    handler_requests: checked.handler_requests.as_ref(),
                    parameter_targets: &parameter_targets,
                    public_effects: &checked.public_effects,
                    requested_actions: &checked.requested_actions,
                    handled_requested_actions: &checked.handled_requested_actions,
                    default_handler_effects: Some(&checked.default_handler_effects),
                    action_trace: &checked.action_trace,
                    symbolic_parameter_bounds: &symbolic_parameter_bounds,
                },
                span,
            )
            .ok_or_else(|| EffectSpecializationError::InvalidCallableEnvironment {
                reason: "metadata callable effect summary or parameter bindings are invalid".into(),
            })?;
        if let Some(proof) = self.frozen_graphs.get(&source.graph) {
            summary.exits = proof
                .exits
                .get(source.value as usize)
                .ok_or(EffectSpecializationError::InvalidCallableReturnSources)?
                .clone();
        }
        if !apply_metadata_behavior(&mut summary, &node.behavior) {
            return Err(EffectSpecializationError::InvalidCallableEnvironment {
                reason: "metadata callable behavior is inconsistent with its decoded effects"
                    .into(),
            });
        }
        Ok(summary)
    }

    pub(super) fn prepare_metadata_value_summary(
        &self,
        source: crate::MetadataCallableSource,
        span: Span,
        mode: CallableSummaryMode,
    ) -> Result<CallableSummaryPlan, EffectSpecializationError> {
        let (graph, node, checked) = self.metadata_callable(source).ok_or_else(|| {
            EffectSpecializationError::InvalidCallableEnvironment {
                reason: "metadata callable summary has no checked graph node".into(),
            }
        })?;
        let method = self
            .external
            .implementation_graphs
            .get(&source.graph)
            .and_then(|index| index.and_then(|index| self.external_implementations.get(index)))
            .filter(|_| graph.sources.as_slice() == [CallableValueSource::Value(source.value)]);
        let slot = method
            .filter(|_| context_free(node, checked))
            .and_then(|_| self.external.method_template(source.graph, graph));
        let cached = slot.and_then(|slot| slot.get());
        let template = match cached {
            Some(template) => std::borrow::Cow::Borrowed(&template.summary),
            None => std::borrow::Cow::Owned(
                self.metadata_summary_template(source, span, graph, node, checked)?,
            ),
        };
        // Resolve pending origins once for this application. Both generic
        // namespaces and the specialization owner refer to this same frame.
        let mut environment = source
            .environment
            .map(|id| self.shared_callable_environment(id))
            .transpose()?;
        let owner_parameters = self.metadata_owner_parameters(source.graph);
        let (types, rows) = self.captured_metadata_generics(
            source,
            mode,
            node,
            owner_parameters,
            environment.as_deref(),
        )?;
        let type_parameters = match owner_parameters {
            Some(parameters) => {
                Self::captured_owner_types(source, parameters, environment.as_deref())?
            }
            None => Default::default(),
        };
        // Re-read the current frame even on a hit so dependency tracking,
        // projection resolution and scope validation remain site-local.
        let data_only = slot.is_some()
            && environment.as_ref().is_none_or(|frame| {
                frame
                    .parameters
                    .values()
                    .all(crate::facts::Origins::is_empty)
                    && source.environment.is_some_and(|id| {
                        self.callable_environments
                            .borrow()
                            .get(&id)
                            .is_some_and(|stored| std::sync::Arc::ptr_eq(stored, frame))
                    })
            });
        let key = data_only.then(|| {
            let mut receiver = type_parameters
                .iter()
                .map(|(&k, &v)| (k, v))
                .collect::<Vec<_>>();
            receiver.sort_unstable();
            MethodKey {
                graph: source.graph,
                value: source.value,
                analysis: source.analysis,
                mode,
                types: types.clone(),
                receiver,
                rows: rows.clone(),
                row_owner: environment
                    .as_ref()
                    .filter(|_| !rows.is_empty())
                    .map(|env| env.owner),
            }
        });
        let core = key
            .as_ref()
            .and_then(|k| self.callable_summaries.borrow().methods.get(k).cloned());
        if let Some(core) = core {
            self.metadata_callable_scopes(source)?;
            self.callable_summaries.borrow_mut().metrics.method_hits += 1;
            return Ok(CallableSummaryPlan::Leaf(core));
        }
        let mut summary = template.into_owned();
        if let Some(method) = method {
            if cached.is_none() {
                let (requirements, obligations) = self.method_requirements(&method.requirements)?;
                summary.record_requirements(&requirements, &obligations);
            }
            if let Some(contract) = &method.callable_contract
                && cached.is_none_or(|template| template.types != types)
            {
                summary.exits = self.external_callback_outcomes(
                    contract,
                    &summary,
                    &etas_types::FlowType {
                        input: checked.params.clone(),
                        output: checked.output,
                        effects: None,
                    },
                    span,
                    &types,
                    &node
                        .generic_params
                        .iter()
                        .map(|parameter| {
                            (
                                parameter.name.clone(),
                                match parameter.kind {
                                    etas_package_metadata::GenericParamKind::Type => {
                                        etas_types::CallableGenericParamKind::Type
                                    }
                                    etas_package_metadata::GenericParamKind::Effect => {
                                        etas_types::CallableGenericParamKind::Effect
                                    }
                                },
                            )
                        })
                        .collect::<Vec<_>>(),
                )?;
            }
            if let (Some(slot), None) = (slot, cached) {
                let _ = slot.set(Box::new(MethodTemplate {
                    types: types.clone(),
                    summary: summary.clone(),
                }));
            }
        }
        let started = self
            .callable_summaries
            .borrow()
            .metrics
            .enabled
            .then(std::time::Instant::now);
        summary = self
            .specialize_summary_with_residual_bindings(
                &summary,
                &[],
                &types,
                &type_parameters,
                &rows,
                None,
                environment.as_ref().map(|env| env.owner),
            )
            .map_err(|error| match error {
                EffectSpecializationError::InvalidCallableReturnSources => {
                    EffectSpecializationError::InvalidCallableEnvironment {
                        reason: "metadata callable generic summary cannot be specialized".into(),
                    }
                }
                other => other,
            })?;
        self.callable_summaries.borrow_mut().metrics.specialize(
            source,
            mode,
            started.map_or(0, |start| start.elapsed().as_nanos() as u64),
        );
        if let Some(key) = key {
            self.metadata_callable_scopes(source)?;
            // No trace, request parameter, callback exit or selector in a
            // context-free template can carry the application's span. The
            // enclosing call still applies its own handlers and authority.
            self.callable_summaries
                .borrow_mut()
                .methods
                .insert(key, summary.clone());
            return Ok(CallableSummaryPlan::Leaf(summary));
        }
        let invocation_state = EffectState {
            owner: environment.as_ref().map(|environment| environment.owner),
            application: source.environment.map(Self::callable_invocation_context),
            ..EffectState::default()
        };
        if let (Some(id), Some(environment)) = (source.environment, &mut environment) {
            let mut parameters = node
                .parameter_bindings
                .iter()
                .map(|binding| binding.parameter)
                .collect::<BTreeSet<_>>();
            for reference in summary.action_trace.parameter_calls() {
                if let crate::ParameterCallTarget::MetadataSpecMethod { invocation, .. } =
                    reference.target
                {
                    self.dependencies
                        .read(crate::infer::analysis::dependencies::InputFact::MethodEvidence);
                    if let Some(definition) = self.method_evidence.borrow().get(&invocation) {
                        parameters.extend(definition.parameters.iter().filter_map(
                            |(_, target)| match target {
                                crate::ParameterCallTarget::Graph { graph, parameter }
                                    if *graph == source.graph =>
                                {
                                    Some(*parameter)
                                }
                                _ => None,
                            },
                        ));
                    }
                }
            }
            parameters.retain(|parameter| {
                parameter.projection.is_some()
                    && environment
                        .parameters
                        .contains_key(&crate::ParameterCallTarget::Graph {
                            graph: source.graph,
                            parameter: etas_package_metadata::CallableValueParameter {
                                projection: None,
                                ..*parameter
                            },
                        })
            });
            if !parameters.is_empty() {
                let application = self
                    .capture_site_expression(id.application)
                    .ok_or(EffectSpecializationError::InvalidCallableReturnSources)?;
                self.bind_metadata_parameter_origins(
                    source.graph,
                    &parameters.into_iter().collect::<Vec<_>>(),
                    std::sync::Arc::make_mut(environment),
                    Some(id),
                    &invocation_state,
                    application,
                )?;
            }
        }
        let scopes = self.metadata_callable_scopes(source)?;
        // A declaration descriptor keeps its inputs formal. A checked method
        // application captures them, including when its descriptor is exported.
        let applied_implementation = (mode != CallableSummaryMode::Descriptor
            || source.environment.is_some())
            && self
                .external
                .implementation_graphs
                .contains_key(&source.graph)
            && graph.sources.as_slice() == [CallableValueSource::Value(source.value)];
        let applied_inputs = environment.as_ref().is_some_and(|environment| {
            (0..node.params.len()).all(|position| {
                environment
                    .parameters
                    .contains_key(&crate::ParameterCallTarget::Graph {
                        graph: source.graph,
                        parameter: etas_package_metadata::CallableValueParameter {
                            scope: CallableValueScope::Value(source.value),
                            position: position as u32,
                            projection: None,
                        },
                    })
            })
        });
        let applied_implementation = applied_implementation || applied_inputs;
        let mut own_parameters = node
            .parameter_bindings
            .iter()
            .filter(|binding| {
                !applied_implementation
                    && (binding.parameter.scope == CallableValueScope::Value(source.value)
                        || (mode == CallableSummaryMode::Descriptor
                            && binding.parameter.scope != CallableValueScope::Root
                            && scopes.contains(&binding.parameter.scope)))
            })
            .map(|binding| crate::ParameterCallTarget::Graph {
                graph: source.graph,
                parameter: binding.parameter,
            })
            .collect();
        let mut bindings = environment
            .as_ref()
            .map_or_else(BTreeMap::new, |environment| {
                environment
                    .parameters
                    .iter()
                    .filter(|(target, _)| is_captured_parameter(**target, source, &scopes)
                        || (applied_implementation && matches!(self.parameter_projection_target(**target).map_or(**target, |(root, _)| root), crate::ParameterCallTarget::Graph { graph, parameter }
                            if graph == source.graph && parameter.scope == CallableValueScope::Value(source.value))))
                    .map(|(target, sources)| {
                        (
                            *target,
                            super::specialize::TraceArgumentBinding::Origins(sources.clone()),
                        )
                    })
                    .collect::<super::specialize::TraceArgumentBindings>()
            });

        self.bind_spec_method_arguments(
            &summary,
            &mut bindings,
            || {
                Ok(source
                    .environment
                    .map_or(source.graph, |environment| environment.application))
            },
            &invocation_state,
            super::callable_generics::ScopedGenericArguments {
                types: &types,
                parameters: Some(&type_parameters),
                rows: &rows,
            },
            &mut own_parameters,
            true,
        )?;
        if let Some(id) = source.environment {
            let mut captured_facts = self.callable_environment(id)?;
            for (target, binding) in &bindings {
                if let super::specialize::TraceArgumentBinding::Origins(origins) = binding {
                    captured_facts.parameters.insert(*target, origins.clone());
                }
            }
            self.record_callable_environment(id, captured_facts)?;
        }
        let bindings = bindings
            .into_iter()
            .map(|(target, binding)| match binding {
                super::specialize::TraceArgumentBinding::Origins(sources) => Ok((target, sources)),
                _ => Err(EffectSpecializationError::InvalidCallableEnvironment {
                    reason: "metadata invocation contains an unbound expression".into(),
                }),
            })
            .collect::<Result<crate::facts::OriginBindings, _>>()?;
        Ok(CallableSummaryPlan::Captured(
            CallableSummaryInstantiation {
                template: summary,
                bindings,
                own_parameters,
                type_bindings: types,
            },
        ))
    }

    pub(super) fn metadata_callable_scopes(
        &self,
        source: crate::MetadataCallableSource,
    ) -> Result<BTreeSet<CallableValueScope>, EffectSpecializationError> {
        let (graph, _, _) = self
            .metadata_callable(source)
            .ok_or(EffectSpecializationError::InvalidCallableReturnSources)?;
        let mut scope = CallableValueScope::Value(source.value);
        let mut scopes = BTreeSet::new();
        loop {
            if !scopes.insert(scope)
                || scopes.len() > etas_package_metadata::MAX_METADATA_GRAPH_DEPTH + 1
            {
                return Err(EffectSpecializationError::InvalidCallableEnvironment {
                    reason: "metadata callable has an invalid lexical scope graph".into(),
                });
            }
            let CallableValueScope::Value(value) = scope else {
                return Ok(scopes);
            };
            scope = graph
                .values
                .get(value as usize)
                .ok_or(EffectSpecializationError::InvalidCallableReturnSources)?
                .parent_scope;
        }
    }

    pub(super) fn metadata_value_sources(
        &self,
        context: MetadataCallBindings<'_>,
        sources: &[CallableValueSource],
        state: &EffectState,
        output: HirExprId,
    ) -> Result<crate::facts::Origins, EffectSpecializationError> {
        if sources.is_empty() {
            return Ok(crate::facts::Origins::default());
        }
        let (key, environment, environment_id) =
            self.bind_metadata_environment(context, state, output)?;
        let mut found = crate::facts::Origins::default();
        for source in sources {
            match source {
                CallableValueSource::Existential(object) => {
                    self.callable_graph(key)
                        .and_then(|(graph, _, _, _)| graph.objects.get(*object as usize))
                        .ok_or(EffectSpecializationError::InvalidCallableReturnSources)?;
                    found.insert(LatentSource::MetadataObject(crate::MetadataObjectSource {
                        graph: key,
                        object: *object,
                        environment: environment_id,
                    }));
                }
                CallableValueSource::Value(value) | CallableValueSource::FrozenContract(value) => {
                    let source = crate::MetadataCallableSource {
                        graph: key,
                        value: *value,
                        environment: environment_id,
                        analysis: if matches!(source, CallableValueSource::FrozenContract(_)) {
                            crate::CallableAnalysisKind::FrozenContract
                        } else {
                            crate::CallableAnalysisKind::CheckedRevision
                        },
                    };
                    self.metadata_callable(source)
                        .ok_or(EffectSpecializationError::InvalidCallableReturnSources)?;
                    found.insert(LatentSource::Metadata(source));
                }
                CallableValueSource::Parameter(parameter) => {
                    let target = crate::ParameterCallTarget::Graph {
                        graph: key,
                        parameter: *parameter,
                    };
                    let origins = match environment.parameters.get(&target) {
                        Some(origins) => origins.clone(),
                        None => self.metadata_parameter_origins(key, *parameter, &environment, environment_id, state, output)?
                            .ok_or_else(|| EffectSpecializationError::InvalidCallableEnvironment {
                                reason: format!("returned metadata parameter {parameter:?} has no captured value origins"),
                            })?,
                    };
                    found.extend(origins);
                }
            }
        }
        Ok(found)
    }

    pub(super) fn record_metadata_sources(
        &self,
        context: MetadataCallBindings<'_>,
        sources: &[CallableValueSource],
        state: &mut EffectState,
        output: HirExprId,
    ) -> Result<(), EffectSpecializationError> {
        if !self.expr_type_contains_flow(output) && !self.expr_type_has_parameters(output) {
            return Ok(());
        }
        if sources.is_empty() {
            return Err(EffectSpecializationError::InvalidCallableReturnSources);
        }
        let found = self.metadata_value_sources(context, sources, state, output)?;
        state
            .local_latent_values
            .record_value_sources(output, found);
        Ok(())
    }

    pub(super) fn record_metadata_projections(
        &self,
        context: MetadataCallBindings<'_>,
        projections: &[etas_package_metadata::CallableReturnedProjection],
        state: &mut EffectState,
        output: HirExprId,
    ) -> Result<(), EffectSpecializationError> {
        if !self.expr_type_contains_flow(output) && !self.expr_type_has_parameters(output) {
            return Ok(());
        }
        for projection in projections {
            let data = self
                .types
                .facts
                .expr_types
                .get(&output)
                .and_then(|ty| {
                    self.project_existing_value(*ty, &projection.path)
                        .ok()
                        .flatten()
                })
                .is_some_and(|ty| self.known_data_payload(ty));
            let found = if data {
                crate::facts::Origins::default()
            } else {
                match &projection.sources {
                    Some(sources) => {
                        self.metadata_value_sources(context, sources, state, output)?
                    }
                    None => {
                        crate::facts::Origins::from([LatentSource::Unavailable { expr: output }])
                    }
                }
            };
            let key = (output, projection.path.clone());
            state
                .local_latent_values
                .extend_projection(&key, &found, false);
            if projection.sources.is_some() {
                self.discovered_call_results
                    .borrow_mut()
                    .extend_projection(key, found);
            }
        }
        Ok(())
    }

    pub(super) fn metadata_return_projection(
        &self,
        source: crate::MetadataCallableSource,
        path: &[etas_code::descriptor::ValueProjectionStep],
        state: &EffectState,
        application: HirExprId,
    ) -> Option<crate::facts::Origins> {
        let (_, node, checked) = self.metadata_callable(source)?;
        if !node.params.is_empty() {
            let environment = source
                .environment
                .and_then(|id| self.shared_callable_environment(id).ok())?;
            if (0..node.params.len()).any(|position| {
                !environment
                    .parameters
                    .contains_key(&crate::ParameterCallTarget::Graph {
                        graph: source.graph,
                        parameter: etas_package_metadata::CallableValueParameter {
                            scope: CallableValueScope::Value(source.value),
                            position: position as u32,
                            projection: None,
                        },
                    })
            }) {
                return None;
            }
        }
        let data_output = (|| {
            let template = self
                .project_existing_value(checked.output, path)
                .ok()
                .flatten()
                .unwrap_or(checked.output);
            let parameters = self
                .type_indexes
                .shapes(self.types)
                .data_payload_parameters(self.types, template)?;
            if parameters.is_empty() {
                return Some(true);
            }
            let (types, _) = self.metadata_environment_generics(source).ok()?;
            let owner_parameters = self.metadata_environment_type_parameters(source).ok()?;
            let names = types.into_iter().collect();
            let mut substitution = etas_types::TypeSubstitutionEngine::existing_indexed(
                &self.types.store,
                self.type_lookup(),
                &names,
            )
            .with_type_parameters(&owner_parameters);
            for parameter in parameters {
                let argument = substitution.substitute(parameter).ok()?;
                if argument == parameter || !self.known_data_payload(argument) {
                    return None;
                }
            }
            Some(true)
        })();
        if data_output == Some(true) {
            return Some(crate::facts::Origins::default());
        }
        let mut selected = if path.is_empty() {
            Vec::new()
        } else {
            super::return_projection::returned_positions(
                node.returned_projections
                    .iter()
                    .map(|projection| (projection.path.as_slice(), &projection.sources)),
                path,
            )
        };
        if selected.is_empty() {
            selected.push((&node.returned_sources, path.to_vec()));
        }
        let mut result = crate::facts::Origins::default();
        for (sources, suffix) in selected {
            let found = self
                .metadata_projected_sources(
                    MetadataCallBindings {
                        key: Some(source.graph),
                        scope: CallableValueScope::Value(source.value),
                        environment: source.environment,
                        arguments: &[],
                        generics: &[],
                        type_bindings: &[],
                        effect_row_bindings: &[],
                    },
                    sources.as_ref()?,
                    &suffix,
                    state,
                    application,
                )
                .ok()??;
            result.extend(found);
        }
        Some(result)
    }

    pub(super) fn record_applied_metadata_method_returns(
        &self,
        source: crate::MetadataCallableSource,
        call: HirExprId,
        state: &mut EffectState,
    ) -> Result<(), EffectSpecializationError> {
        let (_, node, _) = self
            .metadata_callable(source)
            .ok_or(EffectSpecializationError::InvalidCallableReturnSources)?;
        // A generic return recipe can instantiate to ordinary data. Only
        // callable or still-symbolic result types need callable source evidence.
        if !self.expr_type_contains_flow(call) && !self.expr_type_has_parameters(call) {
            return Ok(());
        }
        self.record_metadata_projections(
            MetadataCallBindings {
                key: Some(source.graph),
                scope: CallableValueScope::Value(source.value),
                environment: source.environment,
                arguments: &[],
                generics: &[],
                type_bindings: &[],
                effect_row_bindings: &[],
            },
            &node.returned_projections,
            state,
            call,
        )?;
        // A generic result can acquire nested callable payloads only after
        // instantiation. Select those positions from the checked return recipe
        // before its aggregate origins are joined.
        let paths = self
            .value_payload_paths(self.types.facts.expr_types[&call])
            .ok_or(EffectSpecializationError::InvalidCallableReturnSources)?;
        for path in paths {
            if self.position_payload_carrier(call, &path) {
                continue;
            }
            if let Some(found) = self.metadata_return_projection(source, &path, state, call) {
                let key = (call, path);
                let position = state
                    .local_latent_values
                    .value_projections
                    .entry(key.clone())
                    .or_default();
                let complete = !found
                    .iter()
                    .any(|source| matches!(source, LatentSource::Unavailable { .. }));
                if complete {
                    position.retain(|source| !matches!(source, LatentSource::Unavailable { expr } if *expr == call));
                }
                position.extend(found.iter().copied());
                if complete {
                    self.discovered_call_results
                        .borrow_mut()
                        .extend_projection(key, found);
                }
            }
        }
        if let Some(returned) = &node.returned_sources {
            // Receiver, callback and generic arguments are already captured by
            // the checked method application, not a second invocation here.
            self.record_metadata_sources(
                MetadataCallBindings {
                    key: Some(source.graph),
                    scope: CallableValueScope::Value(source.value),
                    environment: source.environment,
                    arguments: &[],
                    generics: &[],
                    type_bindings: &[],
                    effect_row_bindings: &[],
                },
                returned,
                state,
                call,
            )?;
        } else if self.is_typed_flow_expr(call) {
            return Err(EffectSpecializationError::InvalidCallableEnvironment {
                reason: format!(
                    "metadata method {} has no checked callable return origins",
                    source.value
                ),
            });
        } else {
            self.record_metadata_aggregate_sources(call, state);
        }
        Ok(())
    }

    fn record_metadata_aggregate_sources(&self, call: HirExprId, state: &mut EffectState) {
        let Some(paths) = self
            .types
            .facts
            .expr_types
            .get(&call)
            .and_then(|ty| self.value_payload_paths(*ty))
        else {
            return;
        };
        if paths.is_empty() {
            return;
        }
        let mut sources = crate::facts::Origins::default();
        for path in paths {
            sources.extend(
                self.projected_sources(call, &path, state)
                    .unwrap_or_else(|| {
                        crate::facts::Origins::from([LatentSource::Unavailable { expr: call }])
                    }),
            );
        }
        state
            .local_latent_values
            .record_value_sources(call, sources);
    }

    pub(super) fn bind_metadata_environment(
        &self,
        context: MetadataCallBindings<'_>,
        state: &EffectState,
        output: HirExprId,
    ) -> Result<
        (
            etas_code::CodeFingerprint,
            crate::facts::CallableEnvironment,
            Option<crate::facts::CallableEnvironmentId>,
        ),
        EffectSpecializationError,
    > {
        let key = context
            .key
            .ok_or(EffectSpecializationError::InvalidCallableReturnSources)?;
        let mut environment = match context.environment {
            Some(id) => self.callable_environment(id)?,
            None => crate::facts::CallableEnvironment {
                invocation_origin: None,
                invocation_inputs: Default::default(),
                owner: state
                    .owner
                    .ok_or(EffectSpecializationError::InvalidCallableReturnSources)?,
                parameters: Default::default(),
                generics: Default::default(),
            },
        };
        environment.owner = state
            .owner
            .ok_or(EffectSpecializationError::InvalidCallableReturnSources)?;
        for (position, (name, kind)) in context.generics.iter().enumerate() {
            use crate::facts::{CallableGenericParameter as P, CallableGenericValue as V};
            let value = match kind {
                etas_types::CallableGenericParamKind::Type => V::Type(
                    context
                        .type_bindings
                        .iter()
                        .find(|(param, _)| param == name)
                        .map(|(_, ty)| *ty)
                        .ok_or_else(|| EffectSpecializationError::MissingTypeBinding {
                            param: name.clone(),
                        })?,
                ),
                etas_types::CallableGenericParamKind::Effect => V::EffectRow(
                    context
                        .effect_row_bindings
                        .iter()
                        .find(|(param, _)| param == name)
                        .map(|(_, row)| row.clone())
                        .ok_or_else(|| EffectSpecializationError::MissingEffectRowBinding {
                            param: name.clone(),
                        })?,
                ),
            };
            environment.generics.insert(
                P::Graph {
                    graph: key,
                    scope: context.scope,
                    position: position as u32,
                },
                value,
            );
        }
        for (position, argument) in context.arguments.iter().enumerate() {
            let Some(expr) = argument else {
                if let Some(binding) = self.default_argument_binding(output, position, state)? {
                    let root = crate::ParameterCallTarget::Graph {
                        graph: key,
                        parameter: etas_package_metadata::CallableValueParameter {
                            projection: None,
                            scope: context.scope,
                            position: position as u32,
                        },
                    };
                    environment
                        .parameters
                        .insert(root, self.trace_argument_origins(&binding, state)?);
                    if let super::specialize::TraceArgumentBinding::InputData { argument, .. } =
                        binding
                    {
                        for projection in &argument.projections {
                            let target = self
                                .intern_external_parameter_projection(root, projection.path.clone())
                                .ok_or(
                                    EffectSpecializationError::InvalidCallableParameterInterface,
                                )?;
                            environment
                                .parameters
                                .insert(target, projection.sources.clone());
                        }
                    }
                }
                continue;
            };
            let origins = self.trace_argument_origins(
                &super::specialize::TraceArgumentBinding::Expression(*expr),
                state,
            )?;
            environment.parameters.insert(
                crate::ParameterCallTarget::Graph {
                    graph: key,
                    parameter: etas_package_metadata::CallableValueParameter {
                        projection: None,
                        scope: context.scope,
                        position: position as u32,
                    },
                },
                origins,
            );
            if let Some(paths) = self
                .types
                .facts
                .expr_types
                .get(expr)
                .and_then(|ty| self.value_payload_paths(*ty))
            {
                for path in paths {
                    if path.is_empty() {
                        continue;
                    }
                    let root = crate::ParameterCallTarget::Graph {
                        graph: key,
                        parameter: etas_package_metadata::CallableValueParameter {
                            projection: None,
                            scope: context.scope,
                            position: position as u32,
                        },
                    };
                    let target = self
                        .intern_external_parameter_projection(root, path.clone())
                        .ok_or(EffectSpecializationError::InvalidCallableParameterInterface)?;
                    let origins = self.trace_argument_origins(
                        &super::specialize::TraceArgumentBinding::ProjectedExpression {
                            expr: *expr,
                            path,
                        },
                        state,
                    )?;
                    environment.parameters.insert(target, origins);
                }
            }
        }
        let (graph, _, _, _) = self
            .callable_graph(key)
            .ok_or(EffectSpecializationError::InvalidCallableReturnSources)?;
        // An already applied method supplies its captured environment and no
        // second argument list. Keep those checked projection bindings intact.
        if !graph.parameter_projections.is_empty() && !context.arguments.is_empty() {
            for &parameter in self.external.projected_parameters(key, graph).iter() {
                if parameter.scope != context.scope {
                    continue;
                }
                let expr = context
                    .arguments
                    .get(parameter.position as usize)
                    .copied()
                    .flatten();
                let path = graph
                    .projection_path(parameter)
                    .map_err(
                        |error| EffectSpecializationError::InvalidCallableEnvironment {
                            reason: error.to_string(),
                        },
                    )?
                    .to_vec();
                let structural = path
                    .iter()
                    .take_while(|step| {
                        etas_code::descriptor::ValueProjectionStep::call_inputs(
                            std::slice::from_ref(step),
                        )
                        .is_empty()
                            && !matches!(
                                step,
                                etas_code::descriptor::ValueProjectionStep::CallResult
                            )
                    })
                    .cloned()
                    .collect::<Vec<_>>();
                let Some(expr) = expr else {
                    if structural.len() != path.len() && structural.is_empty() {
                        continue;
                    }
                    let Some(mut binding) =
                        self.default_argument_binding(output, parameter.position as usize, state)?
                    else {
                        return Err(EffectSpecializationError::InvalidCallableParameterInterface);
                    };
                    let selected = if structural.len() != path.len() {
                        &structural
                    } else {
                        &path
                    };
                    if let super::specialize::TraceArgumentBinding::InputData { path, .. } =
                        &mut binding
                    {
                        *path = selected.clone();
                    }
                    let origins = self.trace_argument_origins(&binding, state)?;
                    let target = if structural.len() != path.len() {
                        self.intern_external_parameter_projection(
                            crate::ParameterCallTarget::Graph {
                                graph: key,
                                parameter: etas_package_metadata::CallableValueParameter {
                                    projection: None,
                                    ..parameter
                                },
                            },
                            structural,
                        )
                        .ok_or(EffectSpecializationError::InvalidCallableParameterInterface)?
                    } else {
                        crate::ParameterCallTarget::Graph {
                            graph: key,
                            parameter,
                        }
                    };
                    environment.parameters.insert(target, origins);
                    continue;
                };
                if structural.len() != path.len() {
                    if !structural.is_empty() {
                        let root = crate::ParameterCallTarget::Graph {
                            graph: key,
                            parameter: etas_package_metadata::CallableValueParameter {
                                projection: None,
                                ..parameter
                            },
                        };
                        let target = self
                            .intern_external_parameter_projection(root, structural.clone())
                            .ok_or(EffectSpecializationError::InvalidCallableParameterInterface)?;
                        let sources = self.trace_argument_origins(
                            &super::specialize::TraceArgumentBinding::ProjectedExpression {
                                expr,
                                path: structural,
                            },
                            state,
                        )?;
                        environment.parameters.insert(target, sources);
                    }
                    continue;
                }
                let origins = self.trace_argument_origins(
                    &super::specialize::TraceArgumentBinding::ProjectedExpression { expr, path },
                    state,
                )?;
                environment.parameters.insert(
                    crate::ParameterCallTarget::Graph {
                        graph: key,
                        parameter,
                    },
                    origins,
                );
            }
        }
        let environment_id = if environment.parameters.is_empty() && environment.generics.is_empty()
        {
            None
        } else {
            let application = self.callable_environment_site(output)?;
            let origin = context.environment.map(|id| id.origin).unwrap_or_else(|| {
                let mut bytes = Vec::with_capacity(64);
                bytes.extend_from_slice(key.as_bytes());
                bytes.extend_from_slice(application.as_bytes());
                etas_code::CodeFingerprint::of_bytes(
                    "etas.effects.metadata-closure-origin.v1",
                    &bytes,
                )
            });
            let id = crate::facts::CallableEnvironmentId {
                generic_context: crate::facts::CallableEnvironment::generic_identity(
                    &environment.generics,
                ),
                instance: None,
                scope: Some(self.callable_environment_scope(environment.owner)?),
                origin,
                application,
            };
            self.record_callable_environment(id, environment.clone())?;
            Some(id)
        };
        Ok((key, environment, environment_id))
    }

    pub(crate) fn metadata_value_call(
        &self,
        mut source: crate::MetadataCallableSource,
        site: &CallSite<EffectUnit>,
        state: &mut EffectState,
    ) -> Result<EffectSummary, EffectSpecializationError> {
        let (_, node, checked) = self
            .metadata_callable(source)
            .ok_or(EffectSpecializationError::InvalidCallableReturnSources)?;
        let generics = node
            .generic_params
            .iter()
            .map(|parameter| {
                (
                    parameter.name.clone(),
                    match parameter.kind {
                        etas_package_metadata::GenericParamKind::Type => {
                            etas_types::CallableGenericParamKind::Type
                        }
                        etas_package_metadata::GenericParamKind::Effect => {
                            etas_types::CallableGenericParamKind::Effect
                        }
                    },
                )
            })
            .collect::<Vec<_>>();
        let (call_types, call_rows) = self.checked_call_generic_values(site.call, state)?;
        let arguments = self.call_argument_slots(site, node.params.len())?;
        {
            source.environment = self
                .bind_metadata_environment(
                    MetadataCallBindings {
                        key: Some(source.graph),
                        scope: CallableValueScope::Value(source.value),
                        environment: source.environment,
                        arguments: &arguments,
                        generics: &generics,
                        type_bindings: &call_types,
                        effect_row_bindings: &call_rows,
                    },
                    state,
                    site.call,
                )?
                .2;
        }
        let signature = self
            .flow_type_for_expr(site.callee_expr)
            .ok_or(EffectSpecializationError::InvalidCallableParameterInterface)?;
        let (types, rows) = self.metadata_environment_generics(source)?;
        let type_parameters = self.metadata_environment_type_parameters(source)?;
        let substitutions = types.iter().cloned().collect();
        let type_rows = self.type_row_arguments(&rows, state.owner)?;
        let mut substitution = self
            .type_substitution(&substitutions)
            .with_type_parameters(&type_parameters)
            .with_effect_arguments(&type_rows);
        let params = checked
            .params
            .iter()
            .map(|ty| substitution.substitute(*ty))
            .collect::<Result<Vec<_>, _>>()?;
        let output = substitution.substitute(checked.output)?;
        let relation = TypeRelation::new(&self.types.store);
        let equivalent = |left, right| {
            relation.assignable(left, right).is_ok() && relation.assignable(right, left).is_ok()
        };
        if signature.input.len() != checked.params.len()
            || !signature
                .input
                .iter()
                .zip(&params)
                .all(|(left, right)| equivalent(*left, *right))
            || !equivalent(signature.output, output)
        {
            return Err(EffectSpecializationError::InvalidCallableParameterInterface);
        }
        let mut summary = self
            .latent_source_summary(LatentSource::Metadata(source), site.span)
            .map_err(|error| match error {
                EffectSpecializationError::InvalidCallableReturnSources => {
                    EffectSpecializationError::InvalidCallableEnvironment {
                        reason: "metadata callable has no solved latent summary".into(),
                    }
                }
                other => other,
            })?;
        let targets = (0..node.params.len())
            .map(|position| crate::ParameterCallTarget::Graph {
                graph: source.graph,
                parameter: etas_package_metadata::CallableValueParameter {
                    projection: None,
                    scope: CallableValueScope::Value(source.value),
                    position: position as u32,
                },
            })
            .collect::<Vec<_>>();
        let mut bindings = self.call_trace_bindings(site, &targets, state)?;
        if let Some(id) = source.environment {
            for (&target, sources) in &self.shared_callable_environment(id)?.parameters {
                if matches!(target, crate::ParameterCallTarget::Graph { graph, parameter } if graph == source.graph && parameter.projection.is_some())
                {
                    bindings.insert(
                        target,
                        super::specialize::TraceArgumentBinding::Origins(sources.clone()),
                    );
                }
            }
        }
        self.bind_spec_method_arguments(
            &summary,
            &mut bindings,
            || self.callable_environment_site(site.call),
            state,
            super::callable_generics::ScopedGenericArguments::named(&call_types, &call_rows),
            &mut BTreeSet::new(),
            false,
        )?;
        let inferred = self.inferred_callback_parameters(&targets, &params)?;
        let template = summary.action_trace.clone();
        self.merge_parameter_call_summaries(&mut summary, &template, &bindings, state, &inferred)
            .map_err(|error| match error {
                EffectSpecializationError::InvalidCallableReturnSources => {
                    EffectSpecializationError::InvalidCallableEnvironment {
                        reason: "metadata callable parameter summary cannot be instantiated".into(),
                    }
                }
                other => other,
            })?;
        summary.action_trace = self
            .specialize_parameter_call_trace(&template, &bindings, state)
            .map_err(|error| match error {
                EffectSpecializationError::InvalidCallableReturnSources => {
                    EffectSpecializationError::InvalidCallableEnvironment {
                        reason: "metadata callable parameter trace cannot be instantiated".into(),
                    }
                }
                other => other,
            })?;
        if let Some(bound) = &signature.effects {
            let coverage = crate::EffectCoverage {
                registry: self.registry,
                types: &self.types.store,
            };
            if !coverage.row_covers(&self.row_from_type_ref(bound), &summary.escaping_effects) {
                return Err(EffectSpecializationError::InvalidCallableEnvironment {
                    reason: format!(
                        "metadata callable escaping effects {:?} exceed checked callable row {:?}",
                        summary.escaping_effects, bound
                    ),
                });
            }
        }
        self.record_metadata_projections(
            MetadataCallBindings {
                key: Some(source.graph),
                scope: CallableValueScope::Value(source.value),
                environment: source.environment,
                arguments: &arguments,
                generics: &generics,
                type_bindings: &call_types,
                effect_row_bindings: &call_rows,
            },
            &node.returned_projections,
            state,
            site.call,
        )?;
        if let Some(returned) = &node.returned_sources
            && (self.expr_type_contains_flow(site.call) || self.expr_type_has_parameters(site.call))
        {
            self.record_metadata_sources(
                MetadataCallBindings {
                    key: Some(source.graph),
                    scope: CallableValueScope::Value(source.value),
                    environment: source.environment,
                    arguments: &arguments,
                    generics: &generics,
                    type_bindings: &call_types,
                    effect_row_bindings: &call_rows,
                },
                returned,
                state,
                site.call,
            )?;
        } else if self.flow_type_for_expr(site.call).is_some() {
            state
                .local_latent_values
                .record_value_sources(site.call, [LatentSource::Unavailable { expr: site.call }]);
        } else {
            self.record_metadata_aggregate_sources(site.call, state);
        }
        Ok(summary)
    }
}

fn metadata_trace_mentions_parameter(
    trace: &etas_package_metadata::ActionTrace,
    label: &str,
) -> bool {
    use etas_package_metadata::ActionTrace;
    let mut pending = vec![trace];
    while let Some(trace) = pending.pop() {
        match trace {
            ActionTrace::ParameterCall { parameter: etas_package_metadata::CallableRequestTarget::Parameter(name) } if name == label => return true,
            ActionTrace::Seq(parts) | ActionTrace::Choice(parts) => pending.extend(parts),
            ActionTrace::Recursive { body: Some(part), .. } | ActionTrace::Repeat(part) => pending.push(part),
            ActionTrace::Widened {
                parameter_calls, ..
            } if parameter_calls.iter().any(|parameter| matches!(parameter, etas_package_metadata::CallableRequestTarget::Parameter(name) if name == label)) => return true,
            _ => {}
        }
    }
    false
}

pub(super) fn apply_metadata_behavior(
    summary: &mut crate::EffectSummary,
    metadata: &etas_package_metadata::CallableValueBehavior,
) -> bool {
    let (determinism, support) = behavior::lower(metadata);
    let independent = metadata
        .independent_determinism
        .map(behavior::lower_determinism);
    if summary.determinism > determinism
        || !summary.support.less_equal(&support)
        || independent.is_some_and(|value| value > determinism)
        || (summary.action_trace.has_parameter_calls() && independent.is_none())
    {
        return false;
    }
    summary.determinism = determinism;
    summary.independent_determinism = independent;
    summary.support = support;
    true
}

pub(super) mod behavior;

fn is_captured_parameter(
    target: crate::ParameterCallTarget,
    source: crate::MetadataCallableSource,
    scopes: &BTreeSet<CallableValueScope>,
) -> bool {
    matches!(target, crate::ParameterCallTarget::Graph { graph, parameter }
        if graph == source.graph && parameter.scope != CallableValueScope::Value(source.value) && scopes.contains(&parameter.scope))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn invocation_parameters_shadow_old_environment_entries() {
        let graph = etas_code::CodeFingerprint::of_bytes("test.metadata-captures", b"graph");
        let other = etas_code::CodeFingerprint::of_bytes("test.metadata-captures", b"other");
        let source = crate::MetadataCallableSource {
            graph,
            value: 1,
            environment: None,
            analysis: crate::CallableAnalysisKind::CheckedRevision,
        };
        let scopes = [
            CallableValueScope::Root,
            CallableValueScope::Value(0),
            CallableValueScope::Value(1),
        ]
        .into();
        let target = |graph, scope| crate::ParameterCallTarget::Graph {
            graph,
            parameter: etas_package_metadata::CallableValueParameter {
                projection: None,
                scope,
                position: 0,
            },
        };
        assert!(is_captured_parameter(
            target(graph, CallableValueScope::Root),
            source,
            &scopes
        ));
        assert!(is_captured_parameter(
            target(graph, CallableValueScope::Value(0)),
            source,
            &scopes
        ));
        assert!(!is_captured_parameter(
            target(graph, CallableValueScope::Value(1)),
            source,
            &scopes
        ));
        assert!(!is_captured_parameter(
            target(graph, CallableValueScope::Value(2)),
            source,
            &scopes
        ));
        assert!(!is_captured_parameter(
            target(other, CallableValueScope::Root),
            source,
            &scopes
        ));
    }
}
