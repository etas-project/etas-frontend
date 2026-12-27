use etas_code::{CallableId, descriptor::*};
use etas_effects::{ActionTraceDomain, Determinism, Effect, EffectRow};

use super::{DefinitionDescriptorProjector, ProjectedSignature, ProjectionError};

impl DefinitionDescriptorProjector<'_> {
    pub fn project_analysis(
        &mut self,
        callable: &CallableId,
        item: etas_hir::HirItemId,
        signature: ProjectedSignature,
    ) -> Result<CallableAnalysisInfo, ProjectionError> {
        let summary = self.checked.item_summary(item)?;
        let mut analysis = self
            .project_analysis_with_summary(callable, item, signature, summary)
            .map_err(|source| self.projection_error(callable, "analysis", source))?;
        analysis.suspension = self
            .checked
            .effects()?
            .and_then(|effects| {
                effects
                    .suspension
                    .get(&etas_effects::EffectUnit::Item(item))
            })
            .map(|summary| SuspensionInfo {
                may_suspend: summary.may_suspend,
                unknown: summary.unknown,
            });
        Ok(analysis)
    }

    pub(crate) fn project_analysis_with_summary(
        &mut self,
        callable: &CallableId,
        item: etas_hir::HirItemId,
        signature: ProjectedSignature,
        summary: Option<&etas_effects::EffectSummary>,
    ) -> Result<CallableAnalysisInfo, ProjectionError> {
        self.materialize_pending()
            .map_err(|source| self.projection_error(callable, "signature types", source))?;
        let Some(Some(TypeInfo::Function(header))) = self.types.get(signature.ty.0 as usize) else {
            return Err(ProjectionError::Invalid(
                "analysis requires a projected callable signature".into(),
            ));
        };
        let declared_bound = header.effects;
        let parameters = match self.checked.items.get(item) {
            Some(etas_hir::HirItem::Flow(flow)) => &flow.params,
            Some(etas_hir::HirItem::Tool(tool)) => &tool.params,
            Some(etas_hir::HirItem::Agent(agent)) => &agent.params,
            _ => {
                return Err(ProjectionError::Invalid(
                    "analysis requires a checked callable item".into(),
                ));
            }
        }
        .clone();
        if parameters.len() != header.parameters.len() {
            return Err(ProjectionError::Invalid(
                "analysis parameter identities differ from signature arity".into(),
            ));
        }
        let owner = match (callable.as_declaration(), callable.as_method()) {
            (Some(declaration), None) => GenericOwner::Declaration(declaration.clone()),
            (None, Some(method)) => GenericOwner::Method(method.clone()),
            _ => return Err(ProjectionError::Invalid("invalid callable identity".into())),
        };
        let scope = self
            .scopes
            .iter()
            .position(|scope| scope.owner == owner)
            .ok_or_else(|| {
                ProjectionError::Invalid("callable analysis has no checked generic scope".into())
            })?;
        let Some(summary) = summary else {
            return Ok(CallableAnalysisInfo {
                suspension: None,
                effects: EffectSummaryInfo {
                    declared_bound,
                    ..Default::default()
                },
                determinism: None,
                independent_determinism: None,
                trace: None,
                outcomes: None,
            });
        };
        // Uninstantiated dispatch and provider-returned callbacks cannot
        // advertise partial sets as solved analysis. The checked body retains
        // the symbolic dependency for specialization under its caller handler.
        let effects = self.checked.effects()?;
        let deferred_analysis = |target| {
            let parameter = match target {
                etas_effects::ParameterCallTarget::Native(parameter) => Some(parameter),
                etas_effects::ParameterCallTarget::Projection(id) => effects
                    .and_then(|effects| effects.parameter_projections.get(&id))
                    .map(|projection| projection.parameter),
                _ => None,
            };
            if parameter.is_some_and(|parameter| {
                self.checked.parameter_injections.contains(&parameter)
                    && !parameters.contains(&parameter)
            }) {
                return true;
            }
            matches!(
                target,
                etas_effects::ParameterCallTarget::SpecMethod { .. }
                    | etas_effects::ParameterCallTarget::MetadataSpecMethod { .. }
                    | etas_effects::ParameterCallTarget::AgentTools(_)
            )
        };
        if summary
            .action_trace
            .parameter_calls()
            .iter()
            .any(|call| deferred_analysis(call.target))
            || matches!(&summary.handler_requests, etas_effects::RequestInstantiationSummary::Available { parameters, .. }
                if parameters.iter().any(|request| deferred_analysis(request.target)))
        {
            return Ok(CallableAnalysisInfo {
                suspension: None,
                effects: EffectSummaryInfo {
                    declared_bound,
                    ..Default::default()
                },
                determinism: None,
                independent_determinism: None,
                trace: None,
                outcomes: None,
            });
        }
        let escaping = self.analysis_row(&summary.escaping_effects, scope)?;
        let requested = self.analysis_row(&summary.requested_actions, scope)?;
        let default_handled = self.analysis_row(&summary.default_actions, scope)?;
        let trace = self
            .analysis_trace(
                &summary.action_trace,
                callable,
                signature.ty,
                &parameters,
                scope,
                summary.exits.as_ref(),
            )
            .map_err(|source| self.projection_error(callable, "action trace", source))?;
        let outcomes = summary
            .exits
            .as_ref()
            .filter(|exits| self.can_project_parametric_outcomes(exits, signature.ty, &parameters))
            .map(|exits| self.project_outcomes(exits, callable, signature.ty, &parameters, scope))
            .transpose()
            .map_err(|source| self.projection_error(callable, "outcomes", source))?;
        Ok(CallableAnalysisInfo {
            suspension: None,
            effects: EffectSummaryInfo {
                declared_bound,
                escaping: Some(escaping),
                requested: Some(requested),
                default_handled: Some(default_handled),
            },
            determinism: (summary.independent_determinism.is_some()
                && !summary.action_trace.has_parameter_calls())
            .then_some(match summary.determinism {
                Determinism::Deterministic => DeterminismInfo::Deterministic,
                Determinism::RuntimeMediated => DeterminismInfo::RuntimeMediated,
                Determinism::NonDeterministic => DeterminismInfo::NonDeterministic,
            }),
            independent_determinism: summary.independent_determinism.map(|value| match value {
                Determinism::Deterministic => DeterminismInfo::Deterministic,
                Determinism::RuntimeMediated => DeterminismInfo::RuntimeMediated,
                Determinism::NonDeterministic => DeterminismInfo::NonDeterministic,
            }),
            trace: Some(trace),
            outcomes,
        })
    }

    pub(super) fn analysis_row(
        &mut self,
        row: &EffectRow,
        scope: usize,
    ) -> Result<EffectRowInfoRef, ProjectionError> {
        self.node()?;
        self.edge()?;
        let mut effects = Vec::new();
        let mut open = row.open;
        for effect in row.effects.iter() {
            if let Effect::Var(variable) = effect {
                if open.is_some_and(|open| open != *variable) {
                    return Err(ProjectionError::Invalid(
                        "one effect row contains distinct open variables".into(),
                    ));
                }
                open = Some(*variable);
            } else {
                effects.push(self.analysis_effect(effect, scope)?);
            }
        }
        let tail = open
            .map(|open| {
                let mut matching = self.scopes[scope]
                    .binders
                    .iter()
                    .filter(|(name, reference)| {
                        self.binders[reference.0 as usize].kind == GenericParameterKind::EffectRow
                            && etas_effects::effect_var_id_from_name(name) == open
                    });
                match (matching.next(), matching.next()) {
                    (Some((_, reference)), None) => Ok(*reference),
                    _ => Err(ProjectionError::Invalid(
                        "open summary row has no unique declared effect parameter".into(),
                    )),
                }
            })
            .transpose()?;
        let target = EffectRowInfoRef(self.rows.len() as u32);
        self.rows.push(Some(EffectRowInfo { effects, tail }));
        Ok(target)
    }

    pub(super) fn analysis_effect(
        &mut self,
        effect: &Effect,
        scope: usize,
    ) -> Result<EffectInfo, ProjectionError> {
        self.edge()?;
        let (tag, action, args) = match effect {
            Effect::Tag(tag) => (*tag, None, Vec::new()),
            Effect::Applied { tag, args } => (
                *tag,
                None,
                args.iter()
                    .map(|ty| etas_types::EffectArgRef::Type(*ty))
                    .collect(),
            ),
            Effect::Action(action) => (action.tag, Some(action), Vec::new()),
            Effect::AppliedAction(instance) => (
                instance.action.tag,
                Some(&instance.action),
                instance.args.clone(),
            ),
            Effect::Error(ty) => (
                self.checked
                    .effect_registry
                    .tag_by_core(etas_effects::CoreEffect::Error)
                    .ok_or_else(|| ProjectionError::MissingIdentity("core Error effect".into()))?,
                None,
                vec![etas_types::EffectArgRef::Type(*ty)],
            ),
            Effect::Var(_) => {
                return Err(ProjectionError::Invalid(
                    "row variable used as an action".into(),
                ));
            }
        };
        let owner = self.identities.effect_tag(tag)?.clone();
        let target = if let Some(action) = action {
            let action_name = self
                .checked
                .effect_registry
                .action_name(action.tag, action.action)
                .ok_or_else(|| {
                    ProjectionError::Invalid("checked action has no registry descriptor".into())
                })?;
            self.text(action_name)?;
            EffectTargetInfo::Action {
                effect: owner,
                name: action_name.into(),
            }
        } else {
            EffectTargetInfo::Effect(owner)
        };
        let arguments = args
            .iter()
            .map(|argument| self.project_static_arg(argument, scope))
            .collect::<Result<_, _>>()?;
        Ok(EffectInfo { target, arguments })
    }

    pub(super) fn analysis_trace(
        &mut self,
        trace: &ActionTraceDomain,
        callable: &CallableId,
        signature: TypeInfoRef,
        parameters: &[etas_hir::SymbolId],
        scope: usize,
        exits: Option<&etas_effects::CallableExitSummary>,
    ) -> Result<TraceInfoRef, ProjectionError> {
        let (root, fresh) = self.analysis_trace_reference(trace, signature)?;
        let mut work = if fresh { vec![(trace, root)] } else { vec![] };
        while let Some((trace, target)) = work.pop() {
            let node = match trace {
                ActionTraceDomain::Shared(body) => {
                    work.push((&body.body, target));
                    continue;
                }
                ActionTraceDomain::Recursive { id, body } => {
                    let body = if let Some(body) = body {
                        let (child, fresh) = self.analysis_trace_reference(body, signature)?;
                        if fresh {
                            work.push((body.as_ref(), child));
                        }
                        Some(child)
                    } else {
                        None
                    };
                    TraceInfo::Recursive { id: *id, body }
                }
                ActionTraceDomain::Empty => TraceInfo::Empty,
                ActionTraceDomain::DefaultHandler { body, .. } => {
                    work.push((body, target));
                    continue;
                }
                ActionTraceDomain::Event(event) => {
                    TraceInfo::Event(self.analysis_effect(&event.action, scope)?)
                }
                ActionTraceDomain::ParameterCall { target, span, .. } => {
                    self.edge()?;
                    let handlers = self.project_parameter_handler_scopes(
                        **target,
                        *span,
                        exits,
                        super::handler_scopes::TraceProjectionContext {
                            scope,
                            callable,
                            signature,
                            parameters,
                        },
                    )?;
                    TraceInfo::ParameterCall(parameter_call(
                        self.checked
                            .effects()?
                            .map(|effects| &effects.parameter_projections),
                        callable,
                        signature,
                        parameters,
                        **target,
                        self.parameter_arguments(signature, parameters, **target, *span, exits),
                        handlers,
                    )?)
                }
                ActionTraceDomain::TaskAwait { .. } => TraceInfo::Empty,
                ActionTraceDomain::TaskStart { .. } | ActionTraceDomain::Parallel(_) => {
                    TraceInfo::UnknownOrder(
                        self.analysis_row(&EffectRow::closed(trace.action_set()), scope)?,
                    )
                }
                ActionTraceDomain::Seq(parts) | ActionTraceDomain::Choice(parts) => {
                    self.ensure_edges(parts.len())?;
                    let mut children = Vec::with_capacity(parts.len());
                    for part in parts {
                        let (child, fresh) = self.analysis_trace_reference(part, signature)?;
                        children.push(child);
                        if fresh {
                            work.push((part, child));
                        }
                    }
                    if matches!(trace, ActionTraceDomain::Seq(_)) {
                        TraceInfo::Seq(children)
                    } else {
                        TraceInfo::Choice(children)
                    }
                }
                ActionTraceDomain::Repeat(inner) => {
                    let (child, fresh) = self.analysis_trace_reference(inner, signature)?;
                    if fresh {
                        work.push((inner, child));
                    }
                    TraceInfo::Repeat(child)
                }
                ActionTraceDomain::UnknownOrder(actions)
                | ActionTraceDomain::Widened { actions, .. } => {
                    let actions = self.analysis_row(&EffectRow::closed(actions.clone()), scope)?;
                    if let ActionTraceDomain::Widened {
                        parameter_calls, ..
                    } = trace
                    {
                        self.ensure_edges(parameter_calls.len())?;
                        let mut calls = Vec::with_capacity(parameter_calls.len());
                        for call in parameter_calls {
                            self.edge()?;
                            let handlers = self.project_parameter_handler_scopes(
                                call.target,
                                call.span,
                                exits,
                                super::handler_scopes::TraceProjectionContext {
                                    scope,
                                    callable,
                                    signature,
                                    parameters,
                                },
                            )?;
                            calls.push(parameter_call(
                                self.checked
                                    .effects()?
                                    .map(|effects| &effects.parameter_projections),
                                callable,
                                signature,
                                parameters,
                                call.target,
                                self.parameter_arguments(
                                    signature,
                                    parameters,
                                    call.target,
                                    call.span,
                                    exits,
                                ),
                                handlers,
                            )?);
                        }
                        TraceInfo::Widened {
                            actions,
                            parameter_calls: calls,
                        }
                    } else {
                        TraceInfo::UnknownOrder(actions)
                    }
                }
            };
            self.traces[target.0 as usize] = Some(node);
        }
        Ok(root)
    }

    fn analysis_trace_reference(
        &mut self,
        trace: &ActionTraceDomain,
        signature: TypeInfoRef,
    ) -> Result<(TraceInfoRef, bool), ProjectionError> {
        if self.epsilon_analysis.is_epsilon(trace) {
            let reference = match self.epsilon_trace {
                Some(reference) => reference,
                None => {
                    let reference = self.reserve_trace()?;
                    self.traces[reference.0 as usize] = Some(TraceInfo::Empty);
                    self.epsilon_trace = Some(reference);
                    reference
                }
            };
            return Ok((reference, false));
        }
        // Parameter calls also depend on the caller's exit/handler evidence.
        // Share closed action subgraphs within this exact signature context.
        // Structural identities also survive SDK decoding, which creates
        // distinct Arcs for references to the same immutable subgraph.
        let shared = match trace {
            ActionTraceDomain::Shared(body) if body.parameter_calls.is_empty() => {
                Some((signature, body.fingerprint))
            }
            _ => None,
        };
        if let Some(key) = shared
            && let Some(reference) = self.shared_traces.get(&key)
        {
            return Ok((*reference, false));
        }
        let reference = self.reserve_trace()?;
        if let Some(key) = shared {
            self.shared_traces.insert(key, reference);
        }
        Ok((reference, true))
    }

    fn parameter_arguments(
        &self,
        signature: TypeInfoRef,
        parameters: &[etas_hir::SymbolId],
        target: etas_effects::ParameterCallTarget,
        span: etas_core::Span,
        exits: Option<&etas_effects::CallableExitSummary>,
    ) -> Option<Vec<ParameterArgumentInfo>> {
        let arity = if let etas_effects::ParameterCallTarget::Projection(id) = target {
            let projection = self
                .checked
                .effects()
                .ok()
                .flatten()?
                .parameter_projections
                .get(&id)?;
            let etas_types::Type::Function(callback) =
                self.checked.type_store.get(projection.ty)?
            else {
                return None;
            };
            callback.input.len()
        } else {
            let position = parameters
                .iter()
                .position(|symbol| target == etas_effects::ParameterCallTarget::Native(*symbol))?;
            let Some(Some(TypeInfo::Function(owner))) = self.types.get(signature.0 as usize) else {
                return None;
            };
            let parameter = owner.parameters.get(position)?;
            let Some(Some(TypeInfo::Function(callback))) = self.types.get(parameter.ty.0 as usize)
            else {
                return None;
            };
            callback.parameters.len()
        };
        if arity == 0 {
            return Some(vec![]);
        }
        let mut matching = exits?
            .parameter_exits
            .iter()
            .filter(|exit| exit.target == target && exit.source.span() == span);
        let values = checked_argument_values(matching.next()?.arguments.as_deref()?)?;
        if values.len() != arity
            || matching.any(|exit| {
                exit.arguments
                    .as_deref()
                    .and_then(checked_argument_values)
                    .as_ref()
                    != Some(&values)
            })
        {
            return None;
        }
        Some(values)
    }

    pub(super) fn reserve_trace(&mut self) -> Result<TraceInfoRef, ProjectionError> {
        self.node()?;
        self.edge()?;
        let target = TraceInfoRef(self.traces.len() as u32);
        self.traces.push(None);
        Ok(target)
    }
}

pub(super) fn parameter_call(
    projections: Option<
        &std::collections::BTreeMap<
            etas_code::CodeFingerprint,
            etas_effects::facts::NativeParameterProjection,
        >,
    >,
    callable: &CallableId,
    signature: TypeInfoRef,
    parameters: &[etas_hir::SymbolId],
    target: etas_effects::ParameterCallTarget,
    arguments: Option<Vec<ParameterArgumentInfo>>,
    handlers: Option<Vec<ParameterHandlerScopeInfo>>,
) -> Result<ParameterCallInfo, ProjectionError> {
    let (target, projection) = match target {
        etas_effects::ParameterCallTarget::Projection(id) => {
            let projection = projections
                .and_then(|projections| projections.get(&id))
                .ok_or_else(|| {
                    ProjectionError::Invalid(
                        "trace projection has no checked parameter path".into(),
                    )
                })?;
            (
                etas_effects::ParameterCallTarget::Native(projection.parameter),
                projection.path.clone(),
            )
        }
        target => (target, Vec::new()),
    };
    let mut positions = parameters
        .iter()
        .enumerate()
        .filter(|(_, parameter)| target == etas_effects::ParameterCallTarget::Native(**parameter));
    match (positions.next(), positions.next()) {
        (Some((position, _)), None) => Ok(ParameterCallInfo {
            projection,
            callable: callable.clone(),
            signature,
            position: position as u32,
            arguments,
            handlers,
        }),
        _ => Err(ProjectionError::Invalid(
            "trace parameter call has no unique signature parameter".into(),
        )),
    }
}

pub(super) fn checked_argument_values(
    arguments: &[etas_effects::ParameterExitArgument],
) -> Option<Vec<ParameterArgumentInfo>> {
    arguments
        .iter()
        .map(|argument| {
            if argument.name.is_some() {
                return None;
            }
            match argument.value.as_ref()? {
                etas_effects::ParameterArgumentValue::Bool(value) => {
                    Some(ParameterArgumentInfo::Bool(*value))
                }
                etas_effects::ParameterArgumentValue::Integer {
                    negative,
                    magnitude,
                } => Some(ParameterArgumentInfo::Integer {
                    negative: *negative,
                    magnitude: *magnitude,
                }),
                etas_effects::ParameterArgumentValue::Input { position } => {
                    Some(ParameterArgumentInfo::Input {
                        position: *position,
                    })
                }
            }
        })
        .collect()
}
