use std::collections::BTreeSet;

use etas_code::descriptor::ValueProjectionStep as Step;
use etas_hir::{HirAnnotationArg, HirHandlerArmId, HirItem, HirPatId, SymbolId};

use super::{engine::EffectSemantics, shared::*};

pub(super) enum ModelToolSource {
    Item(HirItemId),
    External(Vec<String>),
}

impl EffectSemantics<'_> {
    pub(super) fn model_text_events(&self, span: Span) -> Option<(Effect, EffectSummary)> {
        let (action, signature) = self
            .registry
            .model_text_delta(self.std_registry, &self.types.store)?;
        let effect = Effect::Action(action);
        let mut event = EffectSummary::local();
        event.record_requested_action(effect.clone());
        event.record_default_handled_action(effect.clone());
        // The default delta handler produces no further effects. Export its
        // empty row along with the action so SDK consumers can restore it.
        event
            .record_default_handler_effects(effect.clone(), EffectRow::empty())
            .ok()?;
        event.handler_requests =
            crate::RequestInstantiationSummary::action(effect.clone(), vec![], signature);
        event.record_action_trace_event(effect.clone(), span, crate::ActionEventSource::Perform);
        Some((effect, event.repeated()))
    }

    fn inference_decoder_path() -> [Step; 2] {
        [Step::Field("decoder".into()), Step::Field("decode".into())]
    }

    fn inference_decoder_contract(
        &self,
        arm: HirHandlerArmId,
    ) -> Option<(HirPatId, etas_types::TypeId)> {
        if !self.hir.source_standard_types {
            return None;
        }
        let syntax = self.hir.handler_arms.get(arm)?;
        let Effect::Action(action) = self.effect_from_action_ref(&syntax.action)? else {
            return None;
        };
        let registered = self.registry.compiler_action(
            self.std_registry,
            etas_std::CompilerActionRole::AgentInference,
        )?;
        if action.tag != registered.owner || action.action != registered.id {
            return None;
        }
        let schema = *self.types.facts.handler_actions.get(&arm)?.params.get(1)?;
        let function = self
            .project_value(schema, &Self::inference_decoder_path())
            .ok()??;
        let etas_types::Type::Function(function) = self.types.store.get(function)? else {
            return None;
        };
        Some((*syntax.patterns.get(1)?, function.output))
    }

    pub(super) fn bind_inference_decoder(&self, arm: HirHandlerArmId, state: &mut EffectState) {
        let Some((schema, _)) = self.inference_decoder_contract(arm) else {
            return;
        };
        let Ok(bindings) = self.pattern_projection_bindings(schema) else {
            return;
        };
        let decoder = Self::inference_decoder_path();
        let origin = LatentSource::DerivedResponseDecoder(arm);
        for (symbol, path) in bindings {
            let Some(projection) = decoder.strip_prefix(path.as_slice()) else {
                continue;
            };
            if projection.is_empty() {
                state
                    .local_latent_values
                    .record_symbol_sources(symbol, [origin]);
            } else {
                state
                    .local_latent_values
                    .symbol_projections
                    .entry((symbol, projection.to_vec()))
                    .or_default()
                    .insert(origin);
            }
        }
    }

    pub(super) fn inference_decoder_summary(&self, arm: HirHandlerArmId) -> Option<EffectSummary> {
        let (_, ty) = self.inference_decoder_contract(arm)?;
        Some(EffectSummary {
            exits: Some(crate::CallableExitSummary {
                exits: vec![crate::ExitTraceFact {
                    outcome: crate::CallableOutcome::Returned {
                        ty,
                        observation: crate::ReturnObservation::Any,
                    },
                    trace: ActionTraceDomain::Empty,
                }],
                ..Default::default()
            }),
            ..EffectSummary::local()
        })
    }

    fn tool_invocation_context(
        &self,
        expr: HirExprId,
    ) -> Result<Option<etas_types::TypeId>, String> {
        let Some(fact) = self
            .types
            .facts
            .std_intrinsic_calls
            .get(&expr)
            .filter(|fact| fact.intrinsic == etas_std::intrinsic::runtime::TOOL_INVOKE)
        else {
            return Ok(None);
        };
        let Some(etas_types::Type::Applied { args, .. }) =
            self.types.store.get(fact.signature.output)
        else {
            return Err("tool invocation has no checked ToolResult<C> type".into());
        };
        match args.as_slice() {
            [context] => Ok(Some(*context)),
            _ => Err("tool invocation has no single checked agent context".into()),
        }
    }

    pub(super) fn agent_context_parameter(
        &self,
        ty: etas_types::TypeId,
        owner: Option<HirItemId>,
    ) -> Option<&etas_types::CallableGenericParam> {
        let signature = self.types.facts.item_signatures.get(&owner?)?;
        let signature = match signature {
            etas_types::ItemSignature::Flow(signature)
            | etas_types::ItemSignature::Tool(signature) => signature,
            etas_types::ItemSignature::Agent(agent) => agent.callable()?,
            etas_types::ItemSignature::TopLevelLet(_) => return None,
        };
        signature.generic_params.iter().find(|param| {
            param.subject == ty && param.kind == etas_types::CallableGenericParamKind::Type
        })
    }

    pub(super) fn tool_invocation_agent(
        &self,
        expr: HirExprId,
    ) -> Result<Option<(HirItemId, HirItemId)>, String> {
        let Some(context) = self.tool_invocation_context(expr)? else {
            return Ok(None);
        };
        let Some(etas_types::Type::AgentContext(etas_types::AgentContextRef::Source(method))) =
            self.types.store.get(context)
        else {
            return Ok(None);
        };
        self.types
            .facts
            .agent_methods
            .get(method)
            .map(|method| Some((method.agent, method.body)))
            .ok_or_else(|| "tool invocation context has no checked method".into())
    }

    pub(super) fn agent_tool_summary(
        &self,
        context: etas_types::TypeId,
        span: Span,
    ) -> Result<EffectSummary, String> {
        let Some(etas_types::Type::AgentContext(context)) = self.types.store.get(context) else {
            return Err("tool invocation requires a checked agent context".into());
        };
        let method = match context {
            etas_types::AgentContextRef::Source(method) => method,
            etas_types::AgentContextRef::Portable(method) => {
                return self.portable_agent_tool_summary(method, span);
            }
        };
        let method = self
            .types
            .facts
            .agent_methods
            .get(method)
            .ok_or("tool invocation context has no checked method")?;
        self.agent_tool_choices(method.agent, method.body, span)
    }

    fn portable_agent_tool_summary(
        &self,
        method: &etas_code::MethodId,
        span: Span,
    ) -> Result<EffectSummary, String> {
        use etas_types::facts::reflection::ExternalAgentReflectionFact;
        let header = self
            .types
            .facts
            .external_agent_reflections
            .values()
            .find_map(|fact| {
                let ExternalAgentReflectionFact::Available { header, .. } = fact else {
                    return None;
                };
                (header.identity == *method.implementation().subject()
                    && header.method_info.as_ref().is_some_and(|methods| {
                        methods
                            .iter()
                            .any(|entry| entry.callable.as_method() == Some(method))
                    }))
                .then_some(header)
            })
            .ok_or("portable agent context has no checked method/tool surface")?;
        let mut choices = EffectSummary::local();
        for tool in &header.tools {
            let callable = etas_code::CallableId::declaration(tool.clone())
                .map_err(|error| error.to_string())?;
            let metadata = self
                .external_metadata_for_callable(&callable)
                .ok_or("exposed external tool has no canonical effect summary")?;
            let mut summary = self.external_tool_binding_summary(tool, span)?;
            let body = self
                .external_summary_from_metadata(metadata, span)
                .ok_or("exposed external tool effect summary is incomplete")?;
            summary.seq_assign(&body);
            choices.join_branch(&summary);
        }
        Ok(choices)
    }

    fn external_tool_binding_summary(
        &self,
        tool: &etas_code::DefinitionKey,
        span: Span,
    ) -> Result<EffectSummary, String> {
        let mut bindings = self.external_defaults.iter().filter(|default| default.reference.injected
            && matches!(&default.reference.owner, etas_code::descriptor::ParameterDefaultOwner::Declaration(owner) if owner == tool))
            .collect::<Vec<_>>();
        bindings.sort_by_key(|default| default.reference.parameter);
        let mut summary = EffectSummary::local();
        for default in bindings {
            let binding = default
                .binding
                .as_ref()
                .and_then(|binding| self.external_summary_from_metadata(binding, span))
                .ok_or("exposed tool has no checked omitted-parameter behavior")?;
            summary.seq_assign(&binding);
        }
        Ok(summary)
    }

    pub(super) fn tool_invocation_summary(
        &self,
        expr: HirExprId,
        span: Span,
        state: &EffectState,
    ) -> Result<EffectSummary, String> {
        let context = self
            .tool_invocation_context(expr)?
            .ok_or("call is not a checked tool invocation")?;
        if let Some(param) = self.agent_context_parameter(context, state.owner) {
            let target = crate::ParameterCallTarget::AgentTools(context);
            let mut summary = EffectSummary::local();
            summary.action_trace = ActionTraceDomain::ParameterCall {
                target,
                parameter: param.name.clone(),
                span,
            };
            summary.handler_requests =
                crate::RequestInstantiationSummary::parameter(target, param.name.clone(), span);
            return Ok(summary);
        }
        self.agent_tool_summary(context, span)
    }

    pub(super) fn bind_agent_tool_arguments(
        &self,
        summary: &EffectSummary,
        bindings: &mut super::specialize::TraceArgumentBindings,
        state: &EffectState,
    ) -> Result<(), super::specialize::EffectSpecializationError> {
        let mut calls = summary.action_trace.parameter_calls();
        if let crate::RequestInstantiationSummary::Available { parameters, .. } =
            &summary.handler_requests
        {
            calls.extend(parameters.iter().map(|parameter| {
                crate::infer::domain::ParameterCallRef {
                    target: parameter.target,
                    parameter: parameter.parameter.clone(),
                    span: parameter.span,
                }
            }));
        }
        for call in calls {
            let crate::ParameterCallTarget::AgentTools(context) = call.target else {
                continue;
            };
            if matches!(
                self.types.store.get(context),
                Some(etas_types::Type::AgentContext(_))
            ) {
                bindings.insert(
                    call.target,
                    super::specialize::TraceArgumentBinding::AgentTools(context),
                );
            } else if self.agent_context_parameter(context, state.owner).is_none() {
                return Err(
                    super::specialize::EffectSpecializationError::MissingTypeBinding {
                        param: call.parameter,
                    },
                );
            }
        }
        Ok(())
    }

    fn agent_tool_choices(
        &self,
        agent: HirItemId,
        method: HirItemId,
        span: Span,
    ) -> Result<EffectSummary, String> {
        let mut choices = EffectSummary::local();
        for tool in self
            .agent_model_tools(agent, method)
            .ok_or("agent tool surface is missing checked facts")?
        {
            let tool = match tool {
                ModelToolSource::Item(item) => {
                    let mut binding = EffectSummary::local();
                    if let Some(HirItem::Tool(tool)) = self.hir.items.get(item) {
                        for parameter in &tool.params {
                            if !self.hir.parameter_injections.contains(parameter) {
                                continue;
                            }
                            let unit = EffectUnit::ParameterDefault {
                                owner: item,
                                parameter: *parameter,
                                expr: self.hir.parameter_defaults[parameter],
                            };
                            if let Some(summary) = self.unit_summary(&unit) {
                                binding.seq_assign(summary);
                            }
                        }
                    }
                    let body = self
                        .latent_source_summary(
                            super::shared::LatentSource::Unit(EffectUnit::Item(item)),
                            span,
                        )
                        .map_err(|error| error.to_string())?;
                    binding.seq_assign(&body);
                    binding
                }
                ModelToolSource::External(path) => {
                    let metadata = self
                        .external_summaries
                        .iter()
                        .find(|metadata| {
                            super::engine::external_summary_matches_path(metadata, &path)
                        })
                        .ok_or("exposed external tool has no checked effect summary")?;
                    let mut binding = match metadata
                        .callable_contract
                        .as_ref()
                        .and_then(|contract| contract.header.id.as_declaration())
                    {
                        Some(tool) => self.external_tool_binding_summary(tool, span)?,
                        None => EffectSummary::local(),
                    };
                    let body = self
                        .external_summary_from_metadata(metadata, span)
                        .ok_or("exposed external tool has no checked effect summary")?;
                    binding.seq_assign(&body);
                    binding
                }
            };
            choices.join_branch(&tool);
        }
        Ok(choices)
    }
    pub(super) fn agent_model_tools(
        &self,
        agent: HirItemId,
        method: HirItemId,
    ) -> Option<Vec<ModelToolSource>> {
        let mut tools = Vec::new();
        let mut symbols = BTreeSet::new();
        if let Some(annotation) = self.hir.agent_tools_annotation(agent, method) {
            for arg in &annotation.args {
                let value = match arg {
                    HirAnnotationArg::Positional { value, .. } => *value,
                    HirAnnotationArg::Named { name, value, .. }
                        if name == "tools" || name == "items" =>
                    {
                        *value
                    }
                    HirAnnotationArg::Named { name, .. } if name == "choice" || name == "mode" => {
                        continue;
                    }
                    _ => return None,
                };
                let entries = match self.hir.exprs.get(value)? {
                    HirExpr::Array { elems, .. } | HirExpr::List { elems, .. } => elems.as_slice(),
                    _ => std::slice::from_ref(&value),
                };
                for entry in entries {
                    let symbol = self.callee_symbol(*entry)?;
                    if symbols.insert(symbol) {
                        tools.push(self.model_tool_source(symbol)?);
                    }
                }
            }
        }
        Some(tools)
    }

    fn model_tool_source(&self, symbol: SymbolId) -> Option<ModelToolSource> {
        let binding = self.hir.symbols.get(symbol)?;
        match &binding.def {
            SymbolDef::Item { item }
                if matches!(self.hir.items.get(*item), Some(HirItem::Tool(_))) =>
            {
                Some(ModelToolSource::Item(*item))
            }
            SymbolDef::ImportAlias { path, .. }
                if matches!(
                    self.types.facts.symbol_types.get(&symbol),
                    Some(etas_types::SymbolTypeFact::Tool { .. })
                ) =>
            {
                Some(ModelToolSource::External(path.clone()))
            }
            _ => None,
        }
    }

    pub(crate) fn agent_infer_summary(
        &self,
        expr: HirExprId,
        fact: &etas_types::facts::inference::CheckedAgentInferenceFact,
        action: &ResolvedActionRef,
        span: Span,
    ) -> Option<(Effect, EffectSummary)> {
        let method = self.types.facts.agent_methods.get(&fact.method)?;
        if method.agent != fact.agent || method.body != fact.owner {
            return None;
        }
        let Effect::Action(action) = self.effect_from_action_ref(action)? else {
            return None;
        };
        let controller = self.types.facts.agent_controllers.get(&expr)?;
        let mut summary = EffectSummary::local();
        let effect = Effect::AppliedAction(ActionInstanceRef {
            action: action.clone(),
            args: vec![
                EffectArgRef::Type(controller.context),
                EffectArgRef::Type(fact.output),
            ],
        });
        summary.record_requested_action(effect.clone());
        let infer = self
            .types
            .facts
            .action_signatures
            .get(&fact.action_symbol)?;
        let [context, output] = infer.generic_params.as_slice() else {
            return None;
        };
        let [prompt, _] = infer.params.as_slice() else {
            return None;
        };
        summary.handler_requests = crate::RequestInstantiationSummary::action(
            effect.clone(),
            vec![
                (context.name.clone(), controller.context),
                (output.name.clone(), fact.output),
            ],
            etas_types::ActionRequestSignature {
                params: vec![*prompt, fact.schema],
                output: fact.output,
            },
        );
        summary.record_default_handled_action(effect.clone());
        summary.record_action_trace_event(effect.clone(), span, crate::ActionEventSource::Perform);
        let tool_choices = self.agent_tool_choices(fact.agent, fact.owner, span).ok()?;
        let signature = self
            .registry
            .compiler_action(self.std_registry, etas_std::CompilerActionRole::AgentStep)?;
        let step = Effect::AppliedAction(ActionInstanceRef {
            action: crate::ActionRef {
                tag: signature.owner,
                action: signature.id,
            },
            args: vec![
                EffectArgRef::Type(controller.context),
                EffectArgRef::Type(fact.output),
            ],
        });
        let mut iteration = EffectSummary::local();
        if let Some(reason) = self
            .registry
            .runtime_requirement_reason_for_action_ref(&action)
        {
            iteration.require_runtime(reason);
        }
        iteration.record_requested_action(step.clone());
        iteration.record_default_handled_action(step.clone());
        iteration
            .record_default_handler_effects(step.clone(), EffectRow::empty())
            .ok()?;
        iteration.record_action_trace_event(step.clone(), span, crate::ActionEventSource::Perform);
        if let Some((_, events)) = self.model_text_events(span) {
            iteration.record_default_behavior(step, &events).ok()?;
        }
        iteration.seq_assign(&tool_choices);
        summary
            .record_default_behavior(effect.clone(), &iteration.repeated())
            .ok()?;
        Some((effect, summary))
    }
}
