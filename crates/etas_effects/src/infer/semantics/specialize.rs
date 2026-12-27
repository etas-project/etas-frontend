use super::engine::EffectSemantics;
use super::shared::*;
use crate::ParameterCallTarget;
use std::collections::BTreeMap;

mod completion;
mod handler_scopes;
mod parameter_calls;
mod summary_mapper;
mod trace;
pub(crate) use parameter_calls::{TraceArgumentBinding, TraceArgumentBindings};
pub(crate) use trace::{ParameterCallSubstitution, substitute_parameter_calls};

#[derive(Debug)]
pub(crate) enum EffectSpecializationError {
    Interrupted(etas_utils::PipelineInterruption),
    StaticString(etas_hir_analysis::static_string::StaticStringEvaluationError),
    MemoryProvenance(String),
    InvalidActionSignature(crate::ActionRef),
    InvalidDefaultHandlerAction,
    UnsupportedResidualSubstitution,
    ResidualSubstitution(etas_code::residual::identity::ResidualSubstitutionError),
    ResidualIdentity(crate::ResidualIdentityError),
    InvalidCallableReturnSources,
    InvalidCallableParameterInterface,
    InvalidCallableEnvironment { reason: String },
    Type(etas_types::TypeSubstitutionError),
    MissingTypeBinding { param: String },
    MissingEffectRowBinding { param: String },
    MissingLatentEffectBinding { param: String },
    IncompatibleLatentEffectBindings { param: String },
}

impl std::fmt::Display for EffectSpecializationError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Interrupted(error) => f.write_str(&error.reason),
            Self::InvalidCallableEnvironment { reason } => write!(f, "invalid callable environment: {reason}"),
            Self::StaticString(error) => error.fmt(f),
            Self::MemoryProvenance(error) => f.write_str(error),
            Self::InvalidActionSignature(action) => write!(
                f,
                "action specialization requires a matching checked selector signature for {action:?}"
            ),
            Self::Type(error) => error.fmt(f),
            Self::InvalidDefaultHandlerAction => f.write_str(
                "default handler specialization must preserve one closed checked action",
            ),
            Self::UnsupportedResidualSubstitution => f.write_str("checked residual substitutions are not available"),
            Self::ResidualSubstitution(error) => write!(f, "invalid checked residual substitution: {error:?}"),
            Self::ResidualIdentity(reason) => write!(f, "checked residual argument identity is unavailable: {reason}"),
            Self::InvalidCallableReturnSources => f.write_str(
                "returned callable sources require a matching checked callee parameter interface",
            ),
            Self::InvalidCallableParameterInterface => f.write_str(
                "callback effect specialization requires a matching checked callable parameter interface",
            ),
            Self::MissingTypeBinding { param } => {
                write!(f, "checked generic instantiation is missing `{param}`")
            }
            Self::MissingEffectRowBinding { param } => {
                write!(
                    f,
                    "checked generic instantiation is missing `effect {param}`"
                )
            }
            Self::MissingLatentEffectBinding { param } => write!(
                f,
                "checked latent flow summary is missing for parameter `{param}`"
            ),
            Self::IncompatibleLatentEffectBindings { param } => write!(
                f,
                "latent flow sources do not agree on the row bound to `effect {param}`"
            ),
        }
    }
}

impl std::error::Error for EffectSpecializationError {}

impl From<etas_hir_analysis::static_string::StaticStringEvaluationError>
    for EffectSpecializationError
{
    fn from(error: etas_hir_analysis::static_string::StaticStringEvaluationError) -> Self {
        Self::StaticString(error)
    }
}

impl From<etas_types::TypeSubstitutionError> for EffectSpecializationError {
    fn from(error: etas_types::TypeSubstitutionError) -> Self {
        Self::Type(error)
    }
}

#[derive(Default)]
pub(crate) struct CheckedGenericBindings {
    pub(crate) types: Vec<(String, TypeId)>,
    pub(crate) effect_rows: Vec<(String, etas_types::EffectRowRef)>,
    pub(crate) deferred_effect_rows: Vec<etas_types::DeferredEffectRowObligation>,
}

impl EffectSemantics<'_> {
    pub(crate) fn solve_deferred_effect_row_obligations(
        &self,
        state: &EffectState,
        obligations: &[etas_types::DeferredEffectRowObligation],
        existing: &BTreeMap<String, EffectRow>,
    ) -> Result<BTreeMap<String, EffectRow>, EffectSpecializationError> {
        self.solve_value_rows(
            state,
            obligations,
            existing,
            &mut std::collections::HashSet::new(),
        )
    }

    fn solve_value_rows(
        &self,
        state: &EffectState,
        obligations: &[etas_types::DeferredEffectRowObligation],
        existing: &BTreeMap<String, EffectRow>,
        visiting: &mut std::collections::HashSet<HirExprId>,
    ) -> Result<BTreeMap<String, EffectRow>, EffectSpecializationError> {
        let mut equations = BTreeMap::<String, Vec<(EffectRow, EffectRow)>>::new();
        for obligation in obligations {
            let source_summary =
                self.value_summary(state, obligation.source, &obligation.param, visiting)?;
            equations
                .entry(obligation.param.clone())
                .or_default()
                .push((
                    self.row_from_type_ref(&obligation.fixed),
                    source_summary.escaping_effects,
                ));
            equations
                .entry(obligation.param.clone())
                .or_default()
                .extend(obligation.concrete.iter().map(|equation| {
                    (
                        self.row_from_type_ref(&equation.fixed),
                        self.row_from_type_ref(&equation.actual),
                    )
                }));
        }
        let mut solved = BTreeMap::new();
        for (param, equations) in equations {
            let incompatible = || EffectSpecializationError::IncompatibleLatentEffectBindings {
                param: param.clone(),
            };
            let known = existing.get(&param);
            let mut result = known.cloned().unwrap_or_else(|| EffectRow {
                effects: crate::EffectSet::new(),
                open: equations.first().and_then(|(_, actual)| actual.open),
            });
            for (fixed, actual) in &equations {
                if fixed.open.is_some() || actual.open != result.open {
                    return Err(incompatible());
                }
                for effect in actual.effects.iter() {
                    if known.is_none() && !fixed.effects.contains(effect) {
                        result.effects.insert(effect.clone());
                    }
                }
            }
            for (fixed, actual) in &equations {
                let mut combined = fixed.clone();
                combined.union_assign(&result);
                // Callback rows are upper bounds. A callback need not perform
                // every fixed effect (a pure job is valid for Error<X>, E),
                // and different jobs may use different subsets of inferred E.
                if actual
                    .effects
                    .iter()
                    .any(|effect| !combined.effects.contains(effect))
                {
                    return Err(incompatible());
                }
            }
            solved.insert(param, result);
        }
        Ok(solved)
    }

    pub(crate) fn latent_summary_for_expr(
        &self,
        state: &EffectState,
        expr: HirExprId,
        param: &str,
    ) -> Result<EffectSummary, EffectSpecializationError> {
        self.value_summary(state, expr, param, &mut std::collections::HashSet::new())
    }

    fn value_summary(
        &self,
        state: &EffectState,
        expr: HirExprId,
        param: &str,
        visiting: &mut std::collections::HashSet<HirExprId>,
    ) -> Result<EffectSummary, EffectSpecializationError> {
        if let Some(summary) = self.value_effect_summary(state, expr, visiting)? {
            return Ok(summary);
        }
        let Some(sources) = self.latent_sources_for_expr(state, expr) else {
            return Err(EffectSpecializationError::MissingLatentEffectBinding {
                param: param.to_owned(),
            });
        };
        let span = self
            .hir
            .exprs
            .get(expr)
            .ok_or_else(|| EffectSpecializationError::MissingLatentEffectBinding {
                param: param.to_owned(),
            })?
            .span(&self.hir.blocks);
        self.latent_summary_for_origins(sources, span, param)
    }

    fn value_effect_summary(
        &self,
        state: &EffectState,
        expr: HirExprId,
        visiting: &mut std::collections::HashSet<HirExprId>,
    ) -> Result<Option<EffectSummary>, EffectSpecializationError> {
        let Some((origin, value_row)) =
            self.checked_value_row(expr, &mut std::collections::HashSet::new())
        else {
            return Ok(None);
        };
        let checked = self.call_generic_bindings(origin);
        let existing = checked
            .effect_rows
            .iter()
            .map(|(name, row)| (name.clone(), self.row_from_type_ref(row)))
            .collect::<BTreeMap<_, _>>();
        // Alias cycles and calls whose value depends on its own unsolved
        // row cannot supply evidence. Independent uses may share an origin.
        if !visiting.insert(origin) {
            return Err(EffectSpecializationError::InvalidCallableEnvironment {
                reason: "cyclic deferred effect-row binding".into(),
            });
        }
        let solved =
            self.solve_value_rows(state, &checked.deferred_effect_rows, &existing, visiting)?;
        visiting.remove(&origin);
        let mut effects = self.row_from_type_ref(value_row);
        if let Some(open) = effects.open
            && let Some(binding) = solved
                .iter()
                .chain(existing.iter())
                .find(|(name, _)| crate::effect_var_id_from_name(name) == open)
                .map(|(_, row)| row)
        {
            effects.effects.union_assign(&binding.effects);
            effects.open = binding.open;
        }
        let mut summary = EffectSummary::local();
        summary.escaping_effects = effects;
        Ok(Some(summary))
    }

    fn checked_value_row(
        &self,
        expr: HirExprId,
        visited: &mut std::collections::HashSet<HirExprId>,
    ) -> Option<(HirExprId, &etas_types::EffectRowRef)> {
        if !visited.insert(expr) {
            return None;
        }
        // Follow local values to the call whose checked row arguments produced
        // this value. Forwarding flows have no task_owners entry themselves.
        if let etas_hir::HirExpr::Path(path) = self.hir.exprs.get(expr)?
            && let etas_hir::ResolveResult::Resolved(symbol) = path.resolution
        {
            // A mutable nominal receiver may no longer denote its initializer.
            // Only its own checked, closed row can justify specialization.
            if let Some(etas_types::SymbolTypeFact::Local { ty, mutable: true }) =
                self.types.facts.symbol_types.get(&symbol)
                && etas_types::source_execution::task(
                    &self.types.store,
                    &self.types.facts.known_std_types,
                    *ty,
                )
                .is_none()
            {
                return etas_types::pipeline::finalize::task_rows::value_row(
                    &self.types.store,
                    &self.types.facts,
                    *ty,
                )
                .filter(|row| row.tail.is_none())
                .map(|row| (expr, row));
            }
            let initializer = match &self.hir.symbols.get(symbol)?.def {
                etas_hir::SymbolDef::Local { initializer, .. }
                | etas_hir::SymbolDef::PatternBinding { initializer, .. } => *initializer,
                etas_hir::SymbolDef::TopLevelLet { initializer, .. } => Some(*initializer),
                _ => None,
            };
            if let Some(initializer) = initializer {
                return self.checked_value_row(initializer, visited);
            }
        }
        if let Some(task) = self.types.facts.task_owners.get(&expr) {
            return Some((expr, &task.effects));
        }
        let ty = self.types.facts.expr_types.get(&expr)?;
        etas_types::pipeline::finalize::task_rows::value_row(
            &self.types.store,
            &self.types.facts,
            *ty,
        )
        .map(|row| (expr, row))
    }

    pub(crate) fn latent_summary_for_origins(
        &self,
        sources: impl IntoIterator<Item = LatentSource>,
        span: Span,
        param: &str,
    ) -> Result<EffectSummary, EffectSpecializationError> {
        let mut source_summary: Option<EffectSummary> = None;
        for source in sources {
            let summary = self.latent_source_summary(source, span)?;
            match &mut source_summary {
                Some(combined) => {
                    combined.join_branch(&summary);
                }
                None => source_summary = Some(summary),
            }
        }
        source_summary.ok_or_else(|| EffectSpecializationError::MissingLatentEffectBinding {
            param: param.to_owned(),
        })
    }

    pub(crate) fn specialize_summary_for_call(
        &self,
        callee: EffectUnit,
        site: &CallSite<EffectUnit>,
        state: &EffectState,
        summary: &EffectSummary,
        environment: Option<crate::facts::CallableEnvironmentId>,
    ) -> Result<EffectSummary, EffectSpecializationError> {
        let Some(params) = self.invocation_params(callee, environment)? else {
            return Ok(summary.clone());
        };
        if !matches!(
            self.hir.exprs.get(site.call),
            Some(
                HirExpr::Call { .. } | HirExpr::MethodCall { .. } | HirExpr::SpecMethodCall { .. }
            )
        ) {
            return Ok(summary.clone());
        }
        let arity = if let EffectUnit::ParameterDefault { parameter, .. } = callee {
            self.hir
                .parameter_list(parameter)
                .map_or(params.len(), <[_]>::len)
        } else {
            params.len()
        };
        let mut args = self.call_arguments(site, arity)?;
        if matches!(callee, EffectUnit::ParameterDefault { .. }) {
            args.truncate(params.len());
        }
        let mut bindings = Vec::new();
        let mut trace_bindings = environment
            .map(|id| self.native_environment_bindings(id))
            .transpose()?
            .unwrap_or_default();
        if args.len() != params.len() {
            return Err(EffectSpecializationError::InvalidCallableParameterInterface);
        }
        for (index, param) in params.iter().enumerate() {
            let arg = *args
                .get(index)
                .ok_or(EffectSpecializationError::InvalidCallableParameterInterface)?;
            let symbol = self
                .hir
                .symbols
                .get(*param)
                .ok_or(EffectSpecializationError::InvalidCallableParameterInterface)?;
            bindings.push((symbol.name.to_string(), arg));
            trace_bindings.insert(
                ParameterCallTarget::Native(*param),
                TraceArgumentBinding::Expression(arg),
            );
        }
        let (mut type_bindings, mut effect_row_bindings) =
            self.checked_call_generic_values(site.call, state)?;
        let mut type_parameters = self
            .types
            .facts
            .checked_method_calls
            .get(&site.call)
            .into_iter()
            .flat_map(|fact| fact.owner_bindings.iter().copied())
            .collect::<std::collections::HashMap<_, _>>();
        if let EffectUnit::ParameterDefault { parameter, .. } = callee {
            self.bind_parameter_default_generics(
                site.call,
                Some(parameter),
                &mut type_bindings,
                &mut type_parameters,
            )?;
        }
        if let Some(environment) = environment {
            let snapshot = self.shared_callable_environment(environment)?;
            let owner = callee
                .owner()
                .ok_or(EffectSpecializationError::InvalidCallableReturnSources)?;
            let (types, rows) = self.native_environment_generics(owner, &snapshot.generics)?;
            type_parameters
                .extend(self.native_environment_type_parameters(owner, &snapshot.generics)?);
            type_bindings.extend(types);
            effect_row_bindings.extend(rows);
        }
        self.bind_spec_method_arguments(
            summary,
            &mut trace_bindings,
            || self.callable_environment_site(site.call),
            state,
            super::callable_generics::ScopedGenericArguments {
                types: &type_bindings,
                parameters: Some(&type_parameters),
                rows: &effect_row_bindings,
            },
            &mut BTreeSet::new(),
            false,
        )?;
        self.require_effect_type_bindings(callee, summary, &type_bindings)?;
        self.require_effect_row_bindings(callee, summary, &effect_row_bindings)?;
        if bindings.is_empty()
            && trace_bindings.is_empty()
            && type_bindings.is_empty()
            && type_parameters.is_empty()
            && effect_row_bindings.is_empty()
        {
            return Ok(summary.clone());
        }

        let residual_bindings = if !summary.residual_checks.is_empty()
            && (!type_bindings.is_empty()
                || !type_parameters.is_empty()
                || !effect_row_bindings.is_empty())
        {
            let EffectUnit::Item(owner) = callee else {
                return Err(EffectSpecializationError::UnsupportedResidualSubstitution);
            };
            let values = self.native_creation_generics(owner, site.call, state, environment)?;
            Some(self.native_residual_bindings(
                owner,
                &values,
                &summary.residual_checks,
                site.call,
                environment,
            )?)
        } else {
            None
        };
        let mut specialized = self.specialize_summary_with_residual_bindings(
            summary,
            &bindings,
            &type_bindings,
            &type_parameters,
            &effect_row_bindings,
            residual_bindings.as_ref(),
            state
                .owner
                .or_else(|| self.hir.index().expr_item.get(&site.call).copied()),
        )?;
        self.bind_agent_tool_arguments(&specialized, &mut trace_bindings, state)?;
        let param_types = params
            .iter()
            .map(|param| {
                self.symbol_value_type(*param)
                    .ok_or(EffectSpecializationError::InvalidCallableParameterInterface)
            })
            .collect::<Result<Vec<_>, _>>()?;
        let param_targets = params
            .iter()
            .map(|param| ParameterCallTarget::Native(*param))
            .collect::<Vec<_>>();
        let inferred_parameters =
            self.inferred_callback_parameters(&param_targets, &param_types)?;
        let trace = specialized.action_trace.clone();
        self.merge_parameter_call_summaries(
            &mut specialized,
            &trace,
            &trace_bindings,
            state,
            &inferred_parameters,
        )?;
        specialized.action_trace = self.specialize_parameter_call_trace(
            &specialized.action_trace,
            &trace_bindings,
            state,
        )?;
        if let Some(exits) = &mut specialized.exits {
            for exit in &mut exits.parameter_exits {
                exit.prefix =
                    self.specialize_parameter_call_trace(&exit.prefix, &trace_bindings, state)?;
            }
            for exit in &mut exits.exits {
                exit.trace =
                    self.specialize_parameter_call_trace(&exit.trace, &trace_bindings, state)?;
                if let crate::CallableOutcome::Returned { ty, observation }
                | crate::CallableOutcome::HandlerFinished { ty, observation }
                | crate::CallableOutcome::HandlerResumed { ty, observation } = &mut exit.outcome
                    && let crate::ReturnObservation::CallableSources(parameters) = observation
                {
                    // A generic data-origin recipe may instantiate to ordinary
                    // data. Such a result does not carry a callable contract.
                    if !self.type_contains_flow(*ty) && !self.type_has_parameters(*ty) {
                        *observation = crate::ReturnObservation::Any;
                        continue;
                    }
                    let sources = self.returned_callable_bindings(
                        parameters,
                        &trace_bindings,
                        state,
                        site.call,
                        environment,
                    )?;
                    *observation = self.returned_callable_sources(state, &sources).map_or(
                        crate::ReturnObservation::Any,
                        crate::ReturnObservation::CallableSources,
                    );
                }
            }
        }
        self.solve_callback_completion(&mut specialized, &trace_bindings, &type_bindings, state)?;
        self.forward_callback_outcomes(&mut specialized, &trace_bindings, &param_targets, state)?;
        if !type_bindings.is_empty()
            || !effect_row_bindings.is_empty()
            || bindings.iter().any(|(_, argument)| {
                self.expr_type_contains_flow(*argument) || self.expr_type_has_parameters(*argument)
            })
        {
            if self.trace_equations.has_active_component() {
                self.source_snapshots.mark_opaque_equation();
            }
            crate::infer::recursive_trace::defer_context(&mut specialized, site.call);
        }
        Ok(specialized)
    }

    pub(crate) fn call_generic_bindings(&self, call: HirExprId) -> CheckedGenericBindings {
        if let Some(fact) = self.types.facts.checked_method_calls.get(&call) {
            return CheckedGenericBindings {
                types: fact.instantiation.type_bindings.clone(),
                effect_rows: fact.instantiation.effect_row_bindings.clone(),
                deferred_effect_rows: fact.instantiation.deferred_effect_row_obligations.clone(),
            };
        }
        self.types
            .facts
            .generic_instantiations
            .get(&call)
            .map(|fact| CheckedGenericBindings {
                types: fact.type_bindings.clone(),
                effect_rows: fact.effect_row_bindings.clone(),
                deferred_effect_rows: fact.deferred_effect_row_obligations.clone(),
            })
            .unwrap_or_default()
    }

    pub(crate) fn unit_type_params(&self, unit: EffectUnit) -> Vec<etas_hir::SymbolId> {
        if let EffectUnit::ParameterDefault { parameter, .. } = unit {
            return self.hir.parameter_generic_parameters(parameter);
        }
        let EffectUnit::Item(item) = unit else {
            return Vec::new();
        };
        match self.hir.items.get(item) {
            Some(etas_hir::HirItem::Flow(flow)) => flow.type_params.clone(),
            Some(etas_hir::HirItem::Tool(tool)) => tool.type_params.clone(),
            Some(etas_hir::HirItem::Type(decl)) => decl.type_params.clone(),
            Some(etas_hir::HirItem::TypeAlias(decl)) => decl.type_params.clone(),
            Some(etas_hir::HirItem::Enum(decl)) => decl.type_params.clone(),
            _ => Vec::new(),
        }
    }

    pub(crate) fn specialize_summary_with_bindings(
        &self,
        summary: &EffectSummary,
        bindings: &[(String, HirExprId)],
        type_bindings: &[(String, TypeId)],
        effect_row_bindings: &[(String, EffectRow)],
        owner: Option<etas_hir::HirItemId>,
    ) -> Result<EffectSummary, EffectSpecializationError> {
        self.specialize_summary_with_residual_bindings(
            summary,
            bindings,
            type_bindings,
            &std::collections::HashMap::new(),
            effect_row_bindings,
            None,
            owner,
        )
    }

    pub(super) fn specialize_summary_with_residual_bindings(
        &self,
        summary: &EffectSummary,
        bindings: &[(String, HirExprId)],
        type_bindings: &[(String, TypeId)],
        type_parameters: &std::collections::HashMap<TypeId, TypeId>,
        effect_row_bindings: &[(String, EffectRow)],
        residual_bindings: Option<
            &BTreeMap<
                etas_code::residual::identity::GenericParameterId,
                etas_code::residual::identity::GenericArgumentIdentity,
            >,
        >,
        owner: Option<etas_hir::HirItemId>,
    ) -> Result<EffectSummary, EffectSpecializationError> {
        if bindings.is_empty()
            && type_bindings.is_empty()
            && type_parameters.is_empty()
            && effect_row_bindings.is_empty()
        {
            return Ok(summary.clone());
        }
        let names = type_bindings.iter().cloned().collect();
        crate::substitution::map_summary(
            &mut summary_mapper::CallSummaryMapper {
                semantics: self,
                bindings,
                type_bindings,
                type_parameters,
                rows: effect_row_bindings,
                residual_bindings,
                residual_work: etas_package_metadata::MAX_METADATA_GRAPH_NODES,
                owner,
                source_selector: None,
                types: self
                    .type_substitution(&names)
                    .with_type_parameters(type_parameters),
            },
            summary,
        )
    }

    pub(super) fn specialize_summary_at_selector(
        &self,
        summary: &EffectSummary,
        tag: crate::EffectTagId,
        action: Option<crate::EffectActionId>,
        value: &EffectArgRef,
    ) -> Result<EffectSummary, EffectSpecializationError> {
        let empty = std::collections::HashMap::new();
        let empty_names = std::collections::HashMap::new();
        crate::substitution::map_summary(
            &mut summary_mapper::CallSummaryMapper {
                semantics: self,
                bindings: &[],
                type_bindings: &[],
                type_parameters: &empty,
                rows: &[],
                residual_bindings: None,
                residual_work: etas_package_metadata::MAX_METADATA_GRAPH_NODES,
                owner: None,
                source_selector: Some(summary_mapper::SourceSelector { tag, action, value }),
                types: self.type_substitution(&empty_names),
            },
            summary,
        )
    }

    pub(crate) fn unit_params(&self, unit: EffectUnit) -> Option<Vec<etas_hir::SymbolId>> {
        if let EffectUnit::ParameterDefault { parameter, .. } = unit {
            return self.hir.preceding_parameters(parameter).map(<[_]>::to_vec);
        }
        if let EffectUnit::AnonymousFlow { value, .. } = unit {
            return match self.hir.exprs.get(value)? {
                HirExpr::Lambda { params, .. } => Some(params.clone()),
                _ => None,
            };
        }
        let EffectUnit::Item(item) = unit else {
            return None;
        };
        match self.hir.items.get(item)? {
            etas_hir::HirItem::Flow(flow) => Some(flow.params.clone()),
            etas_hir::HirItem::Agent(agent) => Some(agent.params.clone()),
            etas_hir::HirItem::Tool(tool) => Some(tool.params.clone()),
            _ => None,
        }
    }

    pub(crate) fn invocation_params(
        &self,
        unit: EffectUnit,
        environment: Option<crate::facts::CallableEnvironmentId>,
    ) -> Result<Option<Vec<etas_hir::SymbolId>>, EffectSpecializationError> {
        let Some(mut params) = self.unit_params(unit) else {
            return Ok(None);
        };
        if let Some(id) = environment {
            let captured = self.shared_callable_environment(id)?;
            params.retain(|symbol| {
                !captured
                    .parameters
                    .contains_key(&ParameterCallTarget::Native(*symbol))
            });
        }
        Ok(Some(params))
    }

    pub(crate) fn specialize_effect_row(
        &self,
        row: &EffectRow,
        bindings: &[(String, HirExprId)],
        type_bindings: &[(String, TypeId)],
        effect_row_bindings: &[(String, EffectRow)],
    ) -> Result<EffectRow, EffectSpecializationError> {
        let effects = row
            .effects
            .iter()
            .cloned()
            .map(|effect| self.specialize_effect(effect, bindings, type_bindings))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(bind_effect_row_tail(
            EffectRow {
                effects: EffectSet::from_iter(effects),
                open: row.open,
            },
            effect_row_bindings,
        ))
    }

    pub(crate) fn specialize_effect(
        &self,
        effect: Effect,
        bindings: &[(String, HirExprId)],
        type_bindings: &[(String, TypeId)],
    ) -> Result<Effect, EffectSpecializationError> {
        match effect {
            Effect::AppliedAction(mut action) => {
                let selectors = self
                    .registry
                    .action_selectors(&action.action)
                    .filter(|selectors| selectors.len() == action.args.len())
                    .ok_or_else(|| {
                        EffectSpecializationError::InvalidActionSignature(action.action.clone())
                    })?;
                action.args = action
                    .args
                    .into_iter()
                    .zip(selectors)
                    .map(|(arg, kind)| {
                        self.specialize_effect_arg(arg, kind, bindings, type_bindings)
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(Effect::AppliedAction(action))
            }
            Effect::Applied { tag, args } => {
                let bindings = type_bindings.iter().cloned().collect();
                let args = args
                    .into_iter()
                    .map(|ty| {
                        etas_types::substitute_named_params_in_store(
                            &self.types.store,
                            ty,
                            &bindings,
                        )
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(Effect::Applied { tag, args })
            }
            Effect::Error(ty) => {
                let bindings = type_bindings.iter().cloned().collect();
                Ok(Effect::Error(etas_types::substitute_named_params_in_store(
                    &self.types.store,
                    ty,
                    &bindings,
                )?))
            }
            other => Ok(other),
        }
    }

    pub(crate) fn specialize_effect_arg(
        &self,
        arg: EffectArgRef,
        kind: &crate::EffectActionArgKind,
        bindings: &[(String, HirExprId)],
        type_bindings: &[(String, TypeId)],
    ) -> Result<EffectArgRef, EffectSpecializationError> {
        if let EffectArgRef::Type(ty) = arg {
            let bindings = type_bindings.iter().cloned().collect();
            return etas_types::substitute_named_params_in_store(&self.types.store, ty, &bindings)
                .map(EffectArgRef::Type)
                .map_err(Into::into);
        }
        let EffectArgRef::Path(path) = &arg else {
            return Ok(arg);
        };
        let Some((head, tail)) = path.split_first() else {
            return Ok(arg);
        };
        let Some((_, expr)) = bindings.iter().find(|(param, _)| param == head) else {
            return Ok(arg);
        };
        if matches!(kind, crate::EffectActionArgKind::MemoryPlace) {
            let arguments = self
                .memory_provenance
                .arguments(*expr)
                .map_err(EffectSpecializationError::MemoryProvenance)?;
            let [EffectArgRef::Path(origin)] = arguments.as_slice() else {
                return Err(EffectSpecializationError::MemoryProvenance(
                    "call argument has multiple resource origins".into(),
                ));
            };
            let mut origin = origin.clone();
            origin.extend_from_slice(tail);
            return Ok(EffectArgRef::Path(origin));
        }
        Ok(self.effect_arg_from_expr_path(*expr, tail)?)
    }

    pub(crate) fn effect_arg_from_expr_path(
        &self,
        expr: HirExprId,
        path: &[String],
    ) -> Result<EffectArgRef, etas_hir_analysis::static_string::StaticStringEvaluationError> {
        evaluate_static_string(self, expr, path).map(EffectArgRef::String)
    }

    pub(crate) fn require_effect_type_bindings(
        &self,
        callee: EffectUnit,
        summary: &EffectSummary,
        type_bindings: &[(String, TypeId)],
    ) -> Result<(), EffectSpecializationError> {
        let params = self
            .unit_type_params(callee)
            .into_iter()
            .filter_map(|symbol| self.hir.symbols.get(symbol))
            .filter(|symbol| matches!(symbol.def, SymbolDef::TypeParam { .. }))
            .map(|symbol| symbol.name.to_string())
            .collect::<Vec<_>>();
        self.require_named_effect_type_bindings(&params, summary, type_bindings)
    }

    pub(crate) fn require_effect_row_bindings(
        &self,
        callee: EffectUnit,
        summary: &EffectSummary,
        effect_row_bindings: &[(String, EffectRow)],
    ) -> Result<(), EffectSpecializationError> {
        let params = self
            .unit_type_params(callee)
            .into_iter()
            .filter_map(|symbol| self.hir.symbols.get(symbol))
            .filter(|symbol| matches!(symbol.def, SymbolDef::EffectParam { .. }))
            .map(|symbol| symbol.name.to_string())
            .collect::<Vec<_>>();
        self.require_named_effect_row_bindings(&params, summary, effect_row_bindings)
    }

    pub(crate) fn require_named_effect_row_bindings(
        &self,
        params: &[String],
        summary: &EffectSummary,
        effect_row_bindings: &[(String, EffectRow)],
    ) -> Result<(), EffectSpecializationError> {
        let bound = effect_row_bindings
            .iter()
            .map(|(name, _)| name.as_str())
            .collect::<std::collections::HashSet<_>>();
        for param in params {
            if bound.contains(param.as_str()) || !summary_contains_effect_row(summary, param) {
                continue;
            }
            return Err(EffectSpecializationError::MissingEffectRowBinding {
                param: param.clone(),
            });
        }
        Ok(())
    }

    pub(crate) fn require_named_effect_type_bindings(
        &self,
        params: &[String],
        summary: &EffectSummary,
        type_bindings: &[(String, TypeId)],
    ) -> Result<(), EffectSpecializationError> {
        let bound = type_bindings
            .iter()
            .map(|(name, _)| name.as_str())
            .collect::<std::collections::HashSet<_>>();
        for param in params {
            if bound.contains(param.as_str())
                || !self.summary_contains_named_type(summary, param)?
            {
                continue;
            }
            return Err(EffectSpecializationError::MissingTypeBinding {
                param: param.clone(),
            });
        }
        Ok(())
    }

    fn summary_contains_named_type(
        &self,
        summary: &EffectSummary,
        name: &str,
    ) -> Result<bool, etas_types::TypeSubstitutionError> {
        for row in [
            &summary.escaping_effects,
            &summary.requested_actions,
            &summary.default_actions,
            &summary.handled_actions,
        ] {
            for effect in row.effects.iter() {
                if self.effect_contains_named_type(effect, name)? {
                    return Ok(true);
                }
            }
        }
        self.action_trace_contains_named_type(&summary.action_trace, name)
    }

    fn effect_contains_named_type(
        &self,
        effect: &Effect,
        name: &str,
    ) -> Result<bool, etas_types::TypeSubstitutionError> {
        match effect {
            Effect::AppliedAction(action) => {
                for arg in &action.args {
                    if let EffectArgRef::Type(ty) = arg
                        && etas_types::type_contains_named_param(&self.types.store, *ty, name)?
                    {
                        return Ok(true);
                    }
                }
            }
            Effect::Applied { args, .. } => {
                for ty in args {
                    if etas_types::type_contains_named_param(&self.types.store, *ty, name)? {
                        return Ok(true);
                    }
                }
            }
            Effect::Error(ty)
                if etas_types::type_contains_named_param(&self.types.store, *ty, name)? =>
            {
                return Ok(true);
            }
            _ => {}
        }
        Ok(false)
    }

    fn action_trace_contains_named_type(
        &self,
        trace: &ActionTraceDomain,
        name: &str,
    ) -> Result<bool, etas_types::TypeSubstitutionError> {
        match trace {
            ActionTraceDomain::Shared(body) => {
                self.action_trace_contains_named_type(&body.body, name)
            }
            ActionTraceDomain::Empty | ActionTraceDomain::Recursive { body: None, .. } => Ok(false),
            ActionTraceDomain::Event(event) => self.effect_contains_named_type(&event.action, name),
            ActionTraceDomain::ParameterCall { .. } => Ok(false),
            ActionTraceDomain::Seq(items)
            | ActionTraceDomain::Choice(items)
            | ActionTraceDomain::Parallel(items) => {
                for item in items {
                    if self.action_trace_contains_named_type(item, name)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            ActionTraceDomain::Recursive {
                body: Some(item), ..
            }
            | ActionTraceDomain::Repeat(item)
            | ActionTraceDomain::TaskStart { body: item, .. }
            | ActionTraceDomain::DefaultHandler { body: item, .. } => {
                self.action_trace_contains_named_type(item, name)
            }
            ActionTraceDomain::TaskAwait { .. } => Ok(false),
            ActionTraceDomain::UnknownOrder(actions) => {
                for effect in actions.iter() {
                    if self.effect_contains_named_type(effect, name)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            ActionTraceDomain::Widened { actions, .. } => {
                for effect in actions.iter() {
                    if self.effect_contains_named_type(effect, name)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
        }
    }
}

fn bind_effect_row_tail(mut row: EffectRow, bindings: &[(String, EffectRow)]) -> EffectRow {
    if let Some(open) = row.open {
        for (name, binding) in bindings {
            if effect_var_id_from_name(name) == open {
                row.effects.union_assign(&binding.effects);
                row.open = binding.open;
                break;
            }
        }
    }
    row
}

fn summary_contains_effect_row(summary: &EffectSummary, name: &str) -> bool {
    let open = effect_var_id_from_name(name);
    [
        &summary.escaping_effects,
        &summary.requested_actions,
        &summary.default_actions,
        &summary.handled_actions,
    ]
    .into_iter()
    .any(|row| row.open == Some(open))
}
