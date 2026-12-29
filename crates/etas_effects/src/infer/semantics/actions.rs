use etas_core::{Diagnostic, EffectDiagnosticCode, Span};
use etas_hir::{
    HirArg, HirEffectArg, HirExprId, HirGenericArg, HirPrimitiveType, HirType,
    PartialResolutionReason, ResolveResult, ResolvedActionRef, SymbolDef, SyntheticSymbolReason,
    TopLevelLetClassification,
};
use etas_types::{NamedTypeRef, PrimitiveType, SymbolTypeFact, Type, TypeId};

use crate::{
    ActionEventSource, ActionInstanceRef, ActionRef, Effect, EffectActionArgKind,
    FrontendRejectionReason, InterpreterSupport, PerformedActionFact,
};

use super::engine::EffectSemantics;
use super::state::EffectState;

impl EffectSemantics<'_> {
    pub(crate) fn perform_action(
        &mut self,
        expr: HirExprId,
        action: &ResolvedActionRef,
        generic_args: &[HirGenericArg],
        args: &[HirArg],
        span: Span,
        mut state: EffectState,
    ) -> EffectState {
        let Some(effect) = self.effect_from_action_ref(action) else {
            let (code, message) = if matches!(action.action_symbol, ResolveResult::Resolved(_)) {
                (
                    EffectDiagnosticCode::IncompleteEffectFacts,
                    "performed action requires a checked action signature fact",
                )
            } else {
                (
                    EffectDiagnosticCode::UnresolvedPerformedAction,
                    "performed action requires a resolved action target",
                )
            };
            self.diagnostics
                .push(Diagnostic::effect_check(code, span, message));
            state.summary.support =
                InterpreterSupport::Rejected(FrontendRejectionReason::EscapedEffect);
            return state;
        };
        let Some(mut effect) = self.materialize_performed_action_effect(
            expr,
            &effect,
            action,
            generic_args,
            state.owner,
            span,
        ) else {
            state.summary.support =
                InterpreterSupport::Rejected(FrontendRejectionReason::EscapedEffect);
            return state;
        };

        if let Err(reason) = self.select_performed_pty_profile(expr, &mut effect, args) {
            return self.incomplete_at(span, reason, state);
        }
        let mut performed = crate::EffectSummary::local();
        let request_instance = if effect.is_action() {
            let parameters = self.checked_perform_signature(expr, action);
            let Some(signature) = parameters else {
                return self.incomplete_at(
                    span,
                    "performed request has no checked generic action signature",
                    state,
                );
            };
            Some(
                match self.checked_request_instance(
                    expr,
                    effect.clone(),
                    &signature.generic_params,
                    &signature.params,
                    signature.output,
                ) {
                    Ok(request) => request,
                    Err(error) => return self.incomplete_at(span, error.to_string(), state),
                },
            )
        } else {
            None
        };
        let has_default = match &effect {
            Effect::Action(action)
            | Effect::AppliedAction(crate::ActionInstanceRef { action, .. }) => self
                .registry
                .action_signature(action)
                .is_some_and(|signature| signature.has_default_handler),
            _ => false,
        };
        if has_default {
            let Some(signature) = self.checked_perform_signature(expr, action) else {
                return self.incomplete_at(
                    span,
                    "default handler requires a checked action signature",
                    state,
                );
            };
            let Some(row) = &signature.effects else {
                return self.incomplete_at(
                    span,
                    "default handler has no checked produced-effect row",
                    state,
                );
            };
            let rows = self
                .types
                .facts
                .generic_instantiations
                .get(&expr)
                .into_iter()
                .flat_map(|fact| fact.effect_row_bindings.iter().cloned())
                .collect();
            let names = std::collections::HashMap::new();
            let row = match self
                .type_substitution(&names)
                .with_effect_arguments(&rows)
                .substitute_effect_row(row.clone())
            {
                Ok(row) => row,
                Err(error) => return self.incomplete_at(span, error.to_string(), state),
            };
            let Some(effects) = row
                .effects
                .iter()
                .map(|effect| self.effect_from_type_ref(effect))
                .collect::<Option<Vec<_>>>()
            else {
                return self.incomplete_at(
                    span,
                    "default handler produced-effect row contains an unresolved effect",
                    state,
                );
            };
            let row = crate::EffectRow {
                effects: effects.into_iter().collect(),
                open: row.tail.as_deref().map(crate::effect_var_id_from_name),
            };
            self.apply_requested_action_to_summary_with_source(
                &mut performed,
                effect.clone(),
                span,
                ActionEventSource::Perform,
            );
            // This is a backend contract for the checked std action; its
            // public signature and default Error row remain source-owned.
            let native_action = match &effect {
                Effect::Action(action) => Some(action),
                Effect::AppliedAction(instance) => Some(&instance.action),
                _ => None,
            };
            let observed_default = native_action.is_some_and(|action| {
                [
                    "std.effects.Random.entropy",
                    "std.effects.Clock.now",
                    "std.effects.Clock.monotonic",
                    "std.effects.Clock.sleep",
                ]
                .into_iter()
                .any(|name| self.registry.action_by_name(name).as_ref() == Some(action))
            });
            let mut authority = match self.filesystem_open_authority(&effect, args) {
                Ok(authority) => authority,
                Err(reason) => return self.incomplete_at(span, reason, state),
            };
            if native_action.is_some_and(|action| self.pty_action(action).is_some()) {
                authority = Some(
                    std::iter::once(crate::RequirementFact::HostAuthority(effect.clone()))
                        .collect(),
                );
            }
            if observed_default || authority.is_some() {
                let mut native = crate::EffectSummary::local();
                if observed_default {
                    native.require_runtime(crate::RuntimeRequirementReason::RuntimeHandler);
                    native.determinism = crate::Determinism::NonDeterministic;
                    native.independent_determinism = Some(crate::Determinism::NonDeterministic);
                }
                if let Some(authority) = authority {
                    native.requirements = authority;
                }
                if let Err(reason) = performed.record_default_behavior(effect.clone(), &native) {
                    return self.incomplete_at(span, reason, state);
                }
            }
            if let Some(action) = native_action
                && ["std.effects.Agentic.step", "std.effects.Agentic.infer"]
                    .iter()
                    .any(|name| self.registry.action_by_name(name).as_ref() == Some(action))
                && let Some((_, events)) = self.model_text_events(span)
                && let Err(reason) = performed.record_default_behavior(effect.clone(), &events)
            {
                return self.incomplete_at(span, reason, state);
            }
            if let Err(reason) = performed.record_default_handler_effects(effect.clone(), row) {
                return self.incomplete_at(span, reason, state);
            }
        } else {
            self.apply_effect_to_summary_with_source(
                &mut performed,
                effect.clone(),
                span,
                ActionEventSource::Perform,
            );
        }
        if let Some(request) = request_instance {
            performed.with_direct_behavior(|summary| summary.handler_requests = request.clone());
            performed.handler_requests = request;
            performed.refresh_default_behavior();
        }
        state.summary.seq_assign(&performed);
        if let Err(error) = self.record_resumed_request_sources(expr, &effect, args, &mut state) {
            self.mark_incomplete_at(span, error.to_string(), &mut state);
        }
        self.inputs.performed_actions.insert(
            expr,
            PerformedActionFact {
                expr,
                invocation: effect,
                effect_segments: action
                    .effect
                    .path
                    .segments
                    .iter()
                    .map(|segment| segment.name.to_string())
                    .collect(),
                action: action.action.clone(),
                action_symbol: match action.action_symbol {
                    ResolveResult::Resolved(symbol) => Some(symbol),
                    _ => None,
                },
                args: args
                    .iter()
                    .map(|arg| match arg {
                        HirArg::Positional(expr) | HirArg::Named { value: expr, .. } => *expr,
                    })
                    .collect(),
                span,
                summary: performed,
            },
        );
        state
    }

    fn checked_perform_signature(
        &self,
        expr: HirExprId,
        action: &ResolvedActionRef,
    ) -> Option<etas_types::CallableSignature> {
        let ResolveResult::Resolved(symbol) = action.action_symbol else {
            return None;
        };
        let standard = self
            .hir
            .standard_action_targets
            .get(&symbol)
            .copied()
            .or_else(|| {
                let SymbolDef::ImportAlias { path, .. } = &self.hir.symbols.get(symbol)?.def else {
                    return None;
                };
                self.std_registry
                    .lookup_qualified(path)
                    .map(|symbol| symbol.id)
            });
        if let Some(fact) = self.types.facts.action_calls.get(&expr) {
            let declaration = self
                .std_registry
                .action_declarations(fact.target)
                .nth(fact.overload)?;
            if fact.action_symbol != symbol
                || standard != Some(fact.target)
                || fact
                    .signature
                    .generic_params
                    .iter()
                    .map(|param| &param.name)
                    .collect::<Vec<_>>()
                    != declaration
                        .type_params
                        .iter()
                        .map(|param| &param.name)
                        .collect::<Vec<_>>()
            {
                return None;
            }
            return Some(fact.signature.clone());
        }
        if standard.is_some_and(|target| self.std_registry.action_declarations(target).count() > 1)
        {
            return None;
        }
        let SymbolTypeFact::EffectAction { signature } =
            self.type_symbols
                .symbol_fact(self.hir, &self.types.facts, symbol)?
        else {
            return None;
        };
        Some(etas_types::CallableSignature {
            parameter_interface: None,
            generic_params: signature.generic_params.clone(),
            params: signature.params.clone(),
            output: signature.output,
            effects: signature.default_handler_effects.clone(),
            requested_actions: None,
        })
    }

    pub(crate) fn effect_from_action_ref(&self, action: &ResolvedActionRef) -> Option<Effect> {
        let ResolveResult::Resolved(symbol) = action.action_symbol else {
            return None;
        };
        let target = self.action_ref_for_resolved_action(action, symbol)?;
        if target.tag == crate::ERROR_TAG
            && self.registry.action_signature(&target)?.name == "raise"
            && let Some(argument) = action.effect.args.first()
        {
            return self.error_type_from_hir_arg(argument).map(Effect::Error);
        }
        Some(Effect::Action(target))
    }

    pub(crate) fn signature_for_action_ref(
        &self,
        action: &ResolvedActionRef,
    ) -> Option<&crate::EffectActionSig> {
        match action.action_symbol {
            ResolveResult::Resolved(symbol) => self.registry.action(symbol).or_else(|| {
                self.standard_action_signature_for_synthetic(symbol)
                    .or_else(|| self.external_action_signature_for_synthetic(action, symbol))
            }),
            _ => None,
        }
    }

    fn action_ref_for_resolved_action(
        &self,
        action: &ResolvedActionRef,
        symbol: etas_hir::SymbolId,
    ) -> Option<ActionRef> {
        if let Some(sig) = self.registry.action(symbol) {
            return Some(ActionRef {
                tag: sig.owner,
                action: sig.id,
            });
        }
        self.standard_action_ref_from_resolved_synthetic(symbol)
            .or_else(|| self.external_action_ref_from_resolved_synthetic(action, symbol))
    }

    fn standard_action_signature_for_synthetic(
        &self,
        symbol: etas_hir::SymbolId,
    ) -> Option<&crate::EffectActionSig> {
        let action_ref = self.standard_action_ref_from_resolved_synthetic(symbol)?;
        self.registry.action_signature(&action_ref)
    }

    fn standard_action_ref_from_resolved_synthetic(
        &self,
        symbol: etas_hir::SymbolId,
    ) -> Option<ActionRef> {
        if !is_synthetic_standard_action(self.hir, symbol) {
            return None;
        }
        let target = self.hir.standard_action_targets.get(&symbol)?;
        let symbol = self.std_registry.symbol(*target)?;
        let etas_std::StdDecl::EffectAction(declaration) = &symbol.decl else {
            return None;
        };
        self.registry
            .action_by_name(&symbol.qualified_path.join("."))
            .or_else(|| {
                self.registry
                    .action_by_name(&format!("{}.{}", declaration.owner, declaration.name))
            })
    }

    fn external_action_signature_for_synthetic(
        &self,
        action: &ResolvedActionRef,
        symbol: etas_hir::SymbolId,
    ) -> Option<&crate::EffectActionSig> {
        let action_ref = self.external_action_ref_from_resolved_synthetic(action, symbol)?;
        self.registry.action_signature(&action_ref)
    }

    fn external_action_ref_from_resolved_synthetic(
        &self,
        action: &ResolvedActionRef,
        symbol: etas_hir::SymbolId,
    ) -> Option<ActionRef> {
        if !is_synthetic_external_action(self.hir, symbol) {
            return None;
        }
        let path = external_action_path(self.hir, action)?;
        self.registry.action_by_name(&path.join("."))
    }

    fn materialize_performed_action_effect(
        &mut self,
        call: HirExprId,
        effect: &Effect,
        action: &ResolvedActionRef,
        generic_args: &[HirGenericArg],
        owner: Option<etas_hir::HirItemId>,
        span: Span,
    ) -> Option<Effect> {
        for owner_arg in &action.effect.args {
            if self.type_arg_from_hir_effect_arg(owner_arg).is_none() {
                self.diagnostics.push(Diagnostic::effect_check(
                    EffectDiagnosticCode::IncompleteEffectFacts,
                    span,
                    "owner effect arguments require checked type argument facts",
                ));
                return None;
            }
        }
        let Effect::Action(action_ref) = effect else {
            return Some(effect.clone());
        };
        let signature = self.registry.action_signature(action_ref)?;
        if !generic_args.is_empty() && generic_args.len() != signature.effect_args.len() {
            self.diagnostics.push(Diagnostic::effect_check(
                EffectDiagnosticCode::IncompleteEffectFacts,
                span,
                format!(
                    "performed action selector expects {} static argument(s), got {}",
                    signature.effect_args.len(),
                    generic_args.len()
                ),
            ));
            return None;
        }
        if signature.effect_args.is_empty() {
            return Some(effect.clone());
        }
        let mut effect_args = Vec::new();
        for (index, kind) in signature.effect_args.iter().enumerate() {
            let Some(arg) = self.materialize_action_effect_arg(
                call,
                kind,
                generic_args.get(index),
                signature.selector_param_names.get(index),
                signature
                    .selector_defaults
                    .get(index)
                    .and_then(Option::as_ref),
                owner,
            ) else {
                self.diagnostics.push(Diagnostic::effect_check(
                    EffectDiagnosticCode::IncompleteEffectFacts,
                    span,
                    "performed action static selector requires checked generic action argument facts",
                ));
                return None;
            };
            effect_args.push(arg);
        }
        if action_ref.tag == crate::ERROR_TAG && signature.name == "raise" {
            let [etas_types::EffectArgRef::Type(error)] = effect_args.as_slice() else {
                return None;
            };
            return Some(Effect::Error(*error));
        }
        Some(Effect::AppliedAction(ActionInstanceRef {
            action: action_ref.clone(),
            args: effect_args,
        }))
    }

    fn materialize_action_effect_arg(
        &self,
        call: HirExprId,
        kind: &EffectActionArgKind,
        generic_arg: Option<&HirGenericArg>,
        selector_param_name: Option<&String>,
        selector_default: Option<&etas_types::EffectArgRef>,
        owner: Option<etas_hir::HirItemId>,
    ) -> Option<etas_types::EffectArgRef> {
        let Some(generic_arg) = generic_arg else {
            if let Some(default) = selector_default {
                return Some(default.clone());
            }
            if matches!(kind, EffectActionArgKind::Type)
                && let Some(name) = selector_param_name
                && let Some(fact) = self.types.facts.generic_instantiations.get(&call)
                && let Some((_, ty)) = fact
                    .type_bindings
                    .iter()
                    .find(|(binding, _)| binding == name)
            {
                return Some(etas_types::EffectArgRef::Type(*ty));
            }
            if let Some(inferred) = self.infer_action_selector_arg(kind, selector_param_name, owner)
            {
                return Some(inferred);
            }
            return Some(etas_types::EffectArgRef::Wildcard);
        };
        match kind {
            EffectActionArgKind::Type => self.type_selector_from_generic_arg(generic_arg),
            EffectActionArgKind::MemoryPlace => self.memory_selector_from_generic_arg(generic_arg),
            EffectActionArgKind::StaticResourcePath { .. } => {
                self.static_selector_from_generic_arg(generic_arg)
            }
            EffectActionArgKind::StringPattern => {
                self.string_selector_from_generic_arg(generic_arg)
            }
        }
    }

    fn infer_action_selector_arg(
        &self,
        kind: &EffectActionArgKind,
        selector_param_name: Option<&String>,
        owner: Option<etas_hir::HirItemId>,
    ) -> Option<etas_types::EffectArgRef> {
        let EffectActionArgKind::Type = kind else {
            return None;
        };
        let selector_param_name = selector_param_name?;
        let owner = owner?;
        let type_param = self.owner_type_params(owner)?.into_iter().find(|symbol| {
            self.hir
                .symbols
                .get(*symbol)
                .is_some_and(|symbol| symbol.name == *selector_param_name)
        })?;
        let symbol = self.hir.symbols.get(type_param)?;
        let expected = Type::Named(NamedTypeRef {
            source_parameter: Some(type_param),
            name: symbol.name.to_string(),
        });
        self.types
            .store
            .iter()
            .find_map(|(id, ty)| (ty == &expected).then_some(id))
            .map(etas_types::EffectArgRef::Type)
    }

    fn owner_type_params(&self, owner: etas_hir::HirItemId) -> Option<Vec<etas_hir::SymbolId>> {
        match self.hir.items.get(owner)? {
            etas_hir::HirItem::Flow(flow) => Some(flow.type_params.clone()),
            etas_hir::HirItem::Tool(tool) => Some(tool.type_params.clone()),
            etas_hir::HirItem::Agent(_)
            | etas_hir::HirItem::TopLevelLet(_)
            | etas_hir::HirItem::TypeAlias(_)
            | etas_hir::HirItem::Type(_)
            | etas_hir::HirItem::Enum(_)
            | etas_hir::HirItem::Spec(_)
            | etas_hir::HirItem::Impl(_)
            | etas_hir::HirItem::Effect(_)
            | etas_hir::HirItem::Protocol(_)
            | etas_hir::HirItem::Error { .. } => None,
        }
    }

    fn type_selector_from_generic_arg(
        &self,
        generic_arg: &HirGenericArg,
    ) -> Option<etas_types::EffectArgRef> {
        match generic_arg {
            HirGenericArg::Type(ty) => self
                .type_id_from_type_selector(*ty)
                .map(etas_types::EffectArgRef::Type),
            HirGenericArg::Wildcard { .. } => Some(etas_types::EffectArgRef::Wildcard),
            HirGenericArg::EffectRow(_) => None,
        }
    }

    fn memory_selector_from_generic_arg(
        &self,
        generic_arg: &HirGenericArg,
    ) -> Option<etas_types::EffectArgRef> {
        match generic_arg {
            HirGenericArg::Type(ty) => {
                if let Some(type_id) = self.types.facts.type_refs.get(ty).copied()
                    && let Some(etas_types::Type::MemoryPlace(place)) =
                        self.types.store.get(type_id)
                {
                    return Some(etas_types::EffectArgRef::Path(place.segments.clone()));
                }
                self.static_path_from_type(*ty)
            }
            HirGenericArg::Wildcard { .. } => Some(etas_types::EffectArgRef::Wildcard),
            HirGenericArg::EffectRow(_) => None,
        }
    }

    fn static_selector_from_generic_arg(
        &self,
        generic_arg: &HirGenericArg,
    ) -> Option<etas_types::EffectArgRef> {
        match generic_arg {
            HirGenericArg::Type(ty) => self.static_path_from_type(*ty),
            HirGenericArg::Wildcard { .. } => Some(etas_types::EffectArgRef::Wildcard),
            HirGenericArg::EffectRow(_) => None,
        }
    }

    fn string_selector_from_generic_arg(
        &self,
        generic_arg: &HirGenericArg,
    ) -> Option<etas_types::EffectArgRef> {
        match generic_arg {
            HirGenericArg::Type(ty) => self.static_path_from_type(*ty),
            HirGenericArg::Wildcard { .. } => Some(etas_types::EffectArgRef::Wildcard),
            HirGenericArg::EffectRow(_) => None,
        }
    }

    fn static_path_from_type(&self, ty: etas_hir::HirTypeId) -> Option<etas_types::EffectArgRef> {
        let HirType::Path { path, .. } = self.hir.types.get(ty)? else {
            return None;
        };
        self.canonical_static_resource_path_segments(path)
            .map(etas_types::EffectArgRef::Path)
    }

    fn type_id_from_type_selector(&self, ty: etas_hir::HirTypeId) -> Option<TypeId> {
        if let Some(type_id) = self.types.facts.type_refs.get(&ty).copied() {
            return Some(type_id);
        }
        if let HirType::Primitive { kind, .. } = self.hir.types.get(ty)? {
            return self.primitive_type_id(*kind);
        }
        let HirType::Path { path, .. } = self.hir.types.get(ty)? else {
            return None;
        };
        let symbol = match &path.resolution {
            ResolveResult::Resolved(symbol) => *symbol,
            ResolveResult::PartiallyResolved(partial)
                if partial.reason == PartialResolutionReason::MemberRequiresTypeChecking
                    && partial.remaining.is_empty() =>
            {
                partial.resolved_prefix?
            }
            _ => return None,
        };
        if let Some(symbol_data) = self.hir.symbols.get(symbol)
            && let SymbolDef::TypeParam { .. } = symbol_data.def
        {
            let expected = Type::Named(NamedTypeRef {
                source_parameter: Some(symbol),
                name: symbol_data.name.to_string(),
            });
            return self
                .types
                .store
                .iter()
                .find_map(|(id, ty)| (ty == &expected).then_some(id));
        }
        match self
            .type_symbols
            .symbol_fact(self.hir, &self.types.facts, symbol)?
        {
            SymbolTypeFact::Type { constructor }
            | SymbolTypeFact::NominalType { constructor, .. } => Some(TypeId(constructor.0)),
            SymbolTypeFact::TypeAlias { target, .. } => Some(*target),
            _ => None,
        }
    }

    fn primitive_type_id(&self, kind: HirPrimitiveType) -> Option<TypeId> {
        let primitive = match kind {
            HirPrimitiveType::Bool => PrimitiveType::Bool,
            HirPrimitiveType::I8 => PrimitiveType::I8,
            HirPrimitiveType::I16 => PrimitiveType::I16,
            HirPrimitiveType::I32 => PrimitiveType::I32,
            HirPrimitiveType::I64 => PrimitiveType::I64,
            HirPrimitiveType::I128 => PrimitiveType::I128,
            HirPrimitiveType::Isize => PrimitiveType::ISize,
            HirPrimitiveType::U8 => PrimitiveType::U8,
            HirPrimitiveType::U16 => PrimitiveType::U16,
            HirPrimitiveType::U32 => PrimitiveType::U32,
            HirPrimitiveType::U64 => PrimitiveType::U64,
            HirPrimitiveType::U128 => PrimitiveType::U128,
            HirPrimitiveType::Usize => PrimitiveType::USize,
            HirPrimitiveType::F32 => PrimitiveType::F32,
            HirPrimitiveType::F64 => PrimitiveType::F64,
            HirPrimitiveType::Char => PrimitiveType::Char,
            HirPrimitiveType::String => PrimitiveType::String,
            HirPrimitiveType::Bytes => PrimitiveType::Bytes,
            HirPrimitiveType::Unit => PrimitiveType::Unit,
            HirPrimitiveType::Never => PrimitiveType::Never,
        };
        self.types
            .store
            .iter()
            .find_map(|(id, ty)| (ty == &Type::Primitive(primitive)).then_some(id))
    }

    pub(crate) fn canonical_static_resource_path_segments(
        &self,
        path: &etas_hir::ResolvedPath,
    ) -> Option<Vec<String>> {
        let (symbol, remaining) = match &path.resolution {
            ResolveResult::Resolved(symbol) => (*symbol, Vec::new()),
            ResolveResult::PartiallyResolved(partial)
                if partial.reason == PartialResolutionReason::MemberRequiresTypeChecking =>
            {
                (partial.resolved_prefix?, partial.remaining.clone())
            }
            _ => return None,
        };
        let symbol = self.hir.symbols.get(symbol)?;
        if let SymbolDef::ImportAlias { path, .. } = &symbol.def {
            let mut path = path.clone();
            path.extend(remaining);
            return Some(path);
        }
        let is_static_symbol = match &symbol.def {
            SymbolDef::Item { .. }
            | SymbolDef::EnumVariant { .. }
            | SymbolDef::Synthetic { .. } => true,
            SymbolDef::TopLevelLet { classification, .. } => matches!(
                classification,
                TopLevelLetClassification::Unknown
                    | TopLevelLetClassification::Const
                    | TopLevelLetClassification::ResourceHandle(_)
                    | TopLevelLetClassification::Handler
            ),
            _ => false,
        };
        if !is_static_symbol {
            return None;
        }
        let module = self.hir.modules_arena.get(symbol.defining_module)?;
        let mut segments = module
            .name
            .as_ref()
            .map(|module_name| {
                module_name
                    .segments
                    .iter()
                    .map(|segment| segment.name.to_string())
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default();
        segments.push(symbol.name.to_string());
        segments.extend(remaining);
        Some(segments)
    }

    fn error_type_from_hir_arg(&self, arg: &HirEffectArg) -> Option<TypeId> {
        self.type_arg_from_hir_effect_arg(arg)
    }

    pub(crate) fn type_arg_from_hir_effect_arg(&self, arg: &HirEffectArg) -> Option<TypeId> {
        match arg {
            HirEffectArg::Type(ty) => self.types.facts.type_refs.get(ty).copied(),
            HirEffectArg::Path(path) => {
                let Some(symbol) = self.type_symbols.resolved_type_symbol(self.hir, path) else {
                    return self
                        .type_symbols
                        .imported_type_selector(&self.types.facts, path);
                };
                let data = self.hir.symbols.get(symbol)?;
                match self
                    .type_symbols
                    .symbol_fact(self.hir, &self.types.facts, symbol)?
                {
                    SymbolTypeFact::Param { ty }
                        if matches!(data.def, SymbolDef::TypeParam { .. }) =>
                    {
                        Some(*ty)
                    }
                    SymbolTypeFact::Type { constructor }
                    | SymbolTypeFact::NominalType { constructor, .. } => {
                        Some(TypeId(constructor.0))
                    }
                    SymbolTypeFact::TypeAlias { target, .. } => Some(*target),
                    _ => None,
                }
            }
            HirEffectArg::Wildcard { .. }
            | HirEffectArg::PatternBinding { .. }
            | HirEffectArg::String { .. }
            | HirEffectArg::Int { .. } => None,
        }
    }

    pub(crate) fn apply_effect_to_summary_with_source(
        &self,
        summary: &mut crate::EffectSummary,
        effect: Effect,
        span: Span,
        source: ActionEventSource,
    ) {
        if self.record_performed_action_effect(summary, &effect, span, source) {
            return;
        }
        self.apply_effect_to_summary(summary, effect, span);
    }

    pub(crate) fn apply_requested_action_to_summary_with_source(
        &self,
        summary: &mut crate::EffectSummary,
        effect: Effect,
        span: Span,
        source: ActionEventSource,
    ) {
        if self.record_default_requested_action_effect(summary, &effect, span, source) {
            return;
        }
        self.apply_effect_to_summary(summary, effect, span);
    }

    fn record_performed_action_effect(
        &self,
        summary: &mut crate::EffectSummary,
        effect: &Effect,
        span: Span,
        source: ActionEventSource,
    ) -> bool {
        let action = match effect {
            Effect::Action(action) => action,
            Effect::AppliedAction(action) => &action.action,
            _ => return false,
        };
        summary.record_requested_action(effect.clone());
        summary.record_escaping_effect(effect.clone());
        summary.record_action_trace_event(effect.clone(), span, source);
        if let Some(reason) = self
            .registry
            .runtime_requirement_reason_for_action_ref(action)
        {
            summary.require_runtime(reason);
        }
        true
    }

    fn record_default_requested_action_effect(
        &self,
        summary: &mut crate::EffectSummary,
        effect: &Effect,
        span: Span,
        source: ActionEventSource,
    ) -> bool {
        let action = match effect {
            Effect::Action(action) => action,
            Effect::AppliedAction(action) => &action.action,
            _ => return false,
        };
        summary.record_requested_action(effect.clone());
        summary.record_default_handled_action(effect.clone());
        summary.record_action_trace_event(effect.clone(), span, source);
        if let Some(reason) = self
            .registry
            .runtime_requirement_reason_for_action_ref(action)
        {
            summary.require_runtime(reason);
        }
        true
    }
}

fn is_synthetic_standard_action(hir: &etas_hir::HirProgram, symbol: etas_hir::SymbolId) -> bool {
    let Some(symbol) = hir.symbols.get(symbol) else {
        return false;
    };
    matches!(
        symbol.def,
        SymbolDef::Synthetic {
            reason: SyntheticSymbolReason::QualifiedEffectAction
        }
    )
}

fn is_synthetic_external_action(hir: &etas_hir::HirProgram, symbol: etas_hir::SymbolId) -> bool {
    let Some(symbol) = hir.symbols.get(symbol) else {
        return false;
    };
    matches!(
        symbol.def,
        SymbolDef::Synthetic {
            reason: SyntheticSymbolReason::ExternalEffectAction
        }
    )
}

fn external_action_path(
    hir: &etas_hir::HirProgram,
    action: &ResolvedActionRef,
) -> Option<Vec<String>> {
    let ResolveResult::Resolved(effect_symbol) = action.effect.path.resolution else {
        return None;
    };
    let symbol = hir.symbols.get(effect_symbol)?;
    let SymbolDef::ImportAlias { path, origin } = &symbol.def else {
        return None;
    };
    if *origin != etas_hir::ImportAliasOrigin::SourceImport {
        return None;
    }
    let mut path = path.clone();
    path.push(action.action.clone());
    Some(path)
}
