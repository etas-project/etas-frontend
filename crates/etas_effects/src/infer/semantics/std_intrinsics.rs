use etas_core::{Diagnostic, EffectDiagnosticCode, Span};
use etas_hir::{
    HirArg, HirExpr, HirExprId, HirItem, HirItemId, ImportAliasOrigin, PartialResolutionReason,
    ResolveResult, SymbolDef,
};
use etas_hir_analysis::interprocedural::CallSite;
use etas_std::{IntrinsicMemoryAccess, IntrinsicRuntimeRequirement, StdDecl, TypeDeclKind};
use etas_types::{EffectArgRef, SymbolTypeFact, Type, TypeId};

use crate::{
    ActionEventSource, ActionInstanceRef, ActionRef, COMMAND_RUN_ACTION, COMMAND_TAG, Effect,
    EffectActionId, MEMORY_READ_ACTION, MEMORY_TAG, MEMORY_WRITE_ACTION,
};

use super::engine::EffectSemantics;
use super::state::EffectState;

impl EffectSemantics<'_> {
    pub(crate) fn apply_external_call(
        &mut self,
        site: CallSite<crate::infer::unit::EffectUnit>,
        mut state: EffectState,
    ) -> EffectState {
        let metadata = if let Some(selected) = self.types.facts.library_flow_calls.get(&site.call) {
            match self
                .external_metadata_for_callable(&selected.callable)
                .cloned()
            {
                Some(metadata) => Some(metadata),
                None => {
                    return self.incomplete_at(
                        site.span,
                        "selected library overload has no checked effect contract",
                        state,
                    );
                }
            }
        } else {
            self.external_reference_metadata(site.callee_expr).cloned()
        };
        if let Some(metadata) = metadata {
            match self.external_call_summary_from_metadata(&metadata, &site, &mut state, None) {
                Ok(Some(mut summary)) => {
                    self.specialize_filesystem_open_call(&site, &mut summary);
                    summary = match self.specialize_pty_call(site.call, summary) {
                        Ok(summary) => summary,
                        Err(error) => {
                            return self.incomplete_at(site.span, error.to_string(), state);
                        }
                    };
                    if summary.exits.is_some() {
                        state
                            .exits
                            .gaps
                            .remove(&crate::OutcomeAnalysisGap::ExternalCall(site.call));
                        self.note_call_outcomes(site.call, None, &summary, &mut state);
                    }
                    state.summary.seq_assign(&summary);
                    return state;
                }
                Ok(None) => {}
                Err(error) => {
                    return self.incomplete_at(
                        site.span,
                        format!("external call effect selector specialization failed: {error}"),
                        state,
                    );
                }
            }
        }
        if self.std_pure_support_call(site.callee_expr) {
            return state;
        }
        if self.pure_type_constructor_call(site.callee_expr) {
            return state;
        }
        if let Some(state) = self.std_memory_wrapper_call(site, state.clone()) {
            return state;
        }
        if let Some(state) = self.std_command_wrapper_call(site, state.clone()) {
            return state;
        }
        if let Some(summary) = self.std_flow_summary(site.call, site.callee_expr, site.span, &state)
        {
            state.summary.seq_assign(&summary);
            return state;
        }
        let agent_symbol = self
            .types
            .facts
            .expr_types
            .get(&site.callee_expr)
            .filter(|component| {
                self.types
                    .facts
                    .agent_signature(**component)
                    .and_then(|signature| signature.default_entry.as_ref())
                    .is_some_and(|entry| entry.method.is_none())
            })
            .and_then(|component| self.types.facts.agent_components.get(component))
            .copied();
        if let Some(symbol) = agent_symbol.or_else(|| self.callee_symbol(site.callee_expr))
            && let Some(symbol_data) = self.hir.symbols.get(symbol)
            && let SymbolDef::ImportAlias {
                path,
                origin: ImportAliasOrigin::SourceImport,
            } = &symbol_data.def
        {
            if path.first().is_some_and(|segment| segment == "std") {
                if let Some(decl) = self
                    .std_registry
                    .lookup_qualified(&path.iter().map(String::as_str).collect::<Vec<_>>())
                {
                    if std_decl_is_pure_call_support(&decl.decl) {
                        return state;
                    }
                    return self.reject_effect_state(
                        site.span,
                        "std import call target requires callable effect metadata",
                        state,
                    );
                }
            }
            match self.external_call_summary_for_path(path, &site, &mut state) {
                Ok(Some(summary)) => {
                    if summary.exits.is_some() {
                        state
                            .exits
                            .gaps
                            .remove(&crate::OutcomeAnalysisGap::ExternalCall(site.call));
                        self.note_call_outcomes(site.call, None, &summary, &mut state);
                    }
                    state.summary.seq_assign(&summary);
                    return state;
                }
                Ok(None) => {}
                Err(error) => {
                    return self.incomplete_at(
                        site.span,
                        format!("external call effect selector specialization failed: {error}"),
                        state,
                    );
                }
            }
            return self.reject_effect_state(
                site.span,
                "source import target requires checked effect facts",
                state,
            );
        }
        if let Some(item) = self.callee_symbol(site.callee_expr).and_then(|symbol| {
            self.hir
                .symbols
                .get(symbol)
                .and_then(|symbol| match symbol.def {
                    SymbolDef::Item { item } => Some(item),
                    _ => None,
                })
        }) {
            if let Some(summary) = self.summary_for_item_public_effects(item, site.span) {
                state.summary.seq_assign(&summary);
            }
        }
        state
    }

    pub(crate) fn std_pure_support_call(&self, callee: HirExprId) -> bool {
        let Some(path) = self.std_qualified_path_for_expr(callee) else {
            return false;
        };
        let Some(decl) = self
            .std_registry
            .lookup_qualified(&path.iter().map(String::as_str).collect::<Vec<_>>())
        else {
            return false;
        };
        if decl
            .intrinsic
            .as_ref()
            .is_some_and(|descriptor| descriptor.id.0 == etas_std::intrinsic::runtime::TOOL_INVOKE)
        {
            return false;
        }
        std_decl_is_pure_call_support(&decl.decl)
            || matches!(&decl.decl, StdDecl::Flow(flow)
                if flow.public_effects.is_empty()
                    && flow.public_effect_tail.is_none()
                    && flow.requested_actions.is_empty()
                    && flow.requested_action_tail.is_none())
    }

    pub(crate) fn partially_resolved_std_method_call(
        &mut self,
        site: CallSite<crate::infer::unit::EffectUnit>,
        mut state: EffectState,
    ) -> Option<EffectState> {
        let HirExpr::Path(path) = self.hir.exprs.get(site.callee_expr)? else {
            return None;
        };
        let ResolveResult::PartiallyResolved(partial) = &path.resolution else {
            return None;
        };
        if partial.reason != PartialResolutionReason::MemberRequiresTypeChecking {
            return None;
        }
        let (method, receiver_projection) = partial.remaining.split_last()?;
        let actions = match method.as_str() {
            "get" | "contains" | "keys" | "select" | "query" | "scan" | "related_to" => {
                Some(&[MEMORY_READ_ACTION][..])
            }
            "put" | "put_versioned" | "insert" | "update" | "delete" | "delete_versioned"
            | "clear" => Some(&[MEMORY_WRITE_ACTION][..]),
            "upsert" => Some(&[MEMORY_READ_ACTION, MEMORY_WRITE_ACTION][..]),
            _ => None,
        };
        if let Some(actions) = actions {
            let Some(prefix) = partial.resolved_prefix else {
                return Some(self.reject_effect_state(
                    site.span,
                    "std store method effect solving requires a resolved receiver prefix",
                    state,
                ));
            };
            let Some(arg) =
                self.memory_place_arg_for_symbol_projection(prefix, receiver_projection)
            else {
                return Some(self.reject_effect_state(
                    site.span,
                    "std store method effect solving requires checked memory place facts",
                    state,
                ));
            };
            for action in actions {
                self.apply_memory_action(&mut state, *action, arg.clone(), site.span);
            }
            return Some(state);
        }

        if self.types.facts.expr_types.contains_key(&site.call)
            && self.std_method_name_is_pure_support(method)
        {
            return Some(state);
        }
        None
    }

    pub(crate) fn std_method_call(
        &mut self,
        expr: HirExprId,
        span: Span,
        mut state: EffectState,
    ) -> EffectState {
        if let Some(fact) = self.types.facts.std_intrinsic_calls.get(&expr).cloned() {
            if fact.intrinsic == etas_std::intrinsic::runtime::TOOL_INVOKE {
                return match self.tool_invocation_summary(expr, span, &state) {
                    Ok(summary) => {
                        state.summary.seq_assign(&summary);
                        state
                    }
                    Err(error) => self.incomplete_at(span, error, state),
                };
            }
            if self
                .types
                .facts
                .checked_method_calls
                .get(&expr)
                .is_some_and(|method| {
                    matches!(
                        method.target,
                        etas_types::method::MethodTarget::Standard {
                            operation: etas_std::FlowSourceMethodOperation::CheckedIndex,
                            ..
                        }
                    )
                })
            {
                return if self.types.facts.index_facts.contains_key(&expr) {
                    state
                } else {
                    self.reject_effect_state(
                        span,
                        "checked index method has no index operation fact",
                        state,
                    )
                };
            }
            if self.method_receiver_type_missing(expr) {
                return self.reject_effect_state(
                    span,
                    "method effect propagation requires a checked receiver type fact",
                    state,
                );
            }
            let arguments_checked = match self.hir.exprs.get(expr) {
                Some(HirExpr::MethodCall { args, .. } | HirExpr::Call { args, .. }) => {
                    args.iter().all(|arg| {
                        let (HirArg::Positional(arg) | HirArg::Named { value: arg, .. }) = arg;
                        self.types
                            .facts
                            .expr_types
                            .get(arg)
                            .and_then(|ty| self.types.store.get(*ty))
                            .is_some()
                    })
                }
                _ => false,
            };
            if !arguments_checked
                || self
                    .types
                    .facts
                    .expr_types
                    .get(&expr)
                    .and_then(|ty| self.types.store.get(*ty))
                    .is_none()
            {
                return self.reject_effect_state(
                    span,
                    "checked intrinsic method requires checked argument and result type facts",
                    state,
                );
            }
            let Some(symbol) = self.std_registry.lookup_qualified(&fact.qualified_path) else {
                return self.reject_effect_state(
                    span,
                    "checked method has no standard descriptor",
                    state,
                );
            };
            let Some(descriptor) = symbol
                .intrinsic
                .as_ref()
                .filter(|descriptor| descriptor.id.0 == fact.intrinsic)
            else {
                return self.reject_effect_state(
                    span,
                    "checked method differs from its standard intrinsic identity",
                    state,
                );
            };
            let Some(flow) = self
                .std_registry
                .flow_declarations(symbol.id)
                .nth(fact.overload)
            else {
                return self.reject_effect_state(
                    span,
                    "checked method has no standard overload",
                    state,
                );
            };
            let actions = match descriptor.memory_access {
                IntrinsicMemoryAccess::None => None,
                IntrinsicMemoryAccess::ReadFirstArgStore => Some(&[MEMORY_READ_ACTION][..]),
                IntrinsicMemoryAccess::WriteFirstArgStore
                | IntrinsicMemoryAccess::WriteFirstArgIntent => Some(&[MEMORY_WRITE_ACTION][..]),
                IntrinsicMemoryAccess::ReadWriteFirstArgStore => {
                    Some(&[MEMORY_READ_ACTION, MEMORY_WRITE_ACTION][..])
                }
            };
            let mut signature = fact.signature;
            if let Some(actions) = actions {
                let receiver = match self
                    .checked_method_arguments(expr)
                    .ok()
                    .and_then(|args| args.first().copied())
                {
                    Some(receiver) => receiver,
                    None => {
                        return self.reject_effect_state(
                            span,
                            "checked memory method has no receiver ABI",
                            state,
                        );
                    }
                };
                let summary = match self.memory_action_alternatives(receiver, actions, span) {
                    Ok(summary) => summary,
                    Err(reason) => return self.reject_effect_state(span, reason, state),
                };
                state.summary.seq_assign(&summary);
                signature.requested_actions = Some(etas_types::EffectRowRef {
                    effects: Vec::new(),
                    tail: None,
                });
            }
            let summary = self.summary_from_std_signature(expr, flow, &signature, span);
            state.summary.seq_assign(&summary);
            return state;
        }
        if let Some(state) = self.std_conversation_method_call(expr, span, state.clone()) {
            return state;
        }
        if let Some(state) = self.std_store_method_call(expr, span, state.clone()) {
            return state;
        }
        if self.method_receiver_type_missing(expr) {
            return self.reject_effect_state(
                span,
                "method effect propagation requires a checked receiver type fact",
                state,
            );
        }
        if self.agent_run_source_import_target_missing(expr) {
            return self.reject_effect_state(
                span,
                "source import target requires checked effect facts",
                state,
            );
        }
        if let Some(summary) = self.agent_run_summary(expr, span) {
            state.summary.seq_assign(&summary);
        } else if self.is_agent_run_call(expr) {
            state = self.reject_effect_state(
                span,
                "agent run effect propagation requires a resolved agent receiver",
                state,
            );
        }
        state
    }

    fn std_conversation_method_call(
        &mut self,
        expr: HirExprId,
        span: Span,
        mut state: EffectState,
    ) -> Option<EffectState> {
        let HirExpr::MethodCall {
            receiver, method, ..
        } = self.hir.exprs.get(expr)?
        else {
            return None;
        };
        let (module_path, name) = self.std_import_path(*receiver)?;
        if module_path.as_slice() != ["std", "agent", "session"] || name != "Conversation" {
            return None;
        }
        let effect = match method.as_str() {
            "load" => self.session_memory_action("Memory.read"),
            _ => return None,
        };
        let Some(effect) = effect else {
            return Some(self.reject_effect_state(
                span,
                "std conversation method effect solving requires standard session memory action metadata",
                state,
            ));
        };
        self.apply_requested_action_to_summary_with_source(
            &mut state.summary,
            effect,
            span,
            ActionEventSource::StdIntrinsic,
        );
        Some(state)
    }

    fn session_memory_action(&self, action_name: &str) -> Option<Effect> {
        let action = self.registry.action_by_name(action_name)?;
        Some(Effect::AppliedAction(ActionInstanceRef {
            action,
            args: vec![EffectArgRef::Path(vec![
                "std".to_owned(),
                "agent".to_owned(),
                "session".to_owned(),
                "SessionId".to_owned(),
            ])],
        }))
    }

    fn std_store_method_call(
        &mut self,
        expr: HirExprId,
        span: Span,
        mut state: EffectState,
    ) -> Option<EffectState> {
        let HirExpr::MethodCall {
            receiver, method, ..
        } = self.hir.exprs.get(expr)?
        else {
            return None;
        };
        let actions = match method.as_str() {
            "get" | "contains" | "keys" | "select" | "query" | "scan" | "related_to" => {
                Some(&[MEMORY_READ_ACTION][..])
            }
            "put" | "put_versioned" | "insert" | "update" | "delete" | "delete_versioned"
            | "clear" => Some(&[MEMORY_WRITE_ACTION][..]),
            "upsert" => Some(&[MEMORY_READ_ACTION, MEMORY_WRITE_ACTION][..]),
            "limit" => return Some(state),
            _ => None,
        }?;
        let Some(receiver_ty) = self.types.facts.expr_types.get(receiver).copied() else {
            return Some(self.reject_effect_state(
                span,
                "std store method effect solving requires a checked receiver type fact",
                state,
            ));
        };
        if !matches!(
            self.types.store.get(receiver_ty),
            Some(Type::Store { .. } | Type::MemorySelection(_))
        ) {
            return None;
        }
        let summary = match self.memory_action_alternatives(*receiver, actions, span) {
            Ok(summary) => summary,
            Err(error) => return Some(self.reject_effect_state(span, error, state)),
        };
        state.summary.seq_assign(&summary);
        Some(state)
    }

    fn std_memory_wrapper_call(
        &mut self,
        site: CallSite<crate::infer::unit::EffectUnit>,
        mut state: EffectState,
    ) -> Option<EffectState> {
        let path = self.std_qualified_path_for_expr(site.callee_expr)?;
        let declaration = self
            .std_registry
            .lookup_qualified(&path.iter().map(String::as_str).collect::<Vec<_>>())?;
        let descriptor = declaration.intrinsic.as_ref()?;
        let actions = match descriptor.memory_access {
            IntrinsicMemoryAccess::None => return None,
            IntrinsicMemoryAccess::ReadFirstArgStore => &[MEMORY_READ_ACTION][..],
            IntrinsicMemoryAccess::WriteFirstArgStore
            | IntrinsicMemoryAccess::WriteFirstArgIntent => &[MEMORY_WRITE_ACTION][..],
            IntrinsicMemoryAccess::ReadWriteFirstArgStore => {
                &[MEMORY_READ_ACTION, MEMORY_WRITE_ACTION][..]
            }
        };
        let Some(HirExpr::Call { args, .. }) = self.hir.exprs.get(site.call) else {
            return Some(self.reject_effect_state(
                site.span,
                "std memory wrapper effect solving requires a receiver argument",
                state,
            ));
        };
        let Some(receiver) = args.first().and_then(arg_expr) else {
            return Some(self.reject_effect_state(
                site.span,
                "std memory wrapper effect solving requires a receiver argument",
                state,
            ));
        };
        let summary = match self.memory_action_alternatives(receiver, actions, site.span) {
            Ok(summary) => summary,
            Err(error) => return Some(self.reject_effect_state(site.span, error, state)),
        };
        state.summary.seq_assign(&summary);
        let Some(symbol) = self.callee_symbol(site.callee_expr) else {
            return Some(self.reject_effect_state(
                site.span,
                "memory intrinsic is missing its checked symbol",
                state,
            ));
        };
        let (StdDecl::Flow(flow), Some(SymbolTypeFact::Flow { signature })) = (
            &declaration.decl,
            self.type_symbols
                .symbol_fact(self.hir, &self.types.facts, symbol),
        ) else {
            return Some(self.reject_effect_state(
                site.span,
                "memory intrinsic is missing its checked flow signature",
                state,
            ));
        };
        if let Some(row) = &signature.effects {
            let Some(row) = self.specialize_std_effect_row(site.call, flow, row, site.span) else {
                state.mark_incomplete();
                return Some(state);
            };
            self.apply_public_row_to_summary(
                &mut state.summary,
                &self.row_from_type_ref(&row),
                site.span,
            );
        } else if !flow.public_effects.is_empty() {
            return Some(self.reject_effect_state(
                site.span,
                "memory intrinsic is missing its checked public effect row",
                state,
            ));
        }
        Some(state)
    }

    fn memory_action_alternatives(
        &self,
        receiver: HirExprId,
        actions: &[EffectActionId],
        span: Span,
    ) -> Result<crate::EffectSummary, String> {
        let origins = self.memory_place_args_for_expr(receiver)?;
        let mut alternatives = origins.into_iter().map(|origin| {
            let mut branch = EffectState::default();
            for action in actions {
                self.apply_memory_action(&mut branch, *action, origin.clone(), span);
            }
            branch.summary
        });
        let mut summary = alternatives
            .next()
            .ok_or_else(|| "memory operation has no checked resource origin".to_owned())?;
        for branch in alternatives {
            summary.join_branch(&branch);
        }
        Ok(summary)
    }

    fn apply_memory_action(
        &self,
        state: &mut EffectState,
        action: EffectActionId,
        arg: etas_types::EffectArgRef,
        span: Span,
    ) {
        let effect = Effect::AppliedAction(ActionInstanceRef {
            action: ActionRef {
                tag: MEMORY_TAG,
                action,
            },
            args: vec![arg],
        });
        self.apply_effect_to_summary_with_source(
            &mut state.summary,
            effect,
            span,
            ActionEventSource::StdIntrinsic,
        );
    }

    fn std_command_wrapper_call(
        &mut self,
        site: CallSite<crate::infer::unit::EffectUnit>,
        mut state: EffectState,
    ) -> Option<EffectState> {
        let (module_path, name) = self.std_import_path(site.callee_expr)?;
        if module_path.as_slice() != ["std", "host", "command"] || name != "run" {
            return None;
        }
        let Some(HirExpr::Call { args, .. }) = self.hir.exprs.get(site.call) else {
            return Some(self.reject_effect_state(
                site.span,
                "std command wrapper effect solving requires checked call arguments",
                state,
            ));
        };
        let Some(sandbox) = args.get(1).and_then(arg_expr) else {
            return Some(self.reject_effect_state(
                site.span,
                "std command wrapper effect solving requires a sandbox argument",
                state,
            ));
        };
        let Some(arg) = self.static_resource_path_arg_for_expr(sandbox) else {
            return Some(self.reject_effect_state(
                site.span,
                "std command wrapper effect solving requires checked sandbox value path facts",
                state,
            ));
        };
        let effect = Effect::AppliedAction(ActionInstanceRef {
            action: ActionRef {
                tag: COMMAND_TAG,
                action: COMMAND_RUN_ACTION,
            },
            args: vec![arg],
        });
        self.apply_requested_action_to_summary_with_source(
            &mut state.summary,
            effect,
            site.span,
            ActionEventSource::StdIntrinsic,
        );
        Some(state)
    }

    fn memory_place_args_for_expr(
        &self,
        expr: HirExprId,
    ) -> Result<Vec<etas_types::EffectArgRef>, String> {
        let Some(ty) = self.types.facts.expr_memory_places.get(&expr) else {
            let indirect = match self.hir.exprs.get(expr) {
                Some(HirExpr::Call { .. }) => true,
                Some(HirExpr::Path(path)) => match path.resolution {
                    ResolveResult::Resolved(symbol) => {
                        self.hir.symbols.get(symbol).is_some_and(|symbol| {
                            matches!(
                                symbol.def,
                                SymbolDef::Local { .. } | SymbolDef::Param { .. }
                            )
                        })
                    }
                    _ => false,
                },
                _ => false,
            };
            if !indirect {
                return Err("memory operation requires a checked memory place fact".into());
            }
            return self.memory_provenance.arguments(expr);
        };
        let Some(etas_types::Type::MemoryPlace(place)) = self.types.store.get(*ty) else {
            return Err("checked memory place fact has the wrong type".into());
        };
        Ok(vec![etas_types::EffectArgRef::Path(place.segments.clone())])
    }

    fn static_resource_path_arg_for_expr(
        &self,
        expr: HirExprId,
    ) -> Option<etas_types::EffectArgRef> {
        let HirExpr::Path(path) = self.hir.exprs.get(expr)? else {
            return None;
        };
        if let Some(segments) = self.canonical_static_resource_path_segments(path) {
            return Some(etas_types::EffectArgRef::Path(segments));
        }
        Some(etas_types::EffectArgRef::Path(
            path.segments
                .iter()
                .map(|segment| segment.name.to_string())
                .collect(),
        ))
    }

    fn std_import_path(&self, callee: HirExprId) -> Option<(Vec<String>, String)> {
        let symbol = self.callee_symbol(callee)?;
        let symbol = self.hir.symbols.get(symbol)?;
        let SymbolDef::ImportAlias { path, .. } = &symbol.def else {
            return None;
        };
        let (name, module_path) = path.split_last()?;
        Some((module_path.to_vec(), name.clone()))
    }

    pub(super) fn std_qualified_path_for_expr(&self, expr: HirExprId) -> Option<Vec<String>> {
        let HirExpr::Path(path) = self.hir.exprs.get(expr)? else {
            return None;
        };
        match &path.resolution {
            ResolveResult::Resolved(symbol) => {
                let symbol = self.hir.canonical_source_symbol(*symbol)?;
                let symbol = self.hir.symbols.get(symbol)?;
                let SymbolDef::ImportAlias { path, .. } = &symbol.def else {
                    return None;
                };
                path.first()
                    .is_some_and(|segment| segment == "std")
                    .then(|| path.clone())
            }
            ResolveResult::PartiallyResolved(partial)
                if partial.reason == PartialResolutionReason::MemberRequiresTypeChecking =>
            {
                let symbol = self.hir.canonical_source_symbol(partial.resolved_prefix?)?;
                let symbol = self.hir.symbols.get(symbol)?;
                let SymbolDef::ImportAlias { path, .. } = &symbol.def else {
                    return None;
                };
                if path.first().is_none_or(|segment| segment != "std") {
                    return None;
                }
                let mut qualified = path.clone();
                qualified.extend(partial.remaining.iter().cloned());
                Some(qualified)
            }
            _ => None,
        }
    }

    fn std_method_name_is_pure_support(&self, method: &str) -> bool {
        self.std_registry.symbols().any(|symbol| {
            symbol.name == method
                && matches!(
                    &symbol.decl,
                    StdDecl::Flow(flow)
                        if flow.public_effects.is_empty()
                            && flow.public_effect_tail.is_none()
                            && flow.requested_actions.is_empty()
                            && flow.requested_action_tail.is_none()
                )
        })
    }

    fn memory_place_arg_for_symbol_projection(
        &self,
        symbol: etas_hir::SymbolId,
        projection: &[String],
    ) -> Option<etas_types::EffectArgRef> {
        let ty = self.symbol_value_type(symbol)?;
        let mut segments = match self.types.store.get(ty)? {
            Type::MemoryPlace(place) => place.segments.clone(),
            Type::MemoryRegion(_)
            | Type::ResourceHandle(etas_types::ResourceHandleType::MemoryRegion { .. }) => {
                self.canonical_symbol_path(symbol)?
            }
            _ => return None,
        };
        segments.extend(projection.iter().cloned());
        Some(etas_types::EffectArgRef::Path(segments))
    }

    fn canonical_symbol_path(&self, symbol: etas_hir::SymbolId) -> Option<Vec<String>> {
        self.hir
            .declaration_path(self.hir.canonical_source_symbol(symbol)?)
    }

    fn method_receiver_type_missing(&self, expr: HirExprId) -> bool {
        let Some(HirExpr::MethodCall { receiver, .. } | HirExpr::SpecMethodCall { receiver, .. }) =
            self.hir.exprs.get(expr)
        else {
            return false;
        };
        !self.types.facts.expr_types.contains_key(receiver)
    }

    fn is_agent_run_call(&self, expr: HirExprId) -> bool {
        matches!(
            self.hir.exprs.get(expr),
            Some(HirExpr::MethodCall { method, .. }) if method == "run"
        )
    }

    fn agent_run_source_import_target_missing(&self, expr: HirExprId) -> bool {
        let Some(HirExpr::MethodCall {
            receiver, method, ..
        }) = self.hir.exprs.get(expr)
        else {
            return false;
        };
        if method != "run" {
            return false;
        }
        let Some(HirExpr::Path(path)) = self.hir.exprs.get(*receiver) else {
            return false;
        };
        let ResolveResult::Resolved(symbol) = path.resolution else {
            return false;
        };
        let Some(symbol) = self.hir.symbols.get(symbol) else {
            return false;
        };
        let SymbolDef::ImportAlias {
            origin: ImportAliasOrigin::SourceImport,
            ..
        } = &symbol.def
        else {
            return false;
        };
        self.agent_item_for_receiver(*receiver).is_none()
    }

    fn agent_run_summary(&self, expr: HirExprId, span: Span) -> Option<crate::EffectSummary> {
        let HirExpr::MethodCall {
            receiver, method, ..
        } = self.hir.exprs.get(expr)?
        else {
            return None;
        };
        if method != "run" {
            return None;
        }
        let item = self.agent_item_for_receiver(*receiver)?;
        self.summary_for_agent_call(item, span)
    }

    fn agent_item_for_receiver(&self, receiver: HirExprId) -> Option<HirItemId> {
        let HirExpr::Path(path) = self.hir.exprs.get(receiver)? else {
            return None;
        };
        let ResolveResult::Resolved(symbol) = path.resolution else {
            return None;
        };
        let item = self.source_item_for_symbol(symbol)?;
        matches!(self.hir.items.get(item), Some(HirItem::Agent(_))).then_some(item)
    }

    pub(crate) fn std_flow_summary(
        &mut self,
        call: HirExprId,
        callee: HirExprId,
        span: Span,
        state: &EffectState,
    ) -> Option<crate::EffectSummary> {
        if self
            .types
            .facts
            .std_intrinsic_calls
            .get(&call)
            .is_some_and(|fact| fact.intrinsic == etas_std::intrinsic::runtime::TOOL_INVOKE)
        {
            return Some(match self.tool_invocation_summary(call, span, state) {
                Ok(summary) => summary,
                Err(error) => {
                    self.incomplete_at(span, error, EffectState::default())
                        .summary
                }
            });
        }
        let selected = self.types.facts.std_intrinsic_calls.get(&call);
        let path = selected
            .map(|fact| fact.qualified_path.clone())
            .or_else(|| self.std_qualified_path_for_expr(callee))?;
        let symbol = self.callee_symbol(callee);
        let decl = self
            .std_registry
            .lookup_qualified(&path.iter().map(String::as_str).collect::<Vec<_>>())?;
        let StdDecl::Flow(_) = &decl.decl else {
            return None;
        };
        if selected.is_none() && self.std_registry.flow_declarations(decl.id).count() > 1 {
            return Some(
                self.reject_effect_state(
                    span,
                    "overloaded standard call is missing its checked signature selection",
                    EffectState::default(),
                )
                .summary,
            );
        }
        let overload = selected.map_or(0, |fact| fact.overload);
        let Some(flow) = self.std_registry.flow_declarations(decl.id).nth(overload) else {
            return Some(
                self.reject_effect_state(
                    span,
                    "checked standard call names an absent overload",
                    EffectState::default(),
                )
                .summary,
            );
        };
        if self
            .types
            .facts
            .generic_instantiations
            .get(&call)
            .is_some_and(|fact| {
                !fact.effect_row_bindings.is_empty()
                    || !fact.deferred_effect_row_obligations.is_empty()
            })
            && let Err(error) = self.checked_call_generic_values(call, state)
        {
            return Some(
                self.reject_effect_state(span, error.to_string(), state.clone())
                    .summary,
            );
        }
        let mut summary = match decl
            .intrinsic
            .as_ref()
            .map(|descriptor| &descriptor.lowering)
        {
            Some(etas_std::LoweringHint::ForwardAction { stable_id }) => {
                self.summary_from_std_action_forwarder(call, symbol, flow, *stable_id, span)
            }
            Some(etas_std::LoweringHint::DefaultAction { stable_id, .. }) => {
                let mut summary =
                    self.summary_from_std_action_forwarder(call, symbol, flow, *stable_id, span);
                if let Err(reason) = self.record_std_action_call(
                    call,
                    decl.intrinsic.as_ref().map(|intrinsic| intrinsic.id.0),
                    &summary,
                ) {
                    self.diagnostics.push(Diagnostic::effect_check(
                        EffectDiagnosticCode::IncompleteEffectFacts,
                        span,
                        reason,
                    ));
                    summary.support = crate::InterpreterSupport::Rejected(
                        crate::FrontendRejectionReason::UnresolvedEffect,
                    );
                }
                summary
            }
            Some(etas_std::LoweringHint::Task(etas_std::StdTaskIntrinsic::Await)) => {
                let mut summary = self.summary_from_std_flow(call, symbol, flow, span);
                summary
                    .action_trace
                    .seq_assign(crate::ActionTraceDomain::TaskAwait { task_site: call });
                if let Err(reason) = self.record_std_action_call(
                    call,
                    decl.intrinsic.as_ref().map(|intrinsic| intrinsic.id.0),
                    &summary,
                ) {
                    self.diagnostics.push(Diagnostic::effect_check(
                        EffectDiagnosticCode::IncompleteEffectFacts,
                        span,
                        reason,
                    ));
                    summary.support = crate::InterpreterSupport::Rejected(
                        crate::FrontendRejectionReason::UnresolvedEffect,
                    );
                }
                summary
            }
            Some(etas_std::LoweringHint::Task(
                operation @ (etas_std::StdTaskIntrinsic::Run | etas_std::StdTaskIntrinsic::Start),
            )) => {
                let mut summary = self.summary_from_std_flow(call, symbol, flow, span);
                let argument = match operation {
                    etas_std::StdTaskIntrinsic::Run => "body",
                    etas_std::StdTaskIntrinsic::Start => "job",
                    _ => unreachable!("matched run or start"),
                };
                let Some(HirExpr::Call { args, .. }) = self.hir.exprs.get(call) else {
                    return Some(
                        self.reject_effect_state(
                            span,
                            format!("task {operation:?} requires a checked {argument} argument"),
                            state.clone(),
                        )
                        .summary,
                    );
                };
                let Some(job) = args.first().and_then(arg_expr) else {
                    return Some(
                        self.reject_effect_state(
                            span,
                            format!("task {operation:?} requires a checked {argument} argument"),
                            state.clone(),
                        )
                        .summary,
                    );
                };
                match self.latent_summary_for_expr(state, job, argument) {
                    Ok(mut job) => {
                        if *operation == etas_std::StdTaskIntrinsic::Start {
                            job.action_trace = crate::ActionTraceDomain::TaskStart {
                                task_site: call,
                                body: Box::new(job.action_trace),
                            };
                        }
                        summary.seq_assign(&job);
                    }
                    Err(error) => {
                        return Some(
                            self.reject_effect_state(span, error.to_string(), state.clone())
                                .summary,
                        );
                    }
                }
                summary
            }
            Some(etas_std::LoweringHint::ActionReducer {
                reducer, stable_id, ..
            }) => {
                // The reducer can fail independently of the default read handler
                // (limit/deadline). Its public row must survive action handling.
                let summary = self.summary_from_std_flow(call, symbol, flow, span);
                let mut summary = match reducer {
                    etas_std::StdActionReducer::ReadUntilLimit { .. } => summary.repeated(),
                    etas_std::StdActionReducer::BoundedFileRead { .. }
                    | etas_std::StdActionReducer::BoundedDirectoryList { .. } => {
                        self.separate_reducer_default_effects(summary, call, flow, *stable_id, span)
                    }
                };
                if let Err(reason) = self.record_std_action_call(
                    call,
                    decl.intrinsic.as_ref().map(|intrinsic| intrinsic.id.0),
                    &summary,
                ) {
                    self.diagnostics.push(Diagnostic::effect_check(
                        EffectDiagnosticCode::IncompleteEffectFacts,
                        span,
                        reason,
                    ));
                    summary.support = crate::InterpreterSupport::Rejected(
                        crate::FrontendRejectionReason::UnresolvedEffect,
                    );
                }
                summary
            }
            _ => self.summary_from_std_flow(call, symbol, flow, span),
        };
        if let Some(intrinsic) = &decl.intrinsic {
            match intrinsic.runtime_requirement {
                IntrinsicRuntimeRequirement::None => {}
                IntrinsicRuntimeRequirement::Checkpoint => {
                    summary.require_runtime(crate::RuntimeRequirementReason::Checkpoint);
                }
                IntrinsicRuntimeRequirement::TaskScheduler => {
                    summary.require_runtime(crate::RuntimeRequirementReason::TaskScheduler);
                }
            }
        }
        Some(summary)
    }

    fn separate_reducer_default_effects(
        &mut self,
        mut summary: crate::EffectSummary,
        call: HirExprId,
        flow: &etas_std::FlowDecl,
        stable_id: u32,
        span: Span,
    ) -> crate::EffectSummary {
        let result = (|| {
            let action = self.std_registry.symbols().find(|symbol|
                matches!(&symbol.decl, StdDecl::EffectAction(action) if action.stable_id == Some(stable_id)))
                .ok_or("reducer has no canonical std action")?;
            let signature = self
                .types
                .facts
                .qualified_action_signatures
                .get(&action.qualified_path.join("."))
                .ok_or("reducer has no checked action signature")?;
            let produced = signature
                .default_handler_effects
                .as_ref()
                .ok_or("reducer has no checked default-handler row")?
                .clone();
            let produced = self
                .specialize_std_effect_row(call, flow, &produced, span)
                .ok_or("reducer default-handler row could not be instantiated")?;
            let produced = self.specialize_solved_std_row(call, self.row_from_type_ref(&produced));
            let action = {
                let mut actions = summary.requested_actions.effects.iter();
                let action = actions
                    .next()
                    .cloned()
                    .ok_or("reducer has no checked requested action")?;
                if actions.next().is_some() {
                    return Err("reducer must request exactly one checked action");
                }
                action
            };
            for effect in produced.effects.iter() {
                summary.remove_escaping_effect(effect);
            }
            summary.record_default_handler_effects(action, produced)
        })();
        if let Err(reason) = result {
            self.diagnostics.push(Diagnostic::effect_check(
                EffectDiagnosticCode::IncompleteEffectFacts,
                span,
                reason,
            ));
            summary.support = crate::InterpreterSupport::Rejected(
                crate::FrontendRejectionReason::UnresolvedEffect,
            );
        }
        summary
    }

    fn summary_from_std_flow(
        &mut self,
        call: HirExprId,
        symbol: Option<etas_hir::SymbolId>,
        flow: &etas_std::FlowDecl,
        span: Span,
    ) -> crate::EffectSummary {
        let Some(signature) = self.checked_std_flow_signature(call, symbol) else {
            self.diagnostics.push(Diagnostic::effect_check(
                EffectDiagnosticCode::IncompleteEffectFacts,
                span,
                format!(
                    "standard library flow `{}` requires checked std flow signature facts",
                    flow.name
                ),
            ));
            return crate::EffectSummary::local();
        };
        self.summary_from_std_signature(call, flow, &signature, span)
    }

    fn summary_from_std_signature(
        &mut self,
        call: HirExprId,
        flow: &etas_std::FlowDecl,
        signature: &etas_types::CallableSignature,
        span: Span,
    ) -> crate::EffectSummary {
        let mut summary = crate::EffectSummary::local();
        if let Some(row) = &signature.effects {
            let Some(row) = self.specialize_std_effect_row(call, flow, row, span) else {
                return summary;
            };
            let row = self.specialize_solved_std_row(call, self.row_from_type_ref(&row));
            self.apply_public_row_to_summary(&mut summary, &row, span);
        }
        let Some(requested_actions) = &signature.requested_actions else {
            if !flow.requested_actions.is_empty() {
                self.diagnostics.push(Diagnostic::effect_check(
                    EffectDiagnosticCode::IncompleteEffectFacts,
                    span,
                    format!(
                        "standard library flow `{}` requires checked requested-action facts",
                        flow.name
                    ),
                ));
            }
            return summary;
        };
        let Some(requested_actions) =
            self.specialize_std_effect_row(call, flow, requested_actions, span)
        else {
            return summary;
        };
        let requested_actions =
            self.specialize_solved_std_row(call, self.row_from_type_ref(&requested_actions));
        for action_ref in requested_actions.effects.iter().cloned() {
            self.apply_requested_action_to_summary_with_source(
                &mut summary,
                action_ref,
                span,
                crate::ActionEventSource::StdIntrinsic,
            );
        }
        summary
    }

    fn summary_from_std_action_forwarder(
        &mut self,
        call: HirExprId,
        symbol: Option<etas_hir::SymbolId>,
        flow: &etas_std::FlowDecl,
        action_id: u32,
        span: Span,
    ) -> crate::EffectSummary {
        let mut summary = crate::EffectSummary {
            support: crate::InterpreterSupport::Rejected(
                crate::FrontendRejectionReason::UnresolvedEffect,
            ),
            ..crate::EffectSummary::local()
        };
        let Some(action) = self
            .registry
            .standard_action(crate::EffectActionId(action_id))
            .filter(|action| action.has_default_handler)
        else {
            self.diagnostics.push(Diagnostic::effect_check(
                EffectDiagnosticCode::IncompleteEffectFacts,
                span,
                "standard forwarder requires a checked default action descriptor",
            ));
            return summary;
        };
        let target = crate::ActionRef {
            tag: action.owner,
            action: action.id,
        };
        let Some(signature) = self.checked_std_flow_signature(call, symbol) else {
            self.diagnostics.push(Diagnostic::effect_check(
                EffectDiagnosticCode::IncompleteEffectFacts,
                span,
                "standard action forwarder has no checked callable signature",
            ));
            return summary;
        };
        let requested = signature
            .requested_actions
            .as_ref()
            .and_then(|row| self.specialize_std_effect_row(call, flow, row, span))
            .and_then(|row| {
                let row = self.specialize_solved_std_row(call, self.row_from_type_ref(&row));
                (row.open.is_none() && row.effects.len() == 1)
                    .then(|| row.effects.iter().next().cloned())
                    .flatten()
            });
        let effect = match requested {
            Some(effect)
                if match &effect {
                    crate::Effect::Action(action) => *action == target,
                    crate::Effect::AppliedAction(instance) => instance.action == target,
                    _ => false,
                } =>
            {
                effect
            }
            _ => {
                self.diagnostics.push(Diagnostic::effect_check(
                    EffectDiagnosticCode::IncompleteEffectFacts,
                    span,
                    "standard action forwarder has no matching checked requested-action row",
                ));
                return summary;
            }
        };
        let produced = match (&signature.effects, flow.public_effects.is_empty()) {
            (Some(row), _) => {
                let Some(row) = self.specialize_std_effect_row(call, flow, row, span) else {
                    return summary;
                };
                let Some(effects) = row
                    .effects
                    .iter()
                    .map(|effect| self.effect_from_type_ref(effect))
                    .collect::<Option<Vec<_>>>()
                else {
                    self.diagnostics.push(Diagnostic::effect_check(
                        EffectDiagnosticCode::IncompleteEffectFacts,
                        span,
                        "standard default handler row contains an unresolved effect",
                    ));
                    return summary;
                };
                self.specialize_solved_std_row(
                    call,
                    crate::EffectRow {
                        effects: effects.into_iter().collect(),
                        open: row.tail.as_deref().map(crate::effect_var_id_from_name),
                    },
                )
            }
            (None, true) => crate::EffectRow::empty(),
            (None, false) => {
                self.diagnostics.push(Diagnostic::effect_check(
                    EffectDiagnosticCode::IncompleteEffectFacts,
                    span,
                    "standard default handler has no checked produced-effect row",
                ));
                return summary;
            }
        };
        summary.support = crate::InterpreterSupport::LocalOnly;
        self.apply_requested_action_to_summary_with_source(
            &mut summary,
            effect.clone(),
            span,
            crate::ActionEventSource::StdIntrinsic,
        );
        summary.handler_requests = match self.checked_request_instance(
            call,
            effect.clone(),
            &signature.generic_params,
            &signature.params,
            signature.output,
        ) {
            Ok(request) => request,
            Err(error) => {
                self.diagnostics.push(Diagnostic::effect_check(
                    EffectDiagnosticCode::IncompleteEffectFacts,
                    span,
                    error.to_string(),
                ));
                summary.support = crate::InterpreterSupport::Rejected(
                    crate::FrontendRejectionReason::UnresolvedEffect,
                );
                crate::RequestInstantiationSummary::Unavailable
            }
        };
        if let Err(reason) = summary.record_default_handler_effects(effect, produced) {
            self.diagnostics.push(Diagnostic::effect_check(
                EffectDiagnosticCode::IncompleteEffectFacts,
                span,
                reason,
            ));
        }
        summary
    }

    fn checked_std_flow_signature(
        &self,
        call: HirExprId,
        symbol: Option<etas_hir::SymbolId>,
    ) -> Option<etas_types::CallableSignature> {
        if let Some(fact) = self.types.facts.std_intrinsic_calls.get(&call) {
            return Some(fact.signature.clone());
        }
        match self
            .type_symbols
            .symbol_fact(self.hir, &self.types.facts, symbol?)?
        {
            SymbolTypeFact::Flow { signature } => Some(signature.clone()),
            _ => None,
        }
    }

    fn specialize_std_effect_row(
        &mut self,
        call: HirExprId,
        flow: &etas_std::FlowDecl,
        row: &etas_types::EffectRowRef,
        span: Span,
    ) -> Option<etas_types::EffectRowRef> {
        let generic_names = flow
            .type_params
            .iter()
            .map(|param| param.name.clone())
            .collect::<std::collections::BTreeSet<_>>();
        if generic_names.is_empty() {
            return Some(row.clone());
        }
        let fact = self.types.facts.generic_instantiations.get(&call);
        let bindings = fact
            .map(|fact| {
                fact.type_bindings
                    .iter()
                    .map(|(name, ty)| (name.clone(), *ty))
                    .collect::<std::collections::HashMap<_, _>>()
            })
            .unwrap_or_default();
        let mut specialized = row.clone();
        for effect in &mut specialized.effects {
            for arg in &mut effect.args {
                let etas_types::EffectArgRef::Type(ty) = arg else {
                    continue;
                };
                let mut references_generic = false;
                for name in &generic_names {
                    let contains = match etas_types::type_contains_named_param(
                        &self.types.store,
                        *ty,
                        name,
                    ) {
                        Ok(contains) => contains,
                        Err(error) => {
                            self.diagnostics.push(Diagnostic::effect_check(
                                EffectDiagnosticCode::IncompleteEffectFacts,
                                span,
                                format!(
                                    "standard library flow `{}` has invalid checked selector type facts: {error}",
                                    flow.name
                                ),
                            ));
                            return None;
                        }
                    };
                    if !contains {
                        continue;
                    }
                    references_generic = true;
                    if !bindings.contains_key(name) {
                        self.diagnostics.push(Diagnostic::effect_check(
                            EffectDiagnosticCode::IncompleteEffectFacts,
                            span,
                            format!(
                                "standard library flow `{}` requires checked generic instantiation for `{name}`",
                                flow.name
                            ),
                        ));
                        return None;
                    }
                }
                if !references_generic {
                    continue;
                }
                *ty = match etas_types::substitute_named_params_in_store(
                    &self.types.store,
                    *ty,
                    &bindings,
                ) {
                    Ok(specialized) => specialized,
                    Err(error) => {
                        self.diagnostics.push(Diagnostic::effect_check(
                            EffectDiagnosticCode::IncompleteEffectFacts,
                            span,
                            format!(
                                "standard library flow `{}` selector specialization requires complete checked type facts: {error}",
                                flow.name
                            ),
                        ));
                        return None;
                    }
                };
            }
        }
        Some(specialized)
    }

    fn specialize_solved_std_row(
        &self,
        call: HirExprId,
        mut row: crate::EffectRow,
    ) -> crate::EffectRow {
        let Some(open) = row.open else {
            return row;
        };
        self.read_expr_owner(call);
        let rows = self.generic_effect_rows.borrow();
        let Some((_, binding)) = rows
            .get(&call)
            .into_iter()
            .flatten()
            .find(|(name, _)| crate::effect_var_id_from_name(name) == open)
        else {
            return row;
        };
        row.effects.union_assign(&binding.effects);
        row.open = binding.open;
        row
    }

    pub(crate) fn type_id_for_external_effect_path(&self, path: &[String]) -> Option<TypeId> {
        if path.len() == 1 && !self.is_standard_type_name(path.first()?) {
            return None;
        }
        if let Some(ty) = self.type_id_for_symbol_effect_path(path) {
            return Some(ty);
        }
        let qualified = path.join(".");
        let mut matches = self
            .types
            .store
            .iter()
            .filter_map(|(id, ty)| {
                let name = type_effect_name(ty)?;
                (name == qualified).then_some(id)
            })
            .collect::<Vec<_>>();
        matches.sort();
        matches.dedup();
        if matches.len() == 1 {
            Some(matches[0])
        } else {
            None
        }
    }

    fn is_standard_type_name(&self, name: &str) -> bool {
        self.std_registry
            .symbols()
            .any(|symbol| symbol.name == name && matches!(&symbol.decl, StdDecl::Type(_)))
    }

    fn type_id_for_symbol_effect_path(&self, path: &[String]) -> Option<TypeId> {
        if path.len() < 2 {
            return None;
        }
        let mut matches = self
            .hir
            .symbols
            .iter()
            .filter_map(|symbol| {
                let SymbolDef::ImportAlias {
                    path: alias_path, ..
                } = &symbol.def
                else {
                    return None;
                };
                if alias_path != path {
                    return None;
                }
                match self
                    .type_symbols
                    .symbol_fact(self.hir, &self.types.facts, symbol.id)?
                {
                    SymbolTypeFact::Type { constructor } => Some(TypeId(constructor.0)),
                    SymbolTypeFact::Value { ty }
                    | SymbolTypeFact::TopLevelLet { ty, .. }
                    | SymbolTypeFact::Param { ty }
                    | SymbolTypeFact::Local { ty, .. }
                    | SymbolTypeFact::Field { ty } => Some(*ty),
                    _ => None,
                }
            })
            .collect::<Vec<_>>();
        matches.sort();
        matches.dedup();
        if matches.len() == 1 {
            Some(matches[0])
        } else {
            None
        }
    }
}

fn std_decl_is_pure_call_support(decl: &StdDecl) -> bool {
    match decl {
        StdDecl::Value(_) | StdDecl::Requirement(_) => true,
        StdDecl::Type(ty) => matches!(
            ty.kind,
            TypeDeclKind::Struct
                | TypeDeclKind::Enum
                | TypeDeclKind::Wrapper
                | TypeDeclKind::Support
        ),
        StdDecl::Flow(_) | StdDecl::Effect(_) | StdDecl::EffectAction(_) | StdDecl::Tool(_) => {
            false
        }
    }
}

pub(super) fn type_effect_name(ty: &Type) -> Option<String> {
    match ty {
        Type::Primitive(primitive) => Some(primitive.source_name().to_owned()),
        Type::Enum(enum_ref) => Some(enum_ref.name.clone()),
        Type::Named(named) => Some(named.name.clone()),
        Type::Nominal(nominal) => Some(nominal.name.clone()),
        _ => None,
    }
}

fn arg_expr(arg: &HirArg) -> Option<HirExprId> {
    match arg {
        HirArg::Positional(expr) | HirArg::Named { value: expr, .. } => Some(*expr),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use etas_core::{SourceFile, SourceId, TextSize};
    use etas_hir::{HirExpr, lower_program};
    use etas_types::{
        EffectRef, GenericInstantiationFact, NamedTypeRef, NominalTypeRef, PrimitiveType,
        TypeConstructorId, TypeInterner, TypeOutput,
    };

    #[test]
    fn std_effect_row_recursively_specializes_nested_generic_selector() {
        let parsed = etas_syntax::parse_program(SourceFile::new(
            SourceId(0),
            None,
            "flow main() -> unit { helper(); return; }",
        ));
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let hir = etas_hir::HirRevision::try_new(lower_program(&parsed.value)).unwrap();
        let call = hir
            .exprs
            .iter()
            .find_map(|(id, expr)| matches!(expr, HirExpr::Call { .. }).then_some(id))
            .expect("test source should contain a call");

        let mut interner = TypeInterner::new();
        let param = interner.intern(Type::Named(NamedTypeRef {
            source_parameter: None,
            name: "T".to_owned(),
        }));
        let concrete_arg = interner.primitive(PrimitiveType::I32);
        let wrapper = interner.intern(Type::Nominal(NominalTypeRef {
            read_only_erased_view: false,
            name: "Wrapper".to_owned(),
            params: vec!["T".to_owned()],
            representation: None,
        }));
        let generic_selector = interner.intern(Type::Applied {
            constructor: TypeConstructorId(wrapper.0),
            args: vec![param],
        });
        let concrete_selector = interner.intern(Type::Applied {
            constructor: TypeConstructorId(wrapper.0),
            args: vec![concrete_arg],
        });
        let mut types = TypeOutput {
            store: interner.into_store().into(),
            ..TypeOutput::default()
        };
        std::sync::Arc::make_mut(&mut types.facts)
            .generic_instantiations
            .insert(
                call,
                GenericInstantiationFact {
                    type_bindings: vec![("T".to_owned(), concrete_arg)],
                    effect_row_bindings: Vec::new(),
                    deferred_effect_row_obligations: Vec::new(),
                },
            );
        let flow = etas_std::FlowDecl {
            name: "std.test.nested_selector".to_owned(),
            type_params: vec![etas_std::StdGenericParam::new("T")],
            params: Vec::new(),
            output: etas_std::StdType::parse("unit"),
            public_effects: Vec::new(),
            public_effect_tail: None,
            requested_actions: Vec::new(),
            requested_action_tail: None,
            source_method: None,
        };
        let row = etas_types::EffectRowRef {
            effects: vec![EffectRef {
                name: "Test.action".to_owned(),
                args: vec![EffectArgRef::Type(generic_selector)],
            }],
            tail: None,
        };
        let std_registry = etas_std::standard_registry();
        let registry = crate::EffectRegistry::with_standard_effects_from(&std_registry);
        let mut semantics = EffectSemantics::new(&hir, &types, &std_registry, &registry, &[], &[]);

        let specialized = semantics
            .specialize_std_effect_row(call, &flow, &row, Span::empty(SourceId(0), TextSize::ZERO))
            .expect("checked nested selector should specialize");

        assert_eq!(
            specialized.effects[0].args,
            vec![EffectArgRef::Type(concrete_selector)]
        );
        assert!(semantics.diagnostics.is_empty());
    }
}
