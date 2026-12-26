use std::collections::HashMap;

use etas_hir::{HirExpr, ImportAliasOrigin, ResolveResult, SymbolDef};
use etas_std::{FlowSourceMethodKind, StdDecl, StdRegistry, StdSymbol, StdType};

use crate::{
    CallableCandidate, CallableSignature, SymbolTypeFact, Type, TypeId,
    lower::std::{lower_std_symbol, lower_std_type},
    pipeline::{
        body::collect::expr::{
            callable_candidate_from_fact, raw_value_type_from_fact, value_type_from_fact,
        },
        context::BodyCollectContext,
    },
    substitute_named_params,
};

pub fn std_qualified_path_value_type<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    path: &etas_hir::ResolvedPath,
) -> Option<TypeId> {
    std_qualified_path_value_type_with_instantiation(ctx, path, true)
}

pub fn raw_std_qualified_path_value_type<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    path: &etas_hir::ResolvedPath,
) -> Option<TypeId> {
    std_qualified_path_value_type_with_instantiation(ctx, path, false)
}

fn std_qualified_path_value_type_with_instantiation<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    path: &etas_hir::ResolvedPath,
    instantiate_schematics: bool,
) -> Option<TypeId> {
    let segments = path
        .segments
        .iter()
        .map(|segment| segment.name.as_str())
        .collect::<Vec<_>>();
    if segments.first().copied() != Some("std") {
        return None;
    }
    let registry = ctx.ctx.std_registry.clone();
    let symbol = registry.lookup_qualified(&segments)?;
    let fact = lower_std_symbol(ctx.ctx, &registry, etas_hir::SymbolId(0), symbol);
    if instantiate_schematics {
        value_type_from_fact(ctx, fact)
    } else {
        raw_value_type_from_fact(ctx, fact)
    }
}

pub fn std_member_value_type<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    base: etas_hir::HirExprId,
    member: &str,
) -> Option<TypeId> {
    if let Some(ty) = std_source_type_member_value_type(ctx, base, member, true) {
        return Some(ty);
    }
    if let HirExpr::Path(path) = &ctx.ctx.hir.exprs[base]
        && let Some(ty) = std_qualified_member_value_type(ctx, path, member)
    {
        return Some(ty);
    }
    let base_symbol = match &ctx.ctx.hir.exprs[base] {
        HirExpr::Path(path) => match path.resolution {
            ResolveResult::Resolved(symbol) => symbol,
            _ => return None,
        },
        _ => return None,
    };
    let fact = std_member_fact(ctx, base_symbol, member)?;
    value_type_from_fact(ctx, fact)
}

fn std_qualified_member_value_type<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    path: &etas_hir::ResolvedPath,
    member: &str,
) -> Option<TypeId> {
    std_qualified_member_value_type_with_instantiation(ctx, path, member, true)
}

fn std_qualified_member_value_type_with_instantiation<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    path: &etas_hir::ResolvedPath,
    member: &str,
    instantiate_schematics: bool,
) -> Option<TypeId> {
    let mut segments = path
        .segments
        .iter()
        .map(|segment| segment.name.as_str())
        .collect::<Vec<_>>();
    if segments.first().copied() != Some("std") {
        return None;
    }
    segments.push(member);
    let registry = ctx.ctx.std_registry.clone();
    let symbol = registry.lookup_qualified(&segments)?;
    let fact = lower_std_symbol(ctx.ctx, &registry, etas_hir::SymbolId(0), symbol);
    if instantiate_schematics {
        value_type_from_fact(ctx, fact)
    } else {
        raw_value_type_from_fact(ctx, fact)
    }
}

pub fn std_member_value_type_for_symbol<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    base_symbol: etas_hir::SymbolId,
    member: &str,
) -> Option<TypeId> {
    if let Some(ty) = std_source_type_member_value_type_for_symbol(ctx, base_symbol, member, true) {
        return Some(ty);
    }
    let fact = std_member_fact(ctx, base_symbol, member)?;
    value_type_from_fact(ctx, fact)
}

pub fn raw_std_member_value_type_for_symbol<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    base_symbol: etas_hir::SymbolId,
    member: &str,
) -> Option<TypeId> {
    if let Some(ty) = std_source_type_member_value_type_for_symbol(ctx, base_symbol, member, false)
    {
        return Some(ty);
    }
    let fact = std_member_fact(ctx, base_symbol, member)?;
    raw_value_type_from_fact(ctx, fact)
}

fn std_method_candidate<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    registry: &StdRegistry,
    symbol: &StdSymbol,
    flow: &etas_std::FlowDecl,
    overload: usize,
    instantiate: bool,
) -> Option<CallableCandidate> {
    let scope = symbol.qualified_path.split_last().map(|(_, scope)| scope);
    let fact = SymbolTypeFact::Flow {
        signature: crate::lower::std::lower_std_flow_signature(ctx.ctx, registry, flow, scope),
    };
    let mut candidate = callable_candidate_from_fact(ctx, fact, instantiate)?;
    if flow
        .source_method
        .as_ref()
        .is_some_and(|method| method.operation == etas_std::FlowSourceMethodOperation::CheckedIndex)
    {
        candidate.operation = crate::CallableCandidateOperation::CheckedIndex {
            error: ctx.ctx.known_std_types().index_error,
        };
    }
    if (flow.source_method.is_none() && symbol.intrinsic.is_some())
        || flow.source_method.as_ref().is_some_and(|method| {
            method.operation == etas_std::FlowSourceMethodOperation::CheckedIntrinsic
                || (method.kind == FlowSourceMethodKind::TypeMember
                    && symbol.intrinsic.as_ref().is_some_and(|descriptor| {
                        matches!(descriptor.lowering, etas_std::LoweringHint::Collection(_))
                    }))
        })
    {
        let descriptor = symbol.intrinsic.as_ref()?;
        candidate.operation = crate::CallableCandidateOperation::StdIntrinsic {
            qualified_path: symbol.qualified_path.clone(),
            intrinsic: descriptor.id.0,
            overload,
            has_receiver: flow
                .source_method
                .as_ref()
                .is_some_and(|method| method.kind == FlowSourceMethodKind::ValueMethod),
        };
    }
    Some(candidate)
}

pub fn std_qualified_path_callable_signature<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    path: &etas_hir::ResolvedPath,
) -> Option<CallableSignature> {
    let segments = path
        .segments
        .iter()
        .map(|segment| segment.name.as_str())
        .collect::<Vec<_>>();
    if segments.first().copied() != Some("std") {
        return None;
    }
    let registry = ctx.ctx.std_registry.clone();
    let symbol = registry.lookup_qualified(&segments)?;
    std_symbol_callable_signature(ctx, &registry, symbol)
}

pub fn std_qualified_path_callable_candidate<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    path: &etas_hir::ResolvedPath,
    instantiate_schematics: bool,
) -> Option<CallableCandidate> {
    let segments = path
        .segments
        .iter()
        .map(|segment| segment.name.as_str())
        .collect::<Vec<_>>();
    if segments.first().copied() != Some("std") {
        return None;
    }
    let registry = ctx.ctx.std_registry.clone();
    let symbol = registry.lookup_qualified(&segments)?;
    let fact = lower_std_symbol(ctx.ctx, &registry, etas_hir::SymbolId(0), symbol);
    let mut candidate = callable_candidate_from_fact(ctx, fact, instantiate_schematics)?;
    if let Some(intrinsic) = &symbol.intrinsic {
        candidate.operation = crate::CallableCandidateOperation::StdIntrinsic {
            qualified_path: symbol.qualified_path.clone(),
            intrinsic: intrinsic.id.0,
            overload: 0,
            has_receiver: false,
        };
    }
    Some(candidate)
}

pub fn std_member_callable_signature_for_symbol<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    base_symbol: etas_hir::SymbolId,
    member: &str,
) -> Option<CallableSignature> {
    let registry = ctx.ctx.std_registry.clone();
    let base_std_symbol = std_type_symbol_for_hir_symbol(ctx, &registry, base_symbol)?;
    let member_symbol = registry.symbols().find(|symbol| {
        std_symbol_is_type_member_candidate(symbol, member)
            && std_source_method_receiver_matches(symbol, base_std_symbol)
    })?;
    std_symbol_callable_signature(ctx, &registry, member_symbol)
}

pub fn std_type_member_candidates_for_symbol<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    base_symbol: etas_hir::SymbolId,
    member: &str,
    instantiate_schematics: bool,
) -> Vec<CallableCandidate> {
    let registry = ctx.ctx.std_registry.clone();
    let Some(receiver) = std_type_symbol_for_hir_symbol(ctx, &registry, base_symbol) else {
        return Vec::new();
    };
    registry
        .symbols()
        .filter(|symbol| {
            std_symbol_is_type_member_candidate(symbol, member)
                && std_source_method_receiver_matches(symbol, receiver)
        })
        .flat_map(|symbol| {
            registry
                .flow_declarations(symbol.id)
                .enumerate()
                .filter_map(|(overload, flow)| {
                    std_method_candidate(
                        ctx,
                        &registry,
                        symbol,
                        flow,
                        overload,
                        instantiate_schematics,
                    )
                })
                .collect::<Vec<_>>()
        })
        .collect()
}

pub(super) fn resolved_std_callee<'a, E>(
    ctx: &BodyCollectContext<'_, '_, E>,
    registry: &'a StdRegistry,
    callee: etas_hir::HirExprId,
) -> Option<&'a StdSymbol> {
    let HirExpr::Path(path) = &ctx.ctx.hir.exprs[callee] else {
        return None;
    };
    if path
        .segments
        .first()
        .is_some_and(|segment| segment.name == "std")
    {
        let qualified = path
            .segments
            .iter()
            .map(|segment| segment.name.as_str())
            .collect::<Vec<_>>();
        return registry.lookup_qualified(&qualified);
    }
    match &path.resolution {
        ResolveResult::Resolved(symbol) => {
            let symbol = ctx
                .ctx
                .symbols
                .canonical_symbol(ctx.ctx.hir, *symbol)
                .unwrap_or(*symbol);
            let SymbolDef::ImportAlias { path, .. } = &ctx.ctx.hir.symbols.get(symbol)?.def else {
                return None;
            };
            registry.lookup_qualified(path)
        }
        ResolveResult::PartiallyResolved(partial) => {
            let prefix = ctx.ctx.hir.symbols.get(partial.resolved_prefix?)?;
            let SymbolDef::ImportAlias { path, .. } = &prefix.def else {
                return None;
            };
            let mut qualified = path.clone();
            qualified.extend(partial.remaining.iter().cloned());
            registry.lookup_qualified(&qualified)
        }
        _ => None,
    }
}

pub(super) fn std_call_candidates<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    callee: etas_hir::HirExprId,
    args: &[etas_hir::HirArg],
) -> Option<Vec<CallableCandidate>> {
    let registry = ctx.ctx.std_registry.clone();
    let symbol = resolved_std_callee(ctx, &registry, callee)?;
    let scoped_source = super::agent_context::is_scoped_flow(symbol)
        && registry.flow_body_binding(symbol.id, 0).is_some();
    if !scoped_source && registry.flow_declarations(symbol.id).count() < 2 {
        return None;
    }
    let names = args
        .iter()
        .map(|arg| match arg {
            etas_hir::HirArg::Positional(_) => None,
            etas_hir::HirArg::Named { label, .. } => Some(label.name.to_string()),
        })
        .collect::<Vec<_>>();
    let mut candidates = Vec::new();
    for (overload, flow) in registry.flow_declarations(symbol.id).enumerate() {
        let (signature, operation) =
            if let Some(binding) = registry.flow_body_binding(symbol.id, overload) {
                let facts = ctx
                    .ctx
                    .signature_base
                    .map_or(&ctx.ctx.signature_facts, |base| &base.facts);
                let signature = facts
                    .library_callable_signatures
                    .get(&binding.callable)?
                    .clone();
                let interface = signature.parameter_interface.as_ref()?;
                let Ok(arguments) = crate::ArgumentBinding::bind(interface, &names) else {
                    continue;
                };
                let operation = crate::CallableCandidateOperation::LibraryFlow {
                    symbol: symbol.id,
                    overload,
                    callable: binding.callable.clone(),
                    arguments,
                };
                (signature, operation)
            } else {
                let descriptor = symbol.intrinsic.as_ref()?;
                let signature = crate::lower::std::lower_std_flow_signature(
                    ctx.ctx,
                    &registry,
                    flow,
                    symbol.qualified_path.split_last().map(|(_, scope)| scope),
                );
                (
                    signature,
                    crate::CallableCandidateOperation::StdIntrinsic {
                        qualified_path: symbol.qualified_path.clone(),
                        intrinsic: descriptor.id.0,
                        overload,
                        has_receiver: false,
                    },
                )
            };
        let mut candidate =
            callable_candidate_from_fact(ctx, SymbolTypeFact::Flow { signature }, true)?;
        candidate.operation = operation;
        candidates.push(candidate);
    }
    Some(candidates)
}

pub fn std_member_callable_signature<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    base: etas_hir::HirExprId,
    member: &str,
) -> Option<CallableSignature> {
    let HirExpr::Path(path) = &ctx.ctx.hir.exprs[base] else {
        return None;
    };
    if let ResolveResult::Resolved(symbol) = path.resolution
        && let Some(signature) = std_member_callable_signature_for_symbol(ctx, symbol, member)
    {
        return Some(signature);
    }
    let mut segments = path
        .segments
        .iter()
        .map(|segment| segment.name.as_str())
        .collect::<Vec<_>>();
    if segments.first().copied() != Some("std") {
        return None;
    }
    segments.push(member);
    let registry = ctx.ctx.std_registry.clone();
    let symbol = registry.lookup_qualified(&segments)?;
    std_symbol_callable_signature(ctx, &registry, symbol)
}

fn std_symbol_callable_signature<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    registry: &StdRegistry,
    symbol: &StdSymbol,
) -> Option<CallableSignature> {
    match lower_std_symbol(ctx.ctx, registry, etas_hir::SymbolId(0), symbol) {
        SymbolTypeFact::Flow { signature } | SymbolTypeFact::Tool { signature } => Some(signature),
        _ => None,
    }
}

pub fn raw_std_member_value_type<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    base: etas_hir::HirExprId,
    member: &str,
) -> Option<TypeId> {
    if let Some(ty) = std_source_type_member_value_type(ctx, base, member, false) {
        return Some(ty);
    }
    if let HirExpr::Path(path) = &ctx.ctx.hir.exprs[base]
        && let Some(ty) =
            std_qualified_member_value_type_with_instantiation(ctx, path, member, false)
    {
        return Some(ty);
    }
    std_member_value_type(ctx, base, member)
}

pub fn std_declared_field_type<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    base: TypeId,
    field: &str,
    span: etas_core::Span,
) -> Option<TypeId> {
    match ctx.ctx.interner.store().get(base).cloned()? {
        Type::Message(inner) => std_declared_message_field_type(ctx, inner, field, span),
        Type::Applied { constructor, args }
            if is_std_message_constructor(ctx, constructor) && args.len() == 1 =>
        {
            std_declared_message_field_type(ctx, args[0], field, span)
        }
        _ => None,
    }
}

fn std_declared_message_field_type<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    inner: TypeId,
    field: &str,
    span: etas_core::Span,
) -> Option<TypeId> {
    let registry = ctx.ctx.std_registry.clone();
    let symbol = registry.lookup_qualified(&["std", "agent", "message", "Message"])?;
    let StdDecl::Type(decl) = &symbol.decl else {
        return None;
    };
    let StdType::Record(fields) = decl.representation.as_ref()? else {
        return None;
    };
    let field_ty = fields
        .iter()
        .find(|candidate| candidate.name == field)?
        .ty
        .clone();
    let lowered = lower_std_type(ctx.ctx, &registry, &field_ty);
    let substitutions = HashMap::from([("T".to_owned(), inner)]);
    match substitute_named_params(&mut ctx.ctx.interner, lowered, &substitutions) {
        Ok(ty) => Some(ty),
        Err(error) => {
            ctx.validate(crate::ValidationRequest::Diagnostic {
                code: etas_core::TypeDiagnosticCode::IncompleteTypeFacts,
                span,
                message: format!("standard field type substitution failed: {error}"),
            });
            Some(ctx.primitive(crate::PrimitiveType::Never))
        }
    }
}

fn is_std_message_constructor<E>(
    ctx: &BodyCollectContext<'_, '_, E>,
    constructor: crate::TypeConstructorId,
) -> bool {
    matches!(
        ctx.ctx.interner.store().get(TypeId(constructor.0)),
        Some(Type::Nominal(nominal)) if nominal.name == "std.agent.message.Message"
    )
}

fn std_source_type_member_value_type<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    base: etas_hir::HirExprId,
    member: &str,
    instantiate_schematics: bool,
) -> Option<TypeId> {
    let HirExpr::Path(path) = &ctx.ctx.hir.exprs[base] else {
        return None;
    };
    let ResolveResult::Resolved(symbol) = path.resolution else {
        return None;
    };
    std_source_type_member_value_type_for_symbol(ctx, symbol, member, instantiate_schematics)
}

fn std_source_type_member_value_type_for_symbol<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    base_symbol: etas_hir::SymbolId,
    member: &str,
    instantiate_schematics: bool,
) -> Option<TypeId> {
    let registry = ctx.ctx.std_registry.clone();
    let base_std_symbol = std_type_symbol_for_hir_symbol(ctx, &registry, base_symbol)?;
    let member_symbol = registry.symbols().find(|symbol| {
        std_symbol_is_type_member_candidate(symbol, member)
            && std_source_method_receiver_matches(symbol, base_std_symbol)
    })?;
    let fact = lower_std_symbol(ctx.ctx, &registry, base_symbol, member_symbol);
    if instantiate_schematics {
        value_type_from_fact(ctx, fact)
    } else {
        raw_value_type_from_fact(ctx, fact)
    }
}

fn std_symbol_is_type_member_candidate(symbol: &StdSymbol, member: &str) -> bool {
    let StdDecl::Flow(flow) = &symbol.decl else {
        return false;
    };
    flow.source_method.as_ref().is_some_and(|source_method| {
        source_method.kind == FlowSourceMethodKind::TypeMember && source_method.name == member
    })
}

fn std_source_method_receiver_matches(symbol: &StdSymbol, receiver_symbol: &StdSymbol) -> bool {
    let StdDecl::Flow(flow) = &symbol.decl else {
        return false;
    };
    let Some(source_method) = &flow.source_method else {
        return false;
    };
    let Some(receiver_name) = std_type_constructor_name(&source_method.receiver) else {
        return false;
    };
    let StdDecl::Type(receiver_decl) = &receiver_symbol.decl else {
        return false;
    };
    receiver_name == receiver_decl.name
}

fn std_type_constructor_name(ty: &StdType) -> Option<&str> {
    match ty {
        StdType::Array(_) => Some("Array"),
        StdType::List(_) => Some("List"),
        StdType::Map { .. } => Some("Map"),
        StdType::Set(_) => Some("Set"),
        StdType::Range(_) => Some("Range"),
        StdType::Slice(_) => Some("Slice"),
        StdType::Option(_) => Some("Option"),
        StdType::Result { .. } => Some("Result"),
        StdType::Named(name) => Some(name.as_str()),
        StdType::NamedApplied { name, .. } => Some(name.as_str()),
        StdType::Prompt => Some("Prompt"),
        StdType::PromptPart => Some("PromptPart"),
        _ => None,
    }
}

fn std_type_symbol_for_hir_symbol<'a, E>(
    ctx: &BodyCollectContext<'_, '_, E>,
    registry: &'a StdRegistry,
    symbol: etas_hir::SymbolId,
) -> Option<&'a StdSymbol> {
    let symbol = ctx.ctx.hir.symbols.get(symbol)?;
    let SymbolDef::ImportAlias { path, origin } = &symbol.def else {
        return None;
    };
    if *origin != ImportAliasOrigin::StdPrelude
        && path.first().is_none_or(|segment| segment != "std")
    {
        return None;
    }
    let std_symbol = registry.lookup_qualified(path)?;
    matches!(std_symbol.decl, StdDecl::Type(_)).then_some(std_symbol)
}

fn std_member_fact<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    base_symbol: etas_hir::SymbolId,
    member: &str,
) -> Option<SymbolTypeFact> {
    if member == "run"
        && let Some(SymbolTypeFact::Agent { signature }) = ctx
            .state
            .provisional
            .symbol_types
            .get(&base_symbol)
            .or_else(|| ctx.ctx.symbol_fact(base_symbol))
            .cloned()
    {
        return signature.default_entry.map(|entry| SymbolTypeFact::Value {
            ty: entry.callable_type,
        });
    }

    let symbol = ctx.ctx.hir.symbols.get(base_symbol)?;
    let SymbolDef::ImportAlias { path, origin } = &symbol.def else {
        return None;
    };
    if *origin != ImportAliasOrigin::StdPrelude
        && path.first().is_none_or(|segment| segment != "std")
    {
        return None;
    }

    let registry = ctx.ctx.std_registry.clone();
    let base_std_symbol = registry.lookup_qualified(path)?;
    if !matches!(base_std_symbol.decl, etas_std::StdDecl::Type(_)) {
        return None;
    }
    if let Some(member_symbol) = registry.enum_constructor(base_std_symbol.id, member) {
        return Some(lower_std_symbol(
            ctx.ctx,
            &registry,
            base_symbol,
            member_symbol,
        ));
    }
    if registry
        .enum_constructors(base_std_symbol.id)
        .next()
        .is_some()
    {
        return None;
    }
    let module = registry.module(base_std_symbol.module)?;
    let mut member_path = module.path.clone();
    member_path.push(member.to_owned());
    let member_symbol = registry.lookup_qualified(&member_path)?;
    Some(lower_std_symbol(
        ctx.ctx,
        &registry,
        base_symbol,
        member_symbol,
    ))
}
