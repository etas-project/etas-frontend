use etas_hir::{HirItem, HirToolBody};

use crate::{
    CallableGenericParam, CallableGenericParamKind, CallableSignature, CheckedSpecBound,
    CheckedSpecRef, ItemSignature, NamedTypeRef, PrimitiveType, ResourceHandleFact, SymbolTypeFact,
    ToolSignature, TopLevelLetSignature, Type, TypeId,
    lower::{effect_row::lower_effect_row, type_ref::lower_type_ref},
    pipeline::{
        context::TypePipelineContext,
        signature::{collect::resource_handles, state::SignaturePipelineState},
    },
};

pub fn collect_callables(ctx: &mut TypePipelineContext<'_>, state: &mut SignaturePipelineState) {
    let items = ctx
        .hir
        .items
        .iter()
        .map(|(id, item)| (id, item.clone()))
        .collect::<Vec<_>>();
    for (id, item) in items {
        match item {
            HirItem::Flow(flow) => {
                let output = flow
                    .return_type
                    .and_then(|ty| lower_type_ref(ctx, ty))
                    .unwrap_or_else(|| {
                        let variable = crate::TypeVarId(ctx.interner.store().len() as u32);
                        ctx.interner.intern(Type::Var(variable))
                    });
                let signature = CallableSignature {
                    parameter_interface: Some(crate::call_interface::source_parameters(
                        ctx.hir,
                        &flow.params,
                    )),
                    generic_params: callable_generic_params(ctx, state, &flow.type_params),
                    params: lower_params(ctx, &flow.params),
                    output,
                    effects: flow.effects.as_ref().map(|row| lower_effect_row(ctx, row)),
                    requested_actions: None,
                };
                state
                    .item_signatures
                    .insert(id, ItemSignature::Flow(signature.clone()));
                state.symbol_types.insert(
                    flow.symbol,
                    SymbolTypeFact::Flow {
                        signature: Box::new(signature),
                    },
                );
            }
            HirItem::Agent(agent) => {
                let Some(SymbolTypeFact::Agent {
                    signature: component,
                }) = state.symbol_types.get(&agent.symbol)
                else {
                    ctx.diagnostics.push(etas_core::Diagnostic::type_check(
                        etas_core::TypeDiagnosticCode::IncompleteTypeFacts,
                        agent.span,
                        "agent signature is missing its predeclared nominal component",
                    ));
                    continue;
                };
                let definition_type = component.definition_type;
                let state_type = component.state;
                let component = component.component;
                let default_entry = if let Some(output_type) = agent.output_type {
                    let callable = CallableSignature {
                        parameter_interface: Some(crate::call_interface::source_parameters(
                            ctx.hir,
                            &agent.params,
                        )),
                        generic_params: Vec::new(),
                        params: lower_params(ctx, &agent.params),
                        output: lower_type_ref(ctx, output_type)
                            .unwrap_or_else(|| ctx.interner.primitive(PrimitiveType::Never)),
                        effects: agent.effects.as_ref().map(|row| lower_effect_row(ctx, row)),
                        requested_actions: None,
                    };
                    let callable_type = ctx.interner.intern(Type::Function(crate::FlowType {
                        input: callable.params.clone(),
                        output: callable.output,
                        effects: callable.effects.clone(),
                    }));
                    Some(std::sync::Arc::new(crate::AgentEntrySignature {
                        method: None,
                        callable_type,
                        callable,
                    }))
                } else {
                    None
                };
                let signature = crate::AgentSignature {
                    component,
                    state: state_type,
                    definition_type,
                    default_entry,
                };
                state
                    .item_signatures
                    .insert(id, ItemSignature::Agent(signature.clone()));
                state.symbol_types.insert(
                    agent.symbol,
                    SymbolTypeFact::Agent {
                        signature: Box::new(signature),
                    },
                );
            }
            HirItem::Tool(tool) => {
                if ctx.hir.enclosing_impl(tool.scope).is_some()
                    && (ctx
                        .hir
                        .member_tool_owner(id)
                        .and_then(|owner| ctx.hir.active_agent_item(owner))
                        .is_none()
                        || !matches!(tool.body, HirToolBody::Source(_)))
                {
                    ctx.diagnostics.push(etas_core::Diagnostic::type_check(
                        etas_core::TypeDiagnosticCode::InvalidImplMemberKind,
                        tool.span,
                        "member tools must have a source body and belong to an active Agent",
                    ));
                }
                let signature = ToolSignature {
                    parameter_interface: Some(crate::call_interface::source_parameters(
                        ctx.hir,
                        &tool.params,
                    )),
                    generic_params: callable_generic_params(ctx, state, &tool.type_params),
                    params: lower_params(ctx, &tool.params),
                    output: lower_type_ref(ctx, tool.return_type)
                        .unwrap_or_else(|| ctx.interner.primitive(PrimitiveType::Never)),
                    effects: tool.effects.as_ref().map(|row| lower_effect_row(ctx, row)),
                    requested_actions: None,
                };
                state
                    .item_signatures
                    .insert(id, ItemSignature::Tool(signature.clone()));
                state.symbol_types.insert(
                    tool.symbol,
                    SymbolTypeFact::Tool {
                        signature: Box::new(signature),
                    },
                );
                if matches!(tool.body, HirToolBody::Decl { .. }) {
                    continue;
                }
            }
            HirItem::TopLevelLet(top) => {
                if let Some((ty, resource_handle)) = top_level_let_signature_type(ctx, &top) {
                    state
                        .item_signatures
                        .insert(id, ItemSignature::TopLevelLet(TopLevelLetSignature { ty }));
                    state.symbol_types.insert(
                        top.symbol,
                        SymbolTypeFact::TopLevelLet {
                            ty,
                            classification: top.classification,
                        },
                    );
                    if let Some(resource_handle) = resource_handle {
                        state.resource_handles.insert(top.symbol, resource_handle);
                    }
                }
            }
            _ => {}
        }
    }
}

pub(super) fn callable_generic_params(
    ctx: &mut TypePipelineContext<'_>,
    state: &SignaturePipelineState,
    params: &[etas_hir::SymbolId],
) -> Vec<CallableGenericParam> {
    params
        .iter()
        .filter_map(|param| {
            let symbol = ctx.hir.symbols.get(*param)?;
            let name = symbol.name.clone();
            let kind = match symbol.def {
                etas_hir::SymbolDef::TypeParam { .. } => CallableGenericParamKind::Type,
                etas_hir::SymbolDef::EffectParam { .. } => CallableGenericParamKind::Effect,
                _ => return None,
            };
            let bounds = state
                .type_param_bounds
                .get(param)
                .cloned()
                .unwrap_or_default();
            Some(CallableGenericParam {
                requires_copy: None,
                kind,
                subject: ctx.interner.intern(Type::Named(NamedTypeRef {
                    source_parameter: Some(*param),
                    name: name.to_string(),
                })),
                name: name.to_string(),
                bounds: bounds
                    .into_iter()
                    .map(|bound| CheckedSpecBound {
                        spec: CheckedSpecRef::Source(bound.spec_symbol),
                        args: bound.args,
                    })
                    .collect(),
            })
        })
        .collect()
}

fn top_level_let_signature_type(
    ctx: &mut TypePipelineContext<'_>,
    top: &etas_hir::HirTopLevelLetDecl,
) -> Option<(TypeId, Option<ResourceHandleFact>)> {
    let annotated = top.type_annotation.and_then(|ty| lower_type_ref(ctx, ty));
    let resource_handle = top
        .value
        .and_then(|value| resource_handles::top_level_resource_handle_signature(ctx, value));
    if let Some(ty) = annotated {
        return Some((ty, resource_handle.map(|(_, fact)| fact)));
    }
    resource_handle.map(|(ty, fact)| (ty, Some(fact)))
}

fn lower_params(ctx: &mut TypePipelineContext<'_>, params: &[etas_hir::SymbolId]) -> Vec<TypeId> {
    params
        .iter()
        .map(|symbol| {
            let ty = ctx
                .hir
                .symbols
                .get(*symbol)
                .and_then(|symbol| symbol.declared_type);
            let lowered = ty
                .and_then(|ty| lower_type_ref(ctx, ty))
                .unwrap_or_else(|| match ctx.hir.symbols.get(*symbol) {
                    Some(symbol) => {
                        ctx.unknown_type(symbol.definition_span, "parameter has no type annotation")
                    }
                    None => ctx.interner.primitive(PrimitiveType::Never),
                });
            ctx.signature_facts
                .symbol_types
                .insert(*symbol, SymbolTypeFact::Param { ty: lowered });
            lowered
        })
        .collect()
}
