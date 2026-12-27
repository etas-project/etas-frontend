use etas_std::{
    StdDecl, StdEffectRef, StdEffectRowExpr, StdGenericParamKind, StdPrimitiveType, StdRegistry,
    StdStaticArg, StdSymbol, StdSymbolKind, StdType, TypeDeclKind,
};

use crate::{
    CallableGenericParam, CallableGenericParamKind, CallableSignature, CheckedSpecBound,
    CheckedSpecRef, CheckedStdSpecImplFact, ContinuationType, EffectActionArgKind,
    EffectActionSignature, EffectArgRef, EffectRef, EffectRowRef, FieldType, NamedTypeRef,
    NominalTypeRef, PrimitiveType, RecordType, ResourceHandleType, SpecSignature, SymbolTypeFact,
    TaskType, TrustWrapper, Type, TypeConstructorId, TypeId,
    pipeline::context::TypePipelineContext,
};

pub(crate) fn selector_declaration_path(
    registry: &StdRegistry,
    path: &[String],
) -> Option<Vec<String>> {
    let declaration = registry.lookup_qualified(path)?;
    let key = registry.declaration_key(declaration.id)?;
    Some(
        key.module()
            .iter()
            .chain(key.declaration())
            .cloned()
            .collect(),
    )
}

pub fn lower_std_decl(
    ctx: &mut TypePipelineContext<'_>,
    registry: &StdRegistry,
    symbol: etas_hir::SymbolId,
    decl: &StdDecl,
) -> SymbolTypeFact {
    lower_std_decl_with_kind(ctx, registry, symbol, decl, None, None)
}

pub fn lower_std_symbol(
    ctx: &mut TypePipelineContext<'_>,
    registry: &StdRegistry,
    symbol: etas_hir::SymbolId,
    std_symbol: &StdSymbol,
) -> SymbolTypeFact {
    if matches!(std_symbol.decl, StdDecl::Flow(_))
        && let Some(binding) = registry.body_binding(std_symbol.id)
        && let Some(signature) = ctx
            .signature_base
            .map_or(&ctx.signature_facts, |base| &base.facts)
            .library_callable_signatures
            .get(&binding.callable)
    {
        return SymbolTypeFact::Flow {
            signature: Box::new(signature.clone()),
        };
    }
    let mut fact = lower_std_decl_with_kind(
        ctx,
        registry,
        symbol,
        &std_symbol.decl,
        Some(std_symbol.kind),
        Some(std_symbol.qualified_path.join(".")),
    );
    if let Some(parameters) = std_parameter_interface(registry, std_symbol.id) {
        match &mut fact {
            SymbolTypeFact::Flow { signature } | SymbolTypeFact::Tool { signature } => {
                signature.parameter_interface = Some(parameters);
            }
            SymbolTypeFact::Agent { signature } => {
                if let Some(entry) = &mut signature.default_entry {
                    std::sync::Arc::make_mut(entry).callable.parameter_interface = Some(parameters);
                }
            }
            SymbolTypeFact::EffectAction { signature } => {
                signature.parameter_interface = Some(parameters);
            }
            _ => {}
        }
    }
    fact
}

pub(crate) fn std_parameter_interface(
    registry: &StdRegistry,
    symbol: etas_std::StdSymbolId,
) -> Option<Vec<crate::ParameterInterface>> {
    let callable = &registry.body_binding(symbol)?.callable;
    std_callable_parameter_interface(registry, callable)
}

pub(crate) fn std_callable_parameter_interface(
    registry: &StdRegistry,
    callable: &etas_code::CallableId,
) -> Option<Vec<crate::ParameterInterface>> {
    Some(
        registry
            .parameter_interface(callable)?
            .iter()
            .map(|parameter| crate::ParameterInterface {
                name: parameter.name.clone(),
                default: parameter
                    .default
                    .clone()
                    .map(|reference| crate::ParameterDefaultRef::External { reference }),
            })
            .collect(),
    )
}

fn lower_std_decl_with_kind(
    ctx: &mut TypePipelineContext<'_>,
    registry: &StdRegistry,
    symbol: etas_hir::SymbolId,
    decl: &StdDecl,
    kind: Option<StdSymbolKind>,
    qualified_name: Option<String>,
) -> SymbolTypeFact {
    let scope = qualified_name
        .as_ref()
        .map(|path| path.split('.').map(str::to_owned).collect::<Vec<_>>())
        .and_then(|mut path| {
            path.pop()?;
            Some(path)
        });
    let scope = scope.as_deref();
    match decl {
        StdDecl::Type(decl) if kind == Some(StdSymbolKind::Constructor) => {
            lower_std_constructor_decl(ctx, registry, decl, qualified_name.as_deref(), scope)
        }
        StdDecl::Type(decl) => match decl.kind {
            TypeDeclKind::Spec => {
                record_std_spec_signature(ctx, symbol, decl, true);
                SymbolTypeFact::Spec { symbol }
            }
            TypeDeclKind::Wrapper => {
                lower_std_constructor_decl(ctx, registry, decl, qualified_name.as_deref(), scope)
            }
            _ => {
                if decl.derivable {
                    record_std_spec_signature(ctx, symbol, decl, false);
                }
                let ty =
                    lower_std_type_decl_with_name(ctx, registry, decl, qualified_name.as_deref());
                if decl.canonical_type.is_some() {
                    return SymbolTypeFact::TypeAlias {
                        target: ty,
                        params: lower_std_generic_params(ctx, registry, &decl.params),
                    };
                }
                match ctx.interner.store().get(ty) {
                    Some(Type::Nominal(nominal)) => SymbolTypeFact::NominalType {
                        constructor: TypeConstructorId(ty.0),
                        params: nominal.params.clone(),
                        representation: nominal.representation,
                    },
                    _ => SymbolTypeFact::Type {
                        constructor: TypeConstructorId(ty.0),
                    },
                }
            }
        },
        StdDecl::Flow(flow) => SymbolTypeFact::Flow {
            signature: Box::new(lower_std_flow_signature(ctx, registry, flow, scope)),
        },
        StdDecl::Tool(tool) => SymbolTypeFact::Tool {
            signature: Box::new(CallableSignature {
                parameter_interface: None,
                generic_params: Vec::new(),
                params: tool
                    .params
                    .iter()
                    .map(|ty| lower_std_type_with_scope(ctx, registry, ty, scope))
                    .collect(),
                output: lower_std_type_with_scope(ctx, registry, &tool.output, scope),
                effects: Some(std_effect_row_with_scope(
                    ctx,
                    registry,
                    &tool.effects,
                    scope,
                )),
                requested_actions: None,
            }),
        },
        StdDecl::Effect(_) => SymbolTypeFact::Effect { symbol },
        StdDecl::EffectAction(action) => SymbolTypeFact::EffectAction {
            signature: Box::new(lower_std_effect_action_signature(ctx, registry, action)),
        },
        StdDecl::Value(value) => SymbolTypeFact::Value {
            ty: lower_std_type_with_scope(ctx, registry, &value.ty, scope),
        },
        StdDecl::Requirement(requirement) => SymbolTypeFact::Flow {
            signature: Box::new(lower_std_requirement_signature(
                ctx,
                registry,
                requirement,
                scope,
            )),
        },
    }
}

pub fn lower_std_requirement_signature(
    ctx: &mut TypePipelineContext<'_>,
    registry: &StdRegistry,
    requirement: &etas_std::RequirementDecl,
    scope: Option<&[String]>,
) -> CallableSignature {
    CallableSignature {
        parameter_interface: None,
        generic_params: Vec::new(),
        params: requirement
            .params
            .iter()
            .map(|ty| lower_std_type_with_scope(ctx, registry, ty, scope))
            .collect(),
        output: lower_named_std_type_with_scope(ctx, registry, "Limit", scope),
        effects: None,
        requested_actions: None,
    }
}

pub fn lower_std_flow_signature(
    ctx: &mut TypePipelineContext<'_>,
    registry: &StdRegistry,
    flow: &etas_std::FlowDecl,
    scope: Option<&[String]>,
) -> CallableSignature {
    CallableSignature {
        parameter_interface: None,
        generic_params: lower_std_generic_params(ctx, registry, &flow.type_params),
        params: flow
            .params
            .iter()
            .map(|ty| lower_std_type_with_scope(ctx, registry, ty, scope))
            .collect(),
        output: lower_std_type_with_scope(ctx, registry, &flow.output, scope),
        effects: Some(std_effect_row_parts_with_scope(
            ctx,
            registry,
            &flow.public_effects,
            flow.public_effect_tail.as_deref(),
            scope,
        )),
        requested_actions: Some(std_effect_row_parts_with_scope(
            ctx,
            registry,
            &flow.requested_actions,
            flow.requested_action_tail.as_deref(),
            scope,
        )),
    }
}

pub fn lower_std_spec_impls(
    ctx: &mut TypePipelineContext<'_>,
    registry: &StdRegistry,
) -> Vec<CheckedStdSpecImplFact> {
    registry
        .spec_impls()
        .map(|implementation| CheckedStdSpecImplFact {
            generic_params: Vec::new(),
            self_type: lower_std_type(ctx, registry, &implementation.self_type),
            spec: implementation.spec.path.clone(),
            args: implementation
                .spec
                .args
                .iter()
                .map(|arg| lower_std_type(ctx, registry, arg))
                .collect(),
        })
        .collect()
}

pub(super) fn lower_std_generic_params(
    ctx: &mut TypePipelineContext<'_>,
    registry: &StdRegistry,
    params: &[etas_std::StdGenericParam],
) -> Vec<CallableGenericParam> {
    params
        .iter()
        .map(|param| CallableGenericParam {
            requires_copy: None,
            kind: match param.kind {
                StdGenericParamKind::Type => CallableGenericParamKind::Type,
                StdGenericParamKind::EffectRow => CallableGenericParamKind::Effect,
            },
            subject: ctx.interner.intern(Type::Named(NamedTypeRef {
                source_parameter: None,
                name: param.name.clone(),
            })),
            name: param.name.clone(),
            bounds: param
                .bounds
                .iter()
                .map(|bound| CheckedSpecBound {
                    spec: CheckedSpecRef::Std(bound.path.clone()),
                    args: bound
                        .args
                        .iter()
                        .map(|arg| lower_std_type(ctx, registry, arg))
                        .collect(),
                })
                .collect(),
        })
        .collect()
}

pub fn lower_std_effect_action_signature(
    ctx: &mut TypePipelineContext<'_>,
    registry: &StdRegistry,
    action: &etas_std::EffectActionDecl,
) -> EffectActionSignature {
    let effect_args = action
        .effect_args
        .iter()
        .map(lower_std_action_arg_kind)
        .collect::<Vec<_>>();
    let selector_len = effect_args.len();
    EffectActionSignature {
        parameter_interface: None,
        generic_params: lower_std_generic_params(ctx, registry, &action.type_params),
        params: action
            .params
            .iter()
            .map(|ty| lower_std_type(ctx, registry, ty))
            .collect(),
        output: lower_std_type(ctx, registry, &action.output),
        effect_args,
        selector_param_names: action.selector_param_names.clone(),
        selector_defaults: vec![None; selector_len],
        returns_never: matches!(action.output, StdType::Primitive(StdPrimitiveType::Never)),
        default_handler_effects: action.default_handler_effects.as_ref().map(|effects| {
            std_effect_row_parts_with_scope(
                ctx,
                registry,
                effects,
                action.default_handler_effect_tail.as_deref(),
                None,
            )
        }),
    }
}

fn record_std_spec_signature(
    ctx: &mut TypePipelineContext<'_>,
    symbol: etas_hir::SymbolId,
    decl: &etas_std::TypeDecl,
    include_decl_params: bool,
) {
    ctx.signature_facts.spec_signatures.insert(
        symbol,
        SpecSignature {
            symbol,
            name: decl.name.clone(),
            kind: crate::SpecKind::TypeSpec,
            params: Vec::new(),
            param_names: if include_decl_params {
                decl.params.iter().map(|param| param.name.clone()).collect()
            } else {
                Vec::new()
            },
            callable: None,
            methods: Vec::new(),
            super_specs: Vec::new(),
        },
    );
}

fn lower_std_constructor_decl(
    ctx: &mut TypePipelineContext<'_>,
    registry: &StdRegistry,
    decl: &etas_std::TypeDecl,
    qualified_name: Option<&str>,
    scope: Option<&[String]>,
) -> SymbolTypeFact {
    // A role fixes generic positions, while the source owns binder names.
    // Bootstrap placeholders and source names need not be T/E.
    let parameters = decl
        .params
        .iter()
        .map(|parameter| {
            lower_std_type_with_scope(ctx, registry, &StdType::Var(parameter.name.clone()), scope)
        })
        .collect::<Vec<_>>();
    let params = match decl.name.as_str() {
        "Some" | "Ok" => vec![parameters[0]],
        "Err" => vec![parameters[1]],
        "None" => Vec::new(),
        _ => parameters.clone(),
    };
    let output = match decl.name.as_str() {
        "Some" | "None" => ctx.interner.intern(Type::Option(parameters[0])),
        "Ok" | "Err" => ctx.interner.intern(Type::Result {
            ok: parameters[0],
            err: parameters[1],
        }),
        "Trusted" | "Untrusted" | "Secret" | "Public" | "Sanitized" => {
            ctx.interner.intern(Type::Trust {
                wrapper: trust_wrapper_from_name(&decl.name).expect("checked wrapper name"),
                inner: parameters[0],
            })
        }
        _ => lower_std_type_decl_with_name(ctx, registry, decl, qualified_name),
    };
    SymbolTypeFact::Flow {
        signature: Box::new(CallableSignature {
            parameter_interface: None,
            generic_params: lower_std_generic_params(ctx, registry, &decl.params),
            params,
            output,
            effects: Some(std_effect_row_with_scope(ctx, registry, &[], scope)),
            requested_actions: Some(std_effect_row_with_scope(ctx, registry, &[], scope)),
        }),
    }
}

pub fn lower_std_type_decl(
    ctx: &mut TypePipelineContext<'_>,
    registry: &StdRegistry,
    decl: &etas_std::TypeDecl,
) -> TypeId {
    lower_std_type_decl_with_name(ctx, registry, decl, None)
}

pub fn lower_std_type_symbol(
    ctx: &mut TypePipelineContext<'_>,
    registry: &StdRegistry,
    symbol: &StdSymbol,
) -> Option<TypeId> {
    let StdDecl::Type(decl) = &symbol.decl else {
        return None;
    };
    Some(lower_std_type_decl_with_name(
        ctx,
        registry,
        decl,
        Some(&symbol.qualified_path.join(".")),
    ))
}

fn lower_std_type_decl_with_name(
    ctx: &mut TypePipelineContext<'_>,
    registry: &StdRegistry,
    decl: &etas_std::TypeDecl,
    qualified_name: Option<&str>,
) -> TypeId {
    let scope = qualified_name.and_then(qualified_scope);
    if let Some(ty) = &decl.canonical_type {
        return lower_std_type_with_scope(ctx, registry, ty, scope.as_deref());
    }
    if let Some(symbol) = qualified_name.and_then(|name| {
        ctx.symbols.canonical_path(
            ctx.hir,
            &name.split('.').map(str::to_owned).collect::<Vec<_>>(),
        )
    }) && ctx.source_type_role(symbol).is_some()
        && let Some(
            SymbolTypeFact::NominalType { constructor, .. } | SymbolTypeFact::Type { constructor },
        ) = ctx.symbol_fact(symbol)
    {
        // A source representation completes the predeclared constructor in
        // place. Re-interning an empty representation would split its identity.
        return TypeId(constructor.0);
    }
    if let Some(ty) = lower_task_runtime_type_decl(ctx, decl) {
        if !ctx.signature_facts.type_generics.contains_key(&ty) {
            let params = lower_std_generic_params(ctx, registry, &decl.params);
            ctx.signature_facts.type_generics.insert(ty, params);
        }
        return ty;
    }
    lower_std_type_constructor(
        ctx,
        registry,
        qualified_name.unwrap_or(&decl.name),
        decl,
        scope.as_deref(),
    )
}

fn lower_task_runtime_type_decl(
    ctx: &mut TypePipelineContext<'_>,
    decl: &etas_std::TypeDecl,
) -> Option<TypeId> {
    let named_parameter = |ctx: &mut TypePipelineContext<'_>, index: usize| {
        ctx.interner.intern(Type::Named(NamedTypeRef {
            source_parameter: None,
            name: decl.params[index].name.clone(),
        }))
    };
    match decl.runtime_role? {
        etas_std::RuntimeTypeRole::Task => {
            let output = named_parameter(ctx, 0);
            Some(ctx.interner.intern(Type::Task(TaskType {
                output,
                effects: EffectRowRef {
                    effects: Vec::new(),
                    tail: Some(decl.params[1].name.clone()),
                },
            })))
        }
        etas_std::RuntimeTypeRole::Scheduler => Some(ctx.interner.intern(Type::SchedulerHandle)),
        etas_std::RuntimeTypeRole::Continuation => {
            let action_output = named_parameter(ctx, 0);
            Some(ctx.interner.intern(Type::Continuation(ContinuationType {
                action_output,
                handled_answer: None,
                residual_effects: None,
            })))
        }
        _ => None,
    }
}

/// The source role owns a normal represented type. Only legacy sessions keep
/// the historical dedicated Message value type; host signatures in a source
/// session must refer to the same checked declaration as source methods.
pub(crate) fn lower_message_type(
    ctx: &mut TypePipelineContext<'_>,
    registry: &StdRegistry,
    payload: TypeId,
) -> TypeId {
    let path = ["std", "agent", "message", "Message"].map(str::to_owned);
    let local_role = ctx
        .symbols
        .canonical_path(ctx.hir, &path)
        .is_some_and(|symbol| ctx.source_type_role(symbol).is_some());
    let installed_role = registry
        .lookup_qualified(&path)
        .is_some_and(|symbol| registry.declaration_key(symbol.id).is_some());
    if local_role || installed_role {
        let owner = ctx
            .known_std_types()
            .message
            .expect("checked source Message role");
        return ctx.interner.intern(Type::Applied {
            constructor: TypeConstructorId(owner.0),
            args: vec![payload],
        });
    }
    ctx.interner.intern(Type::Message(payload))
}

pub fn lower_std_type(
    ctx: &mut TypePipelineContext<'_>,
    registry: &StdRegistry,
    ty: &StdType,
) -> TypeId {
    lower_std_type_with_scope(ctx, registry, ty, None)
}

pub fn lower_std_method_owner(
    ctx: &mut TypePipelineContext<'_>,
    registry: &StdRegistry,
    receiver: &StdType,
    scope: Option<&[String]>,
) -> Option<TypeId> {
    let name = match receiver {
        StdType::Array(_) => "Array",
        StdType::List(_) => "List",
        StdType::Map { .. } => "Map",
        StdType::Set(_) => "Set",
        StdType::Range(_) => "Range",
        StdType::Slice(_) => "Slice",
        StdType::Option(_) => "Option",
        StdType::Result { .. } => "Result",
        StdType::Schema(_) => "Schema",
        StdType::Prompt => "Prompt",
        StdType::PromptPart => "PromptPart",
        StdType::Message(_) => "Message",
        StdType::MemorySelection(_) => "MemorySelection",
        StdType::Store { .. } => "Store",
        StdType::MemoryRegion(_) | StdType::ResourceHandleMemoryRegion(_) => "MemoryRegion",
        StdType::Named(name) | StdType::NamedApplied { name, .. } => name,
        _ => return None,
    };
    let (identity, declaration) = scope
        .and_then(|scope| lookup_scoped_std_type_decl(registry, scope, name))
        .or_else(|| lookup_std_type_decl(registry, name))?;
    Some(lower_std_type_decl_with_name(
        ctx,
        registry,
        declaration,
        Some(&identity),
    ))
}

fn lower_std_type_with_scope(
    ctx: &mut TypePipelineContext<'_>,
    registry: &StdRegistry,
    ty: &StdType,
    scope: Option<&[String]>,
) -> TypeId {
    match ty {
        StdType::Handler {
            handled,
            produced,
            result,
        } => {
            let handled = std_effect_row_expr_with_scope(ctx, registry, handled, scope);
            let produced = match produced {
                Some(row) => crate::HandlerProducedEffects::Explicit(
                    std_effect_row_expr_with_scope(ctx, registry, row, scope),
                ),
                None => crate::HandlerProducedEffects::Infer,
            };
            let result = result
                .as_ref()
                .map(|ty| lower_std_type_with_scope(ctx, registry, ty, scope));
            ctx.interner
                .intern(Type::Handler(Box::new(crate::HandlerType {
                    handled,
                    produced,
                    result,
                })))
        }
        StdType::Existential { bounds } => {
            let bounds = bounds
                .iter()
                .map(|bound| crate::CheckedSpecBound {
                    spec: crate::CheckedSpecRef::Std(bound.path.clone()),
                    args: bound
                        .args
                        .iter()
                        .map(|ty| lower_std_type_with_scope(ctx, registry, ty, scope))
                        .collect(),
                })
                .collect();
            ctx.interner.intern(Type::Existential { bounds })
        }
        StdType::Primitive(primitive) => ctx.interner.primitive(match primitive {
            StdPrimitiveType::Bool => PrimitiveType::Bool,
            StdPrimitiveType::I8 => PrimitiveType::I8,
            StdPrimitiveType::I16 => PrimitiveType::I16,
            StdPrimitiveType::I32 => PrimitiveType::I32,
            StdPrimitiveType::I64 => PrimitiveType::I64,
            StdPrimitiveType::I128 => PrimitiveType::I128,
            StdPrimitiveType::ISize => PrimitiveType::ISize,
            StdPrimitiveType::U8 => PrimitiveType::U8,
            StdPrimitiveType::U16 => PrimitiveType::U16,
            StdPrimitiveType::U32 => PrimitiveType::U32,
            StdPrimitiveType::U64 => PrimitiveType::U64,
            StdPrimitiveType::U128 => PrimitiveType::U128,
            StdPrimitiveType::USize => PrimitiveType::USize,
            StdPrimitiveType::F32 => PrimitiveType::F32,
            StdPrimitiveType::F64 => PrimitiveType::F64,
            StdPrimitiveType::Char => PrimitiveType::Char,
            StdPrimitiveType::String => PrimitiveType::String,
            StdPrimitiveType::Bytes => PrimitiveType::Bytes,
            StdPrimitiveType::Unit => PrimitiveType::Unit,
            StdPrimitiveType::Never => PrimitiveType::Never,
        }),
        StdType::Var(name) => ctx.interner.intern(Type::Named(NamedTypeRef {
            source_parameter: None,
            name: name.clone(),
        })),
        StdType::Support(kind) => ctx.interner.intern(Type::Named(NamedTypeRef {
            source_parameter: None,
            name: kind.source_name().to_owned(),
        })),
        StdType::Array(inner) => {
            let inner = lower_std_type_with_scope(ctx, registry, inner, scope);
            ctx.interner.intern(Type::Array(inner))
        }
        StdType::List(inner) => {
            let inner = lower_std_type_with_scope(ctx, registry, inner, scope);
            ctx.interner.intern(Type::List(inner))
        }
        StdType::Map { key, value } => {
            let key = lower_std_type_with_scope(ctx, registry, key, scope);
            let value = lower_std_type_with_scope(ctx, registry, value, scope);
            ctx.interner.intern(Type::Map { key, value })
        }
        StdType::Set(inner) => {
            let inner = lower_std_type_with_scope(ctx, registry, inner, scope);
            ctx.interner.intern(Type::Set(inner))
        }
        StdType::Range(inner) => {
            let index = lower_std_type_with_scope(ctx, registry, inner, scope);
            ctx.interner.intern(Type::Range { index })
        }
        StdType::Slice(inner) => {
            let inner = lower_std_type_with_scope(ctx, registry, inner, scope);
            ctx.interner.intern(Type::Slice(inner))
        }
        StdType::Option(inner) => {
            let inner = lower_std_type_with_scope(ctx, registry, inner, scope);
            ctx.interner.intern(Type::Option(inner))
        }
        StdType::Result { ok, err } => {
            let ok = lower_std_type_with_scope(ctx, registry, ok, scope);
            let err = lower_std_type_with_scope(ctx, registry, err, scope);
            ctx.interner.intern(Type::Result { ok, err })
        }
        StdType::Tuple(elements) => {
            let elements = elements
                .iter()
                .map(|element| lower_std_type_with_scope(ctx, registry, element, scope))
                .collect();
            ctx.interner.intern(Type::Tuple(elements))
        }
        StdType::Function {
            input,
            output,
            effects,
        } => {
            let input = input
                .iter()
                .map(|ty| lower_std_type_with_scope(ctx, registry, ty, scope))
                .collect();
            let output = lower_std_type_with_scope(ctx, registry, output, scope);
            let effects = Some(std_effect_row_expr_with_scope(
                ctx, registry, effects, scope,
            ));
            ctx.interner.intern(Type::Function(crate::FlowType {
                input,
                output,
                effects,
            }))
        }
        StdType::Task { output, effects } => {
            let output = lower_std_type_with_scope(ctx, registry, output, scope);
            let effects = std_effect_row_expr_with_scope(ctx, registry, effects, scope);
            ctx.interner
                .intern(Type::Task(TaskType { output, effects }))
        }
        StdType::Schema(inner) => {
            let inner = lower_std_type_with_scope(ctx, registry, inner, scope);
            ctx.interner.intern(Type::Schema(inner))
        }
        StdType::Trust { wrapper, inner } => {
            let wrapper = lower_trust_wrapper(*wrapper);
            let inner = lower_std_type_with_scope(ctx, registry, inner, scope);
            ctx.interner.intern(Type::Trust { wrapper, inner })
        }
        StdType::Prompt => ctx.interner.intern(Type::Prompt),
        StdType::PromptPart => ctx.interner.intern(Type::PromptPart),
        StdType::Message(inner) => {
            let inner = lower_std_type_with_scope(ctx, registry, inner, scope);
            lower_message_type(ctx, registry, inner)
        }
        StdType::MemorySelection(inner) => {
            let inner = lower_std_type_with_scope(ctx, registry, inner, scope);
            ctx.interner.intern(Type::MemorySelection(inner))
        }
        StdType::Store { key, value } => {
            let key = lower_std_type_with_scope(ctx, registry, key, scope);
            let value = lower_std_type_with_scope(ctx, registry, value, scope);
            ctx.interner.intern(Type::Store { key, value })
        }
        StdType::MemoryRegion(inner) => {
            let inner = lower_std_type_with_scope(ctx, registry, inner, scope);
            ctx.interner.intern(Type::MemoryRegion(inner))
        }
        StdType::ResourceHandleMemoryRegion(inner) => {
            let schema = lower_std_type_with_scope(ctx, registry, inner, scope);
            ctx.interner
                .intern(Type::ResourceHandle(ResourceHandleType::MemoryRegion {
                    schema,
                }))
        }
        StdType::Named(name) => lower_named_std_type_with_scope(ctx, registry, name, scope),
        StdType::NamedApplied { name, args } => {
            if std_runtime_role(registry, name, scope)
                == Some(etas_std::RuntimeTypeRole::Continuation)
            {
                let [output] = args.as_slice() else {
                    unreachable!("validated Continuation declaration has one type argument")
                };
                let action_output = lower_std_type_with_scope(ctx, registry, output, scope);
                return ctx.interner.intern(Type::Continuation(ContinuationType {
                    action_output,
                    handled_answer: None,
                    residual_effects: None,
                }));
            }
            let constructor = lower_named_std_type_with_scope(ctx, registry, name, scope);
            let args = args
                .iter()
                .map(|arg| lower_std_type_with_scope(ctx, registry, arg, scope))
                .collect();
            ctx.interner.intern(Type::Applied {
                constructor: TypeConstructorId(constructor.0),
                args,
            })
        }
        StdType::Record(fields) => {
            let fields = fields
                .iter()
                .map(|field| FieldType {
                    name: field.name.clone(),
                    ty: lower_std_type_with_scope(ctx, registry, &field.ty, scope),
                })
                .collect();
            ctx.interner.intern(Type::Record(RecordType { fields }))
        }
    }
}

pub fn std_effect_row(
    ctx: &mut TypePipelineContext<'_>,
    registry: &StdRegistry,
    effects: &[StdEffectRef],
) -> Option<EffectRowRef> {
    Some(std_effect_row_with_scope(ctx, registry, effects, None))
}

fn std_effect_row_with_scope(
    ctx: &mut TypePipelineContext<'_>,
    registry: &StdRegistry,
    effects: &[StdEffectRef],
    scope: Option<&[String]>,
) -> EffectRowRef {
    std_effect_row_parts_with_scope(ctx, registry, effects, None, scope)
}

fn std_effect_row_expr_with_scope(
    ctx: &mut TypePipelineContext<'_>,
    registry: &StdRegistry,
    row: &StdEffectRowExpr,
    scope: Option<&[String]>,
) -> EffectRowRef {
    std_effect_row_parts_with_scope(ctx, registry, &row.effects, row.tail.as_deref(), scope)
}

fn std_effect_row_parts_with_scope(
    ctx: &mut TypePipelineContext<'_>,
    registry: &StdRegistry,
    effects: &[StdEffectRef],
    tail: Option<&str>,
    scope: Option<&[String]>,
) -> EffectRowRef {
    EffectRowRef {
        effects: effects
            .iter()
            .map(|effect| lower_std_effect_ref(ctx, registry, effect, scope))
            .collect(),
        tail: tail.map(str::to_owned),
    }
}

pub fn lower_std_action_arg_kind(kind: &etas_std::EffectActionArgKind) -> EffectActionArgKind {
    match kind {
        etas_std::EffectActionArgKind::Type => EffectActionArgKind::Type,
        etas_std::EffectActionArgKind::MemoryPlace => EffectActionArgKind::MemoryPlace,
        etas_std::EffectActionArgKind::StaticResourcePath { ty } => {
            EffectActionArgKind::StaticResourcePath { ty: ty.to_string() }
        }
        etas_std::EffectActionArgKind::StringPattern => EffectActionArgKind::StringPattern,
    }
}

fn lower_named_std_type_with_scope(
    ctx: &mut TypePipelineContext<'_>,
    registry: &StdRegistry,
    name: &str,
    scope: Option<&[String]>,
) -> TypeId {
    match name {
        "bool" => return ctx.interner.primitive(PrimitiveType::Bool),
        "string" => return ctx.interner.primitive(PrimitiveType::String),
        "bytes" => return ctx.interner.primitive(PrimitiveType::Bytes),
        "unit" => return ctx.interner.primitive(PrimitiveType::Unit),
        "never" => return ctx.interner.primitive(PrimitiveType::Never),
        _ => {}
    }

    if std_runtime_role(registry, name, scope) == Some(etas_std::RuntimeTypeRole::Scheduler) {
        return ctx.interner.intern(Type::SchedulerHandle);
    }

    if !name.contains('.')
        && let Some(scope) = scope
        && let Some((identity, decl)) = lookup_scoped_std_type_decl(registry, scope, name)
    {
        return lower_std_type_decl_with_name(ctx, registry, decl, Some(&identity));
    }

    if let Some((identity, decl)) = lookup_std_type_decl(registry, name) {
        return lower_std_type_decl_with_name(ctx, registry, decl, Some(&identity));
    }

    let scoped = scope.map(|scope| format!("{}.{}", scope.join("."), name));
    if let Some(reference) = scoped
        .as_deref()
        .and_then(|path| registry.native_type_reference(path))
        .or_else(|| registry.native_type_reference(name))
    {
        if let Some(symbol) = ctx.symbols.canonical_path(ctx.hir, &reference.path)
            && let Some(
                crate::SymbolTypeFact::Type { constructor }
                | crate::SymbolTypeFact::NominalType { constructor, .. },
            ) = ctx.symbol_fact(symbol)
        {
            return TypeId(constructor.0);
        }
        if let Some(ty) = ctx.external_type_paths.get(&reference.path) {
            return *ty;
        }
        if reference.is_enum {
            return ctx.interner.intern(Type::Enum(crate::EnumTypeRef {
                name: reference.path.join("."),
            }));
        }
        let source_parameters = ctx
            .symbols
            .canonical_path(ctx.hir, &reference.path)
            .and_then(|symbol| ctx.hir.symbols.get(symbol))
            .and_then(|symbol| symbol.defining_item)
            .and_then(|item| match &ctx.hir.items[item] {
                etas_hir::HirItem::Type(declaration) => Some(declaration.type_params.as_slice()),
                _ => None,
            });
        let params = (0..reference.parameters.len())
            .map(|index| {
                source_parameters
                    .and_then(|parameters| parameters.get(index))
                    .and_then(|symbol| ctx.hir.symbols.get(*symbol))
                    .map(|symbol| symbol.name.to_string())
                    .unwrap_or_else(|| format!("$native{index}").into())
            })
            .collect();
        return ctx.interner.intern(Type::Nominal(crate::NominalTypeRef {
            read_only_erased_view: false,
            name: reference.path.join("."),
            params,
            representation: None,
        }));
    }

    if registry.native_enum_reference(name).is_some() {
        // The checked source enum supplies its layout and constructor facts.
        // A host ABI reference supplies only this canonical nominal identity.
        return ctx.interner.intern(Type::Enum(crate::EnumTypeRef {
            name: name.to_owned(),
        }));
    }

    if let Some(reference) = registry.native_record_reference(name) {
        if let Some(symbol) = ctx.symbols.canonical_path(ctx.hir, &reference.path)
            && let Some(crate::SymbolTypeFact::NominalType { constructor, .. }) =
                ctx.symbol_fact(symbol)
        {
            return TypeId(constructor.0);
        }
        if let Some(ty) = ctx.external_type_paths.get(&reference.path) {
            return *ty;
        }
        // The source declaration completes this same nominal identity. Creating
        // a second, pre-filled nominal would split the checked native signature.
        return ctx.interner.intern(Type::Nominal(crate::NominalTypeRef {
            read_only_erased_view: false,
            name: reference.path.join("."),
            params: Vec::new(),
            representation: None,
        }));
    }

    if let Some(reference) = registry.native_opaque_reference(name) {
        return ctx.interner.intern(Type::Nominal(crate::NominalTypeRef {
            read_only_erased_view: false,
            name: reference.path.join("."),
            params: Vec::new(),
            representation: None,
        }));
    }

    ctx.interner.intern(Type::Named(NamedTypeRef {
        source_parameter: None,
        name: name.to_owned(),
    }))
}

fn std_runtime_role(
    registry: &StdRegistry,
    name: &str,
    scope: Option<&[String]>,
) -> Option<etas_std::RuntimeTypeRole> {
    let declaration = if !name.contains('.') {
        scope
            .and_then(|scope| lookup_scoped_std_type_decl(registry, scope, name))
            .or_else(|| lookup_std_type_decl(registry, name))
    } else {
        lookup_std_type_decl(registry, name)
    }?
    .1;
    declaration.runtime_role
}

fn lookup_scoped_std_type_decl<'a>(
    registry: &'a StdRegistry,
    scope: &[String],
    name: &str,
) -> Option<(String, &'a etas_std::TypeDecl)> {
    let mut path = scope.to_vec();
    path.push(name.to_owned());
    let symbol = registry.lookup_type_dependency(&path)?;
    match &symbol.decl {
        StdDecl::Type(decl) => Some((symbol.qualified_path.join("."), decl)),
        _ => None,
    }
}

fn lookup_std_type_decl<'a>(
    registry: &'a StdRegistry,
    name: &str,
) -> Option<(String, &'a etas_std::TypeDecl)> {
    let symbol = if name.contains('.') {
        let path = name.split('.').collect::<Vec<_>>();
        registry.lookup_type_dependency(&path)?
    } else {
        registry
            .lookup_prelude_in_namespace(name, etas_std::StdNamespace::Type)
            .and_then(|symbol| registry.symbol(symbol.id))
            .or_else(|| {
                let mut matches = registry.symbols().filter(|symbol| {
                    symbol.name == name && matches!(symbol.decl, StdDecl::Type(_))
                });
                let first = matches.next()?;
                matches.next().is_none().then_some(first)
            })?
    };
    match &symbol.decl {
        StdDecl::Type(decl) => Some((symbol.qualified_path.join("."), decl)),
        _ => None,
    }
}

fn lower_std_type_constructor(
    ctx: &mut TypePipelineContext<'_>,
    registry: &StdRegistry,
    name: &str,
    declaration: &etas_std::TypeDecl,
    scope: Option<&[String]>,
) -> TypeId {
    let params = &declaration.params;
    let kind = declaration.kind;
    let path = name.split('.').map(str::to_owned).collect::<Vec<_>>();
    let identity = ctx
        .reflection_declaration_identity(&path)
        .cloned()
        .or_else(|| {
            registry
                .lookup_type_dependency(&path)
                .and_then(|symbol| registry.declaration_key(symbol.id))
                .cloned()
        })
        .filter(|identity| identity.kind() == etas_code::DefinitionKind::Type);
    let canonical = identity
        .as_ref()
        .and_then(|identity| ctx.interner.canonical_nominal(identity));
    if let Some(imported) = ctx.external_type_paths.get(&path).copied() {
        if let Some(canonical) = canonical {
            assert_eq!(
                imported, canonical,
                "checked std import and canonical constructor must share an identity"
            );
        }
        record_std_type_constructor(ctx, registry, imported, declaration, identity.as_ref());
        return imported;
    }
    if let Some(canonical) = canonical {
        ctx.external_type_paths.insert(path, canonical);
        record_std_type_constructor(ctx, registry, canonical, declaration, identity.as_ref());
        return canonical;
    }
    let read_only_erased_view = declaration
        .code_role
        .is_some_and(etas_std::CodeTypeRole::has_read_only_erased_view);
    let reservation = if declaration.representation.is_some() {
        Type::Nominal(NominalTypeRef {
            read_only_erased_view,
            name: name.to_owned(),
            params: params.iter().map(|param| param.name.clone()).collect(),
            representation: None,
        })
    } else {
        match kind {
            TypeDeclKind::Enum => Type::Enum(crate::EnumTypeRef {
                name: name.to_owned(),
            }),
            TypeDeclKind::Struct | TypeDeclKind::Wrapper | TypeDeclKind::Support => {
                Type::Nominal(NominalTypeRef {
                    read_only_erased_view,
                    name: name.to_owned(),
                    params: params.iter().map(|param| param.name.clone()).collect(),
                    representation: None,
                })
            }
            TypeDeclKind::Primitive => {
                let ty = lower_std_type_with_scope(
                    ctx,
                    registry,
                    &StdType::parse(&declaration.name),
                    scope,
                );
                record_std_type_constructor(ctx, registry, ty, declaration, identity.as_ref());
                return ty;
            }
            TypeDeclKind::Spec => Type::Named(NamedTypeRef {
                source_parameter: None,
                name: name.to_owned(),
            }),
            TypeDeclKind::Alias => unreachable!("checked source alias lowered through its target"),
        }
    };
    let ty = if let Some(identity) = &identity
        && matches!(&reservation, Type::Nominal(_))
    {
        ctx.interner
            .intern_canonical_nominal(identity.clone(), reservation)
            .expect("checked std declaration has a canonical type identity")
    } else {
        ctx.interner.intern(reservation)
    };
    // Recursive source representations refer back to this same constructor.
    // Publish its identity and binders before descending into fields or bounds.
    ctx.external_type_paths.insert(path, ty);
    record_std_type_constructor(ctx, registry, ty, declaration, identity.as_ref());
    if let Some(representation) = &declaration.representation {
        let representation = lower_std_type_with_scope(ctx, registry, representation, scope);
        ctx.interner.define_nominal(ty, Some(representation));
    } else if kind == TypeDeclKind::Enum {
        lower_std_enum_layout(ctx, registry, ty, name, params, scope);
    }
    ty
}

fn record_std_type_constructor(
    ctx: &mut TypePipelineContext<'_>,
    registry: &StdRegistry,
    ty: TypeId,
    declaration: &etas_std::TypeDecl,
    identity: Option<&etas_code::DefinitionKey>,
) {
    if declaration.kind == TypeDeclKind::Spec {
        return;
    }
    if ctx.type_generics(ty).is_none() {
        // Bounds can refer back to this constructor. The completed declaration
        // always comes from its actual checked parameters, including scalars.
        ctx.signature_facts.type_generics.insert(ty, Vec::new());
        let parameters = lower_std_generic_params(ctx, registry, &declaration.params);
        ctx.signature_facts.type_generics.insert(ty, parameters);
    }
    if declaration.kind != TypeDeclKind::Primitive
        && let Some(identity) = identity
    {
        ctx.signature_facts
            .reflection_type_identities
            .insert(ty, identity.clone());
    }
}

fn lower_std_enum_layout(
    ctx: &mut TypePipelineContext<'_>,
    registry: &StdRegistry,
    ty: TypeId,
    name: &str,
    params: &[etas_std::StdGenericParam],
    scope: Option<&[String]>,
) {
    if ctx.enum_layout(ty).is_some() {
        return;
    }
    let Some(owner) = registry.lookup_type_dependency(&name.split('.').collect::<Vec<_>>()) else {
        return;
    };
    let constructors = registry.enum_constructors(owner.id).collect::<Vec<_>>();
    if constructors.is_empty() {
        if matches!(&owner.decl, StdDecl::Type(declaration)
            if declaration.runtime_role == Some(etas_std::RuntimeTypeRole::Limit))
        {
            // Bootstrap clients may use a limit before loading its source enum.
            // Derive only the execution payload layout from the existing ABI;
            // no public constructor declarations are registered here.
            ctx.signature_facts.enum_layouts.insert(
                ty,
                crate::EnumLayoutFact {
                    type_params: Vec::new(),
                    variants: Vec::new(),
                },
            );
            let variants = registry
                .symbols()
                .filter_map(|symbol| match &symbol.decl {
                    StdDecl::Requirement(requirement)
                        if matches!(
                            requirement.semantics,
                            etas_std::RequirementSemantics::Limit(_)
                        ) =>
                    {
                        Some((requirement.name.clone(), requirement.params.clone()))
                    }
                    _ => None,
                })
                .map(|(name, fields)| crate::EnumVariantLayoutFact {
                    name,
                    field_names: None,
                    fields: fields
                        .iter()
                        .map(|field| lower_std_type_with_scope(ctx, registry, field, scope))
                        .collect(),
                })
                .collect();
            ctx.signature_facts.enum_layouts.insert(
                ty,
                crate::EnumLayoutFact {
                    type_params: Vec::new(),
                    variants,
                },
            );
        }
        return;
    }
    // Reserve the layout before descending into recursive enum fields.
    ctx.signature_facts.enum_layouts.insert(
        ty,
        crate::EnumLayoutFact {
            type_params: params.iter().map(|param| param.name.clone()).collect(),
            variants: Vec::new(),
        },
    );
    let variants = constructors
        .into_iter()
        .filter_map(|constructor| {
            let StdDecl::Flow(decl) = &constructor.decl else {
                return None;
            };
            Some(crate::EnumVariantLayoutFact {
                field_names: registry
                    .enum_field_names(constructor.id)
                    .map(<[String]>::to_vec),
                name: constructor.name.clone(),
                fields: decl
                    .params
                    .iter()
                    .map(|field| lower_std_type_with_scope(ctx, registry, field, scope))
                    .collect(),
            })
        })
        .collect();
    ctx.signature_facts.enum_layouts.insert(
        ty,
        crate::EnumLayoutFact {
            type_params: params.iter().map(|param| param.name.clone()).collect(),
            variants,
        },
    );
}

fn qualified_scope(name: &str) -> Option<Vec<String>> {
    let mut path = name.split('.').map(str::to_owned).collect::<Vec<_>>();
    path.pop()?;
    (!path.is_empty()).then_some(path)
}

fn lower_trust_wrapper(wrapper: etas_std::StdTrustWrapper) -> TrustWrapper {
    match wrapper {
        etas_std::StdTrustWrapper::Trusted => TrustWrapper::Trusted,
        etas_std::StdTrustWrapper::Untrusted => TrustWrapper::Untrusted,
        etas_std::StdTrustWrapper::Secret => TrustWrapper::Secret,
        etas_std::StdTrustWrapper::Public => TrustWrapper::Public,
        etas_std::StdTrustWrapper::Sanitized => TrustWrapper::Sanitized,
    }
}

fn trust_wrapper_from_name(name: &str) -> Option<TrustWrapper> {
    Some(match name {
        "Trusted" => TrustWrapper::Trusted,
        "Untrusted" => TrustWrapper::Untrusted,
        "Secret" => TrustWrapper::Secret,
        "Public" => TrustWrapper::Public,
        "Sanitized" => TrustWrapper::Sanitized,
        _ => return None,
    })
}

fn lower_std_effect_ref(
    ctx: &mut TypePipelineContext<'_>,
    registry: &StdRegistry,
    effect: &StdEffectRef,
    scope: Option<&[String]>,
) -> EffectRef {
    EffectRef {
        name: effect.path.join("."),
        args: effect
            .args
            .iter()
            .map(|arg| lower_std_static_arg(ctx, registry, arg, scope))
            .collect(),
    }
}

fn lower_std_static_arg(
    ctx: &mut TypePipelineContext<'_>,
    registry: &StdRegistry,
    arg: &StdStaticArg,
    scope: Option<&[String]>,
) -> EffectArgRef {
    match arg {
        StdStaticArg::Type(ty) => {
            EffectArgRef::Type(lower_std_type_with_scope(ctx, registry, ty, scope))
        }
        StdStaticArg::Path(path) => EffectArgRef::Path(path.clone()),
        StdStaticArg::String(value) => EffectArgRef::String(value.clone()),
        StdStaticArg::Int(value) => EffectArgRef::Int(value.clone()),
        StdStaticArg::Wildcard => EffectArgRef::Wildcard,
    }
}
