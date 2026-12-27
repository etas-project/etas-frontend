use etas_hir::{HirItem, HirItemId, HirTypeDeclBody};

use crate::{
    EnumTypeRef, NominalTypeRef, SymbolTypeFact, Type, TypeConstructorId,
    lower::type_ref::{canonical_source_type_name, lower_type_ref},
    pipeline::{context::TypePipelineContext, signature::state::SignaturePipelineState},
};

pub fn collect_nominal_types(
    ctx: &mut TypePipelineContext<'_>,
    state: &mut SignaturePipelineState,
) {
    let items = ctx
        .hir
        .items
        .iter()
        .map(|(id, item)| (id, item.clone()))
        .collect::<Vec<_>>();
    for (id, item) in items {
        match item {
            HirItem::Type(decl) => collect_type_decl(ctx, state, id, decl),
            HirItem::Enum(decl) => collect_enum_decl(ctx, state, decl),
            HirItem::Agent(decl) => {
                let Some(name) = canonical_source_type_name(ctx, decl.symbol) else {
                    ctx.diagnostics.push(etas_core::Diagnostic::type_check(
                        etas_core::TypeDiagnosticCode::IncompleteTypeFacts,
                        decl.span,
                        "agent component has no canonical declaration identity",
                    ));
                    continue;
                };
                let imported = ctx
                    .external_type_paths
                    .get(&name.split('.').map(str::to_owned).collect::<Vec<_>>())
                    .copied()
                    .filter(|ty| matches!(ctx.interner.store().get(*ty), Some(Type::Nominal(_))));
                let component = imported.unwrap_or_else(|| {
                    ctx.interner.intern(Type::Nominal(NominalTypeRef {
                        read_only_erased_view: false,
                        name,
                        params: decl
                            .type_params
                            .iter()
                            .map(|symbol| ctx.hir.symbols.get(*symbol).unwrap().name.to_string())
                            .collect(),
                        representation: None,
                    }))
                });
                let definition_type = crate::lower::code::agent_definition_type(
                    &mut ctx.interner,
                    &ctx.signature_facts.known_std_types.code,
                    component,
                );
                state.symbol_types.insert(
                    decl.symbol,
                    SymbolTypeFact::Agent {
                        signature: Box::new(crate::AgentSignature {
                            component,
                            state: None,
                            definition_type,
                            default_entry: None,
                        }),
                    },
                );
            }
            _ => {}
        }
    }
}

fn collect_type_decl(
    ctx: &mut TypePipelineContext<'_>,
    state: &mut SignaturePipelineState,
    _id: HirItemId,
    decl: etas_hir::HirTypeDecl,
) {
    if ctx
        .signature_facts
        .source_type_roles
        .contains_key(&decl.symbol)
    {
        if ctx
            .signature_facts
            .source_type_roles
            .get(&decl.symbol)
            .and_then(|native| ctx.std_registry.symbol(*native))
            .and_then(|symbol| etas_std::StdSourceRole::from_path(&symbol.qualified_path.join(".")))
            .is_some_and(etas_std::StdSourceRole::is_represented_type)
        {
            state.symbol_types.insert(
                decl.symbol,
                ctx.signature_facts.symbol_types[&decl.symbol].clone(),
            );
        }
        return;
    }
    let name = canonical_source_type_name(ctx, decl.symbol)
        .unwrap_or_else(|| format!("type{}", decl.symbol.0));
    let representation = None;
    let params = decl
        .type_params
        .iter()
        .filter_map(|symbol| {
            ctx.hir
                .symbols
                .get(*symbol)
                .map(|symbol| symbol.name.to_string())
        })
        .collect::<Vec<_>>();
    // Source overlays complete the already imported declaration in place.
    let path = name.split('.').map(str::to_owned).collect::<Vec<_>>();
    let read_only_erased_view = ctx
        .std_registry
        .lookup_qualified(&path)
        .and_then(|symbol| match &symbol.decl {
            etas_std::StdDecl::Type(declaration) => declaration.code_role,
            _ => None,
        })
        .is_some_and(etas_std::CodeTypeRole::has_read_only_erased_view);
    let imported = ctx
        .external_type_paths
        .get(&path)
        .copied()
        .filter(|ty| matches!(ctx.interner.store().get(*ty), Some(Type::Nominal(_))));
    let ty = imported.unwrap_or_else(|| {
        ctx.interner.intern(Type::Nominal(NominalTypeRef {
            read_only_erased_view,
            name,
            params: params.clone(),
            representation,
        }))
    });
    state.symbol_types.insert(
        decl.symbol,
        SymbolTypeFact::NominalType {
            constructor: TypeConstructorId(ty.0),
            params,
            representation,
        },
    );
}

fn collect_enum_decl(
    ctx: &mut TypePipelineContext<'_>,
    state: &mut SignaturePipelineState,
    decl: etas_hir::HirEnumDecl,
) {
    if ctx
        .signature_facts
        .source_type_roles
        .contains_key(&decl.symbol)
    {
        state.symbol_types.insert(
            decl.symbol,
            ctx.signature_facts.symbol_types[&decl.symbol].clone(),
        );
        return;
    }
    let name = canonical_source_type_name(ctx, decl.symbol)
        .unwrap_or_else(|| format!("enum{}", decl.symbol.0));
    let ty = ctx.interner.intern(Type::Enum(EnumTypeRef { name }));
    state.symbol_types.insert(
        decl.symbol,
        SymbolTypeFact::Type {
            constructor: TypeConstructorId(ty.0),
        },
    );
}

pub fn collect_members(ctx: &mut TypePipelineContext<'_>, state: &mut SignaturePipelineState) {
    use crate::{CallableSignature, EnumLayoutFact, EnumVariantLayoutFact};
    use etas_core::{Diagnostic, TypeDiagnosticCode};
    let items = ctx
        .hir
        .items
        .iter()
        .map(|(_, item)| item.clone())
        .collect::<Vec<_>>();
    for item in items {
        match item {
            HirItem::Agent(decl) => {
                let generics =
                    super::callables::callable_generic_params(ctx, state, &decl.type_params);
                let representation = decl.state.and_then(|state| lower_type_ref(ctx, state));
                if let Some(SymbolTypeFact::Agent { signature }) =
                    state.symbol_types.get_mut(&decl.symbol)
                {
                    signature.state = representation;
                    ctx.signature_facts
                        .type_generics
                        .insert(signature.component, generics);
                }
            }
            HirItem::Type(decl) => {
                let generics =
                    super::callables::callable_generic_params(ctx, state, &decl.type_params);
                let representation = match decl.body {
                    HirTypeDeclBody::Bodyless
                        if ctx
                            .signature_facts
                            .source_type_roles
                            .contains_key(&decl.symbol)
                            // Maintained std also declares private VM capabilities
                            // without a public source role (task handles, retained
                            // compiler observations and stream admission owners).
                            || (canonical_source_type_name(ctx, decl.symbol)
                                .is_some_and(|name| name.starts_with("std."))
                                && ctx.hir.symbols.get(decl.symbol).is_some_and(|symbol| {
                                    symbol.visibility == etas_hir::Visibility::Private
                                })) =>
                    {
                        None
                    }
                    HirTypeDeclBody::Bodyless => Some(
                        ctx.interner
                            .intern(Type::Record(crate::RecordType { fields: Vec::new() })),
                    ),
                    HirTypeDeclBody::Representation(ty) => lower_type_ref(ctx, ty),
                    HirTypeDeclBody::Sequence {
                        element,
                        tail,
                        span,
                    } => crate::lower::type_ref::lower_sequence_representation(
                        ctx,
                        decl.symbol,
                        &decl.type_params,
                        element,
                        tail,
                        span,
                    ),
                };
                if ctx
                    .signature_facts
                    .source_type_roles
                    .get(&decl.symbol)
                    .and_then(|id| ctx.std_registry.symbol(*id))
                    .and_then(|symbol| {
                        etas_std::StdSourceRole::from_path(&symbol.qualified_path.join("."))
                    })
                    .is_some_and(etas_std::StdSourceRole::is_projected_type)
                {
                    if let (
                        Some(Type::Record(record)),
                        Some(SymbolTypeFact::NominalType { constructor, .. }),
                    ) = (
                        representation.and_then(|ty| ctx.interner.store().get(ty)),
                        ctx.signature_facts.symbol_types.get(&decl.symbol),
                    ) {
                        let constructor = crate::TypeId(constructor.0);
                        ctx.signature_facts
                            .known_std_types
                            .projected_fields
                            .insert(constructor, record.fields.clone());
                        ctx.signature_facts
                            .type_generics
                            .insert(constructor, generics);
                    }
                    continue;
                }
                if let Some(SymbolTypeFact::NominalType {
                    constructor,
                    representation: slot,
                    ..
                }) = state.symbol_types.get_mut(&decl.symbol)
                {
                    ctx.interner
                        .define_nominal(crate::TypeId(constructor.0), representation);
                    ctx.signature_facts
                        .type_generics
                        .insert(crate::TypeId(constructor.0), generics);
                    *slot = representation;
                }
            }
            HirItem::Enum(decl) => {
                let SymbolTypeFact::Type { constructor } = state.symbol_types[&decl.symbol] else {
                    unreachable!("enum identity was predeclared")
                };
                let base = crate::TypeId(constructor.0);
                let generic_params =
                    super::callables::callable_generic_params(ctx, state, &decl.type_params);
                ctx.signature_facts
                    .type_generics
                    .insert(base, generic_params.clone());
                let enum_role = ctx
                    .signature_facts
                    .source_type_roles
                    .get(&decl.symbol)
                    .and_then(|native| ctx.std_registry.symbol(*native))
                    .map(|native| native.qualified_path.as_slice());
                let output = if enum_role.is_some_and(|path| path == ["std", "result", "Result"]) {
                    ctx.interner.intern(Type::Result {
                        ok: generic_params[0].subject,
                        err: generic_params[1].subject,
                    })
                } else if enum_role.is_some_and(|path| path == ["std", "option", "Option"]) {
                    ctx.interner.intern(Type::Option(generic_params[0].subject))
                } else if generic_params.is_empty() {
                    base
                } else {
                    ctx.interner.intern(Type::Applied {
                        constructor,
                        args: generic_params.iter().map(|param| param.subject).collect(),
                    })
                };
                let mut variants = Vec::new();
                let mut seen = std::collections::HashSet::new();
                for variant in decl.variants {
                    let name = ctx.hir.symbols.get(variant.symbol).unwrap().name.clone();
                    if !seen.insert(name.clone()) {
                        ctx.diagnostics.push(Diagnostic::type_check(
                            TypeDiagnosticCode::DuplicateField,
                            variant.span,
                            "duplicate enum variant",
                        ));
                    }
                    if let Some(names) = &variant.field_names {
                        let mut fields = std::collections::HashSet::new();
                        for name in names {
                            if !fields.insert(name) {
                                ctx.diagnostics.push(Diagnostic::type_check(
                                    TypeDiagnosticCode::DuplicateField,
                                    variant.span,
                                    "duplicate enum payload field",
                                ));
                            }
                        }
                    }
                    let fields = variant
                        .fields
                        .iter()
                        .filter_map(|ty| lower_type_ref(ctx, *ty))
                        .collect::<Vec<_>>();
                    state.symbol_types.insert(
                        variant.symbol,
                        SymbolTypeFact::Flow {
                            signature: Box::new(CallableSignature {
                                parameter_interface: None,
                                generic_params: generic_params.clone(),
                                params: fields.clone(),
                                output,
                                effects: None,
                                requested_actions: None,
                            }),
                        },
                    );
                    variants.push(EnumVariantLayoutFact {
                        name: name.to_string(),
                        fields,
                        field_names: variant.field_names,
                    });
                }
                state.enum_layouts.insert(
                    base,
                    EnumLayoutFact {
                        type_params: generic_params.into_iter().map(|param| param.name).collect(),
                        variants,
                    },
                );
            }
            _ => {}
        }
    }
}
