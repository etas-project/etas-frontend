use std::collections::HashMap;

use etas_core::{Diagnostic, TypeDiagnosticCode};

mod behavior_types;
mod impl_methods;
mod parameter_interfaces;
pub(super) mod reflection;

use crate::{
    ExternalPackageId, ImportTarget, ModuleId, ModulePath, ProjectContext,
    ProjectExternalActionArgKindInput, ProjectExternalActionSignatureInput,
    ProjectExternalAgentSignatureInput, ProjectExternalEffectArgInput,
    ProjectExternalEffectRefInput, ProjectExternalEffectRowInput,
    ProjectExternalFlowSignatureInput, ProjectExternalNamedSignatureInput,
    ProjectExternalPublicMetadataInput, ProjectExternalRecordFieldInput,
    ProjectExternalSpecKindInput, ProjectExternalToolSignatureInput, ProjectExternalTypeInput,
    ResolvedWildcardImport,
};

pub(super) fn build_signature_pipeline_input<'a>(
    context: &'a ProjectContext,
    program: &'a etas_hir::HirProgram,
) -> Result<
    (etas_types::SignaturePipelineInput<'a>, Vec<Diagnostic>),
    crate::code::descriptor::ProjectionError,
> {
    let Some(hir) = context.hir.as_ref().map(|output| &output.hir) else {
        return Err(crate::code::descriptor::ProjectionError::MissingIdentity(
            "signature HIR input".into(),
        ));
    };
    let mut diagnostics = Vec::new();
    let external = external_signature_input(context, hir, &mut diagnostics)?;
    let prepared_external = prepared_external(context).filter(|prepared| {
        external
            .package_anchors
            .iter()
            .any(|(package, _)| *package == prepared.package)
    });
    // The installed import image contains the prelude and reflection
    // declarations for this registry. A bootstrap or another dependency
    // requires the full projection and conflict checks.
    let installed_prelude = prepared_external.is_some()
        && context.input.options.standard_library_mode == crate::StandardLibraryMode::Artifact
        && context.uses_installed_environment()
        && !hir.items.iter().any(|(_, item)| {
            matches!(
                item,
                etas_hir::HirItem::Flow(etas_hir::HirFlowDecl {
                    body: etas_hir::HirFlowBody::Runtime { .. },
                    ..
                })
            )
        });
    let input = etas_types::SignaturePipelineInput {
        program,
        view: Some(hir.view()),
        std_registry: context.std_registry.clone(),
        source: source_signature_input(hir),
        std: std_signature_input(context, hir),
        external,
        prepared_external,
        installed_prelude,
        reflection: if installed_prelude {
            Default::default()
        } else {
            reflection::signature_input(context)?
        },
        annotation_validation: etas_types::AnnotationValidationMode::AfterTopLevelClassification,
    };
    Ok((input, diagnostics))
}

fn prepared_external(
    context: &ProjectContext,
) -> Option<std::sync::Arc<etas_types::PreparedExternalSignatures>> {
    let library = context.standard_library_interface()?;
    let prepared = library.prepared_external.as_ref()?;
    let environment = context
        .validated_external_environment
        .as_ref()?
        .environment();
    let package = environment
        .external_packages
        .iter()
        .find(|p| p.import_root == library.package.import_root)?;
    (prepared.package == external_package_key(package.id)).then(|| prepared.clone())
}

fn external_signature_input(
    context: &ProjectContext,
    hir: &etas_hir::HirProgram,
    diagnostics: &mut Vec<Diagnostic>,
) -> Result<etas_types::ExternalSignatureInput, crate::code::descriptor::ProjectionError> {
    let environment = context
        .validated_external_environment
        .as_ref()
        .ok_or_else(|| {
            crate::code::descriptor::ProjectionError::Invalid(
                "type imports require validated external metadata".into(),
            )
        })?
        .environment();
    let imports = context.resolved_imports.as_ref().ok_or_else(|| {
        crate::code::descriptor::ProjectionError::Invalid(
            "type imports require resolved imports".into(),
        )
    })?;
    let catalog = context.module_catalog.as_ref().ok_or_else(|| {
        crate::code::descriptor::ProjectionError::MissingIdentity("module catalog".into())
    })?;
    let mut anchors =
        crate::project::ExternalImportAnchorIndex::build(imports, environment, catalog);
    anchors.add_constructor_bindings(hir);
    let standard = context.standard_library_interface().map(|library| {
        environment
            .external_packages
            .iter()
            .find(|package| package.import_root == library.package.import_root)
            .expect("validated standard package")
            .id
    });
    if let Some(package) = standard {
        anchors.add_standard_library(package, hir, &context.std_registry);
    }
    let mut input = etas_types::ExternalSignatureInput {
        standard_package: standard.map(external_package_key),
        package_anchors: environment
            .external_packages
            .iter()
            .filter_map(|package| {
                anchors
                    .package_span(package.id)
                    .map(|span| (external_package_key(package.id), span))
            })
            .collect(),
        metadata: environment
            .external_public_metadata
            .iter()
            .filter(|metadata| {
                anchors.package_span(metadata.package).is_some()
                    && !prepared_external(context).is_some_and(|cache| {
                        cache.package == external_package_key(metadata.package)
                    })
            })
            .map(|metadata| {
                if Some(metadata.package) == standard
                    && let Some(prepared) = context
                        .standard_library_interface()
                        .and_then(|library| library.prepared_signatures.as_ref())
                {
                    let mut input = prepared.as_ref().clone();
                    input.package = external_package_key(metadata.package);
                    return Ok(input);
                }
                if Some(metadata.package) == standard
                    && let Some(fallback) = context
                        .standard_library_interface()
                        .and_then(|library| library.signature_fallback.as_ref())
                {
                    let _read = etas_utils::compiler_memory::stage("sdk.portable_signatures");
                    let bytes = fallback
                        .0
                        .read()
                        .map_err(crate::code::descriptor::ProjectionError::Invalid)?;
                    etas_utils::compiler_memory::count("sdk.portable_signature_bytes", bytes.len());
                    let mut input: etas_types::ExternalPublicMetadataInput =
                        ciborium::de::from_reader(bytes.as_slice()).map_err(|error| {
                            crate::code::descriptor::ProjectionError::Invalid(error.to_string())
                        })?;
                    input.package = external_package_key(metadata.package);
                    return Ok(input);
                }
                convert_external_metadata(metadata, environment)
            })
            .collect::<Result<_, _>>()?,
        symbol_bindings: Vec::new(),
        source_spec_bindings: Vec::new(),
        action_bindings: Vec::new(),
        definition_bindings: Vec::new(),
        agent_reflections: Vec::new(),
    };

    if let Some(resolved_imports) = context.resolved_imports.as_ref() {
        for resolved in &resolved_imports.imports {
            if let Some(symbol) = hir_module_for_source_module(context, resolved.from)
                .and_then(|module| hir.modules_arena.get(module))
                .and_then(|module| {
                    import_binding_symbol_for_import(
                        module,
                        resolved.import.source,
                        resolved.span,
                        &resolved.local_name,
                    )
                })
            {
                source_spec_bindings(
                    hir,
                    catalog,
                    &resolved.target,
                    symbol,
                    resolved.span,
                    &mut input.source_spec_bindings,
                );
            }
            let ImportTarget::ExternalItem {
                package: Some(package),
                module_path,
                name,
                ..
            } = &resolved.target
            else {
                continue;
            };
            let Some(binding_symbol) = hir_module_for_source_module(context, resolved.from)
                .and_then(|hir_module| hir.modules_arena.get(hir_module))
                .and_then(|module| {
                    import_binding_symbol_for_import(
                        module,
                        resolved.import.source,
                        resolved.span,
                        &resolved.local_name,
                    )
                })
            else {
                continue;
            };
            input
                .symbol_bindings
                .push(etas_types::ExternalSymbolBindingInput {
                    symbol: binding_symbol,
                    package: external_package_key(*package),
                    path: external_item_path(module_path, name),
                    span: resolved.span,
                });
        }

        let wildcard_counts = wildcard_import_name_counts(&resolved_imports.wildcard_imports);
        for wildcard in &resolved_imports.wildcard_imports {
            for (name, target) in &wildcard.targets {
                if let Some(symbol) = wildcard_alias_symbol(context, wildcard, name) {
                    source_spec_bindings(
                        hir,
                        catalog,
                        target,
                        symbol,
                        wildcard.span,
                        &mut input.source_spec_bindings,
                    );
                }
                let ImportTarget::ExternalItem {
                    package: Some(package),
                    module_path,
                    name: target_name,
                    ..
                } = target
                else {
                    continue;
                };
                if wildcard_counts
                    .get(&(wildcard.from, wildcard.from_part, name.clone()))
                    .copied()
                    .unwrap_or_default()
                    != 1
                {
                    continue;
                }
                let Some(binding_symbol) = wildcard_alias_symbol(context, wildcard, name) else {
                    continue;
                };
                input
                    .symbol_bindings
                    .push(etas_types::ExternalSymbolBindingInput {
                        symbol: binding_symbol,
                        package: external_package_key(*package),
                        path: external_item_path(module_path, target_name),
                        span: wildcard.span,
                    });
            }
        }
    }

    if let Some(bindings) = &context.hir_item_bindings {
        let mut members = bindings.external_import_members.iter().collect::<Vec<_>>();
        members.sort_by_key(|(symbol, _)| **symbol);
        input
            .symbol_bindings
            .extend(members.into_iter().map(|(symbol, member)| {
                etas_types::ExternalSymbolBindingInput {
                    symbol: *symbol,
                    package: external_package_key(member.package),
                    path: member.path.clone(),
                    span: member.span,
                }
            }));
    }
    if let Some(package) = standard {
        for symbol in hir.symbols.iter() {
            let etas_hir::SymbolDef::ImportAlias { path, .. } = &symbol.def else {
                continue;
            };
            let Some(declaration) = context.std_registry.lookup_qualified(path) else {
                continue;
            };
            let Some(key) = context.std_registry.declaration_key(declaration.id) else {
                continue;
            };
            input
                .symbol_bindings
                .push(etas_types::ExternalSymbolBindingInput {
                    symbol: symbol.id,
                    package: external_package_key(package),
                    path: declaration.qualified_path.clone(),
                    span: symbol.definition_span,
                });
            input.definition_bindings.push((symbol.id, key.clone()));
        }
    }
    reflection::apply(context, &mut input, diagnostics);
    reflection::canonicalize_re_exports(context, &mut input, diagnostics);
    input
        .symbol_bindings
        .extend(hir.constructor_external_bindings.iter().map(|binding| {
            etas_types::ExternalSymbolBindingInput {
                symbol: binding.symbol,
                package: etas_types::ExternalPackageKey(binding.package),
                path: binding.path.clone(),
                span: binding.span,
            }
        }));
    input.action_bindings =
        external_effect_action_bindings(hir, &input.symbol_bindings, diagnostics);

    Ok(input)
}

fn external_package_key(package: ExternalPackageId) -> etas_types::ExternalPackageKey {
    etas_types::ExternalPackageKey(package.0)
}

fn source_spec_bindings(
    hir: &etas_hir::HirProgram,
    catalog: &crate::ModuleCatalog,
    target: &ImportTarget,
    symbol: etas_hir::SymbolId,
    span: etas_core::Span,
    output: &mut Vec<etas_types::ExternalSymbolBindingInput>,
) {
    let ImportTarget::SourceItem {
        module_key, name, ..
    } = target
    else {
        return;
    };
    let Some(module) = catalog.modules.get(*module_key) else {
        return;
    };
    let crate::CatalogModuleOrigin::DependencySourceOverlay { package, .. } = module.origin else {
        return;
    };
    let Some(source) = hir.canonical_source_symbol(symbol) else {
        return;
    };
    let Some(etas_hir::SymbolDef::Item { item }) =
        hir.symbols.get(source).map(|symbol| &symbol.def)
    else {
        return;
    };
    if !matches!(hir.items.get(*item), Some(etas_hir::HirItem::Spec(_))) {
        return;
    }
    let mut path = module.path.segments.clone();
    path.push(name.clone());
    for symbol in [symbol, source] {
        output.push(etas_types::ExternalSymbolBindingInput {
            symbol,
            package: external_package_key(package),
            path: path.clone(),
            span,
        });
    }
}

fn external_item_path(module_path: &ModulePath, name: &str) -> Vec<String> {
    let mut path = module_path.segments.clone();
    path.push(name.to_owned());
    path
}

fn external_effect_action_bindings(
    hir: &etas_hir::HirProgram,
    symbol_bindings: &[etas_types::ExternalSymbolBindingInput],
    diagnostics: &mut Vec<Diagnostic>,
) -> Vec<etas_types::ExternalActionBindingInput> {
    let action_refs = hir
        .exprs
        .iter()
        .filter_map(|(_, expr)| {
            let etas_hir::HirExpr::Perform { action, .. } = expr else {
                return None;
            };
            Some(action.as_ref())
        })
        .chain(hir.handler_arms.iter().map(|(_, arm)| &arm.action))
        .collect::<Vec<_>>();
    let mut bindings = Vec::new();
    for action in action_refs {
        let Some(symbol) = external_effect_action_symbol(hir, action) else {
            continue;
        };
        let Some(action_path) = external_effect_action_path(hir, action) else {
            diagnostics.push(Diagnostic::type_check(
                TypeDiagnosticCode::IncompleteTypeFacts,
                action.span,
                "external effect action requires a resolved import alias path",
            ));
            continue;
        };
        let etas_hir::ResolveResult::Resolved(effect_symbol) = action.effect.path.resolution else {
            diagnostics.push(Diagnostic::type_check(
                TypeDiagnosticCode::IncompleteTypeFacts,
                action.span,
                "external effect action requires a resolved effect import",
            ));
            continue;
        };
        let Some(effect_binding) = symbol_bindings
            .iter()
            .find(|binding| binding.symbol == effect_symbol)
        else {
            diagnostics.push(Diagnostic::type_check(
                TypeDiagnosticCode::IncompleteTypeFacts,
                action.span,
                "external effect action requires package-aware import facts",
            ));
            continue;
        };
        bindings.push(etas_types::ExternalActionBindingInput {
            symbol,
            package: effect_binding.package,
            path: action_path,
            span: action.span,
        });
    }
    bindings
}

fn external_effect_action_symbol(
    hir: &etas_hir::HirProgram,
    action: &etas_hir::ResolvedActionRef,
) -> Option<etas_hir::SymbolId> {
    let etas_hir::ResolveResult::Resolved(symbol) = action.action_symbol else {
        return None;
    };
    let symbol_data = hir.symbols.get(symbol)?;
    matches!(
        symbol_data.def,
        etas_hir::SymbolDef::Synthetic {
            reason: etas_hir::SyntheticSymbolReason::ExternalEffectAction
        }
    )
    .then_some(symbol)
}

fn external_effect_action_path(
    hir: &etas_hir::HirProgram,
    action: &etas_hir::ResolvedActionRef,
) -> Option<Vec<String>> {
    let etas_hir::ResolveResult::Resolved(effect_symbol) = action.effect.path.resolution else {
        return None;
    };
    let symbol = hir.symbols.get(effect_symbol)?;
    let etas_hir::SymbolDef::ImportAlias { path, origin } = &symbol.def else {
        return None;
    };
    if *origin != etas_hir::ImportAliasOrigin::SourceImport {
        return None;
    }
    let mut path = path.clone();
    path.push(action.action.clone());
    Some(path)
}

fn convert_external_metadata(
    metadata: &ProjectExternalPublicMetadataInput,
    environment: &crate::ProjectEnvironmentInput,
) -> Result<etas_types::ExternalPublicMetadataInput, crate::code::descriptor::ProjectionError> {
    let (parameter_interfaces, method_parameter_interfaces) =
        parameter_interfaces::collect(environment, metadata)?;
    Ok(etas_types::ExternalPublicMetadataInput {
        constructor_contracts: metadata.constructor_contracts.clone(),
        parameter_interfaces,
        method_parameter_interfaces,
        scoped_callbacks: metadata.scoped_callbacks.clone(),
        package: external_package_key(metadata.package),
        behavior_types: behavior_types::collect(metadata)?,
        types: metadata
            .types
            .iter()
            .map(convert_external_named_signature)
            .collect(),
        values: metadata
            .values
            .iter()
            .map(convert_external_named_signature)
            .collect(),
        enums: metadata
            .enums
            .iter()
            .map(convert_external_named_signature)
            .collect(),
        flows: metadata
            .flows
            .iter()
            .map(convert_external_flow_signature)
            .collect(),
        agents: metadata
            .agents
            .iter()
            .map(convert_external_agent_signature)
            .collect(),
        tools: metadata
            .tools
            .iter()
            .map(convert_external_tool_signature)
            .collect(),
        effects: metadata
            .effects
            .iter()
            .map(convert_external_named_signature)
            .collect(),
        trace_specs: metadata
            .trace_specs
            .iter()
            .map(convert_external_named_signature)
            .collect(),
        spec_signatures: metadata
            .spec_signatures
            .iter()
            .map(convert_external_spec_signature)
            .collect(),
        spec_impls: metadata
            .spec_impls
            .iter()
            .map(convert_external_spec_impl)
            .collect::<Result<_, _>>()?,
        methods: metadata
            .methods
            .iter()
            .map(impl_methods::signature)
            .collect::<Result<_, _>>()?,
        type_spec_satisfactions: metadata
            .type_spec_satisfactions
            .iter()
            .map(convert_external_type_spec_satisfaction)
            .collect(),
        callable_spec_satisfactions: metadata
            .callable_spec_satisfactions
            .iter()
            .map(convert_external_callable_spec_satisfaction)
            .collect(),
        trace_spec_conformances: metadata
            .trace_spec_conformances
            .iter()
            .map(convert_external_trace_spec_conformance)
            .collect(),
        actions: metadata
            .actions
            .iter()
            .map(convert_external_action_signature)
            .collect(),
    })
}

fn convert_external_spec_signature(
    signature: &crate::ProjectExternalSpecSignatureInput,
) -> etas_types::ExternalSpecSignatureInput {
    etas_types::ExternalSpecSignatureInput {
        path: signature.path.clone(),
        kind: convert_external_spec_kind(signature.kind),
        param_names: signature.param_names.clone(),
        generic_params: convert_external_generic_params(&signature.generic_params),
        callable: signature
            .callable
            .as_ref()
            .map(convert_external_flow_signature),
        methods: signature
            .methods
            .iter()
            .map(|method| etas_types::ExternalSpecMethodInput {
                name: method.name.clone(),
                updating_receiver: method.updating_receiver,
                receiver_param: method.receiver_param,
                path: method.path.clone(),
                signature: method
                    .signature
                    .as_ref()
                    .map(convert_external_flow_signature),
            })
            .collect(),
        super_specs: signature
            .super_specs
            .iter()
            .map(|bound| etas_types::ExternalSpecBoundInput {
                spec: bound.spec.clone(),
                args: bound.args.iter().map(convert_external_type).collect(),
            })
            .collect(),
    }
}

fn convert_external_spec_kind(
    kind: ProjectExternalSpecKindInput,
) -> etas_types::ExternalSpecKindInput {
    match kind {
        ProjectExternalSpecKindInput::Type => etas_types::ExternalSpecKindInput::Type,
        ProjectExternalSpecKindInput::Callable => etas_types::ExternalSpecKindInput::Callable,
        ProjectExternalSpecKindInput::Trace => etas_types::ExternalSpecKindInput::Trace,
    }
}

fn convert_external_spec_impl(
    implementation: &crate::ProjectExternalSpecImplInput,
) -> Result<etas_types::ExternalSpecImplInput, crate::code::descriptor::ProjectionError> {
    Ok(etas_types::ExternalSpecImplInput {
        owner: implementation.owner.clone(),
        generic_params: convert_external_generic_params(&implementation.generic_params),
        self_type: convert_external_type(&implementation.self_type),
        spec: implementation.spec.clone(),
        args: implementation
            .args
            .iter()
            .map(convert_external_type)
            .collect(),
        methods: implementation.methods.clone(),
    })
}

fn convert_external_type_spec_satisfaction(
    fact: &crate::ProjectExternalTypeSpecSatisfactionInput,
) -> etas_types::ExternalTypeSpecSatisfactionInput {
    etas_types::ExternalTypeSpecSatisfactionInput {
        self_type: convert_external_type(&fact.self_type),
        spec: fact.spec.clone(),
        args: fact.args.iter().map(convert_external_type).collect(),
    }
}

fn convert_external_callable_spec_satisfaction(
    fact: &crate::ProjectExternalCallableSpecSatisfactionInput,
) -> etas_types::ExternalCallableSpecSatisfactionInput {
    etas_types::ExternalCallableSpecSatisfactionInput {
        item: fact.item.clone(),
        spec: fact.spec.clone(),
        args: fact.args.iter().map(convert_external_type).collect(),
    }
}

fn convert_external_trace_spec_conformance(
    fact: &crate::ProjectExternalTraceSpecConformanceInput,
) -> etas_types::ExternalTraceSpecConformanceInput {
    etas_types::ExternalTraceSpecConformanceInput {
        item: fact.item.clone(),
        target: match &fact.target {
            crate::ProjectExternalTraceSpecConformanceTargetInput::Inline => {
                etas_types::ExternalTraceSpecConformanceTargetInput::Inline
            }
            crate::ProjectExternalTraceSpecConformanceTargetInput::Named {
                spec,
                definition,
                args,
            } => etas_types::ExternalTraceSpecConformanceTargetInput::Named {
                spec: spec.clone(),
                definition: definition.clone(),
                args: args.iter().map(convert_external_type).collect(),
            },
        },
    }
}

fn convert_external_named_signature(
    signature: &ProjectExternalNamedSignatureInput,
) -> etas_types::ExternalNamedSignatureInput {
    etas_types::ExternalNamedSignatureInput {
        path: signature.path.clone(),
        generic_params: convert_external_generic_params(&signature.generic_params),
        ty: signature.ty.as_ref().map(convert_external_type),
    }
}

fn convert_external_flow_signature(
    signature: &ProjectExternalFlowSignatureInput,
) -> etas_types::ExternalFlowSignatureInput {
    etas_types::ExternalFlowSignatureInput {
        definition: signature.definition.clone(),
        parameter_interface: parameter_interfaces::from_declaration(
            &signature.param_names,
            signature.params.len(),
            &signature.parameter_defaults,
        ),
        path: signature.path.clone(),
        generic_params: convert_external_generic_params(&signature.generic_params),
        param_names: signature.param_names.clone(),
        params: signature.params.iter().map(convert_external_type).collect(),
        output: convert_external_type(&signature.output),
        effects: signature.effects.as_ref().map(convert_external_effect_row),
    }
}

fn convert_external_agent_signature(
    signature: &ProjectExternalAgentSignatureInput,
) -> etas_types::ExternalAgentSignatureInput {
    etas_types::ExternalAgentSignatureInput {
        path: signature.path.clone(),
        generic_params: convert_external_generic_params(&signature.generic_params),
        input: signature.input.iter().map(convert_external_type).collect(),
        output: signature.output.as_ref().map(convert_external_type),
        effects: signature.effects.as_ref().map(convert_external_effect_row),
    }
}

fn convert_external_tool_signature(
    signature: &ProjectExternalToolSignatureInput,
) -> etas_types::ExternalToolSignatureInput {
    etas_types::ExternalToolSignatureInput {
        path: signature.path.clone(),
        generic_params: convert_external_generic_params(&signature.generic_params),
        input: signature.input.iter().map(convert_external_type).collect(),
        output: convert_external_type(&signature.output),
        effects: signature.effects.as_ref().map(convert_external_effect_row),
    }
}

fn convert_external_action_signature(
    signature: &ProjectExternalActionSignatureInput,
) -> etas_types::ExternalActionSignatureInput {
    etas_types::ExternalActionSignatureInput {
        parameter_interface: parameter_interfaces::from_declaration(
            &signature.param_names,
            signature.params.len(),
            &signature.parameter_defaults,
        ),
        path: signature.path.clone(),
        generic_params: convert_external_generic_params(&signature.generic_params),
        params: signature.params.iter().map(convert_external_type).collect(),
        effect_args: signature
            .effect_args
            .iter()
            .map(convert_external_action_arg_kind)
            .collect(),
        selector_param_names: signature.selector_param_names.clone(),
        selector_defaults: signature
            .selector_defaults
            .iter()
            .map(|arg| arg.as_ref().map(convert_external_effect_arg))
            .collect(),
        output: convert_external_type(&signature.output),
        returns_never: signature.returns_never,
        default_handler_effects: signature
            .default_handler_effects
            .as_ref()
            .map(convert_external_effect_row),
    }
}

pub(super) fn convert_external_generic_params(
    params: &[crate::ProjectExternalCallableGenericParamInput],
) -> Vec<etas_types::ExternalCallableGenericParamInput> {
    params
        .iter()
        .map(|param| etas_types::ExternalCallableGenericParamInput {
            requires_copy: param.requires_copy,
            name: param.name.clone(),
            kind: match param.kind {
                crate::ProjectExternalCallableGenericParamKindInput::Type => {
                    etas_types::ExternalCallableGenericParamKindInput::Type
                }
                crate::ProjectExternalCallableGenericParamKindInput::Effect => {
                    etas_types::ExternalCallableGenericParamKindInput::Effect
                }
            },
            bounds: param
                .bounds
                .iter()
                .map(|bound| etas_types::ExternalSpecBoundInput {
                    spec: bound.spec.clone(),
                    args: bound.args.iter().map(convert_external_type).collect(),
                })
                .collect(),
        })
        .collect()
}

fn convert_external_action_arg_kind(
    kind: &ProjectExternalActionArgKindInput,
) -> etas_types::ExternalActionArgKindInput {
    match kind {
        ProjectExternalActionArgKindInput::Type => etas_types::ExternalActionArgKindInput::Type,
        ProjectExternalActionArgKindInput::MemoryPlace => {
            etas_types::ExternalActionArgKindInput::MemoryPlace
        }
        ProjectExternalActionArgKindInput::StaticResourcePath { ty } => {
            etas_types::ExternalActionArgKindInput::StaticResourcePath { ty: ty.clone() }
        }
        ProjectExternalActionArgKindInput::StringPattern => {
            etas_types::ExternalActionArgKindInput::StringPattern
        }
    }
}

pub(super) fn convert_external_effect_row(
    row: &ProjectExternalEffectRowInput,
) -> etas_types::ExternalEffectRowInput {
    etas_types::ExternalEffectRowInput {
        effects: row
            .effects
            .iter()
            .map(convert_external_effect_ref)
            .collect(),
        tail: row.tail.clone(),
    }
}

fn convert_external_effect_ref(
    effect: &ProjectExternalEffectRefInput,
) -> etas_types::ExternalEffectRefInput {
    etas_types::ExternalEffectRefInput {
        path: effect.path.clone(),
        args: effect
            .args
            .iter()
            .map(convert_external_effect_arg)
            .collect(),
    }
}

pub(super) fn convert_external_effect_arg(
    arg: &ProjectExternalEffectArgInput,
) -> etas_types::ExternalEffectArgInput {
    match arg {
        ProjectExternalEffectArgInput::Type(ty) => {
            etas_types::ExternalEffectArgInput::Type(convert_external_type(ty))
        }
        ProjectExternalEffectArgInput::Path(path) => {
            etas_types::ExternalEffectArgInput::Path(path.clone())
        }
        ProjectExternalEffectArgInput::String(value) => {
            etas_types::ExternalEffectArgInput::String(value.clone())
        }
        ProjectExternalEffectArgInput::Int(value) => {
            etas_types::ExternalEffectArgInput::Int(value.clone())
        }
        ProjectExternalEffectArgInput::Wildcard => etas_types::ExternalEffectArgInput::Wildcard,
    }
}

pub(super) fn convert_external_type(
    ty: &ProjectExternalTypeInput,
) -> etas_types::ExternalTypeInput {
    match ty {
        ProjectExternalTypeInput::AgentContext(method) => {
            etas_types::ExternalTypeInput::AgentContext(method.clone())
        }
        ProjectExternalTypeInput::Existential { bounds } => {
            etas_types::ExternalTypeInput::Existential {
                bounds: bounds
                    .iter()
                    .map(|bound| etas_types::ExternalSpecBoundInput {
                        spec: bound.spec.clone(),
                        args: bound.args.iter().map(convert_external_type).collect(),
                    })
                    .collect(),
            }
        }
        ProjectExternalTypeInput::Primitive(name) => {
            etas_types::ExternalTypeInput::Primitive(name.clone())
        }
        ProjectExternalTypeInput::Var(name) => etas_types::ExternalTypeInput::Var(name.clone()),
        ProjectExternalTypeInput::Parameter { owner, position } => {
            etas_types::ExternalTypeInput::Parameter {
                owner: owner.clone(),
                position: *position,
            }
        }
        ProjectExternalTypeInput::Named(path) => etas_types::ExternalTypeInput::Named(path.clone()),
        ProjectExternalTypeInput::Enum { path, variants } => etas_types::ExternalTypeInput::Enum {
            path: path.clone(),
            variants: variants
                .iter()
                .map(|variant| etas_types::ExternalRecordFieldInput {
                    name: variant.name.clone(),
                    ty: convert_external_type(&variant.ty),
                })
                .collect(),
        },
        ProjectExternalTypeInput::Applied { path, args } => {
            etas_types::ExternalTypeInput::Applied {
                path: path.clone(),
                args: args.iter().map(convert_external_type).collect(),
            }
        }
        ProjectExternalTypeInput::Alias { path, target } => etas_types::ExternalTypeInput::Alias {
            path: path.clone(),
            target: Box::new(convert_external_type(target)),
        },
        ProjectExternalTypeInput::Nominal {
            path,
            representation,
        } => etas_types::ExternalTypeInput::Nominal {
            path: path.clone(),
            representation: representation
                .as_ref()
                .map(|representation| Box::new(convert_external_type(representation))),
        },
        ProjectExternalTypeInput::Array(element) => {
            etas_types::ExternalTypeInput::Array(Box::new(convert_external_type(element)))
        }
        ProjectExternalTypeInput::List(element) => {
            etas_types::ExternalTypeInput::List(Box::new(convert_external_type(element)))
        }
        ProjectExternalTypeInput::Map { key, value } => etas_types::ExternalTypeInput::Map {
            key: Box::new(convert_external_type(key)),
            value: Box::new(convert_external_type(value)),
        },
        ProjectExternalTypeInput::Set(element) => {
            etas_types::ExternalTypeInput::Set(Box::new(convert_external_type(element)))
        }
        ProjectExternalTypeInput::Range(index) => {
            etas_types::ExternalTypeInput::Range(Box::new(convert_external_type(index)))
        }
        ProjectExternalTypeInput::Slice(element) => {
            etas_types::ExternalTypeInput::Slice(Box::new(convert_external_type(element)))
        }
        ProjectExternalTypeInput::Option(inner) => {
            etas_types::ExternalTypeInput::Option(Box::new(convert_external_type(inner)))
        }
        ProjectExternalTypeInput::Result { ok, err } => etas_types::ExternalTypeInput::Result {
            ok: Box::new(convert_external_type(ok)),
            err: Box::new(convert_external_type(err)),
        },
        ProjectExternalTypeInput::Record { fields } => etas_types::ExternalTypeInput::Record {
            fields: fields.iter().map(convert_external_record_field).collect(),
        },
        ProjectExternalTypeInput::Tuple(elements) => etas_types::ExternalTypeInput::Tuple(
            elements.iter().map(convert_external_type).collect(),
        ),
        ProjectExternalTypeInput::Function {
            input,
            output,
            effects,
        } => etas_types::ExternalTypeInput::Function {
            input: input.iter().map(convert_external_type).collect(),
            output: Box::new(convert_external_type(output)),
            effects: effects.as_ref().map(convert_external_effect_row),
        },
        ProjectExternalTypeInput::Task { output, effects } => etas_types::ExternalTypeInput::Task {
            output: Box::new(convert_external_type(output)),
            effects: convert_external_effect_row(effects),
        },
        ProjectExternalTypeInput::Handler {
            handled,
            produced,
            result,
        } => etas_types::ExternalTypeInput::Handler {
            handled: convert_external_effect_row(handled),
            produced: produced.as_ref().map(convert_external_effect_row),
            result: result
                .as_ref()
                .map(|result| Box::new(convert_external_type(result))),
        },
        ProjectExternalTypeInput::Trust { wrapper, inner } => {
            etas_types::ExternalTypeInput::Trust {
                wrapper: wrapper.clone(),
                inner: Box::new(convert_external_type(inner)),
            }
        }
        ProjectExternalTypeInput::Prompt => etas_types::ExternalTypeInput::Prompt,
        ProjectExternalTypeInput::PromptPart => etas_types::ExternalTypeInput::PromptPart,
        ProjectExternalTypeInput::Message(inner) => {
            etas_types::ExternalTypeInput::Message(Box::new(convert_external_type(inner)))
        }
        ProjectExternalTypeInput::MemorySelection(inner) => {
            etas_types::ExternalTypeInput::MemorySelection(Box::new(convert_external_type(inner)))
        }
        ProjectExternalTypeInput::Store { key, value } => etas_types::ExternalTypeInput::Store {
            key: Box::new(convert_external_type(key)),
            value: Box::new(convert_external_type(value)),
        },
        ProjectExternalTypeInput::MemoryRegion(schema) => {
            etas_types::ExternalTypeInput::MemoryRegion(Box::new(convert_external_type(schema)))
        }
        ProjectExternalTypeInput::ResourceHandle { name, args } => {
            etas_types::ExternalTypeInput::ResourceHandle {
                name: name.clone(),
                args: args.iter().map(convert_external_type).collect(),
            }
        }
    }
}

fn convert_external_record_field(
    field: &ProjectExternalRecordFieldInput,
) -> etas_types::ExternalRecordFieldInput {
    etas_types::ExternalRecordFieldInput {
        name: field.name.clone(),
        ty: convert_external_type(&field.ty),
    }
}

fn std_signature_input(
    context: &ProjectContext,
    hir: &etas_hir::HirProgram,
) -> etas_types::StdSignatureInput {
    let registry = context.std_registry.as_ref();
    let mut input = etas_types::StdSignatureInput::default();
    if context.input.options.standard_library_mode == crate::StandardLibraryMode::SourceBootstrap {
        input.role_bindings = super::super::hir::native_role::bindings(
            hir,
            context.input.options.standard_library_mode,
        )
        .0;
    }

    if let Some(resolved_imports) = context.resolved_imports.as_ref() {
        for resolved in &resolved_imports.imports {
            let ImportTarget::StdItem { symbol, .. } = &resolved.target else {
                continue;
            };
            let Some(std_symbol) = registry.symbol(*symbol) else {
                continue;
            };
            let Some(binding_symbol) = hir_module_for_source_module(context, resolved.from)
                .and_then(|hir_module| hir.modules_arena.get(hir_module))
                .and_then(|module| {
                    import_binding_symbol_for_import(
                        module,
                        resolved.import.source,
                        resolved.span,
                        &resolved.local_name,
                    )
                })
            else {
                continue;
            };
            input
                .symbol_bindings
                .push(etas_types::StdSymbolBindingInput {
                    symbol: binding_symbol,
                    qualified_path: std_symbol.qualified_path.clone(),
                });
        }
    }

    if let Some(resolved_imports) = context.resolved_imports.as_ref() {
        let wildcard_counts = wildcard_import_name_counts(&resolved_imports.wildcard_imports);
        for wildcard in &resolved_imports.wildcard_imports {
            for (name, target) in &wildcard.targets {
                let ImportTarget::StdItem { symbol, .. } = target else {
                    continue;
                };
                if wildcard_counts
                    .get(&(wildcard.from, wildcard.from_part, name.clone()))
                    .copied()
                    .unwrap_or_default()
                    != 1
                {
                    continue;
                }
                let Some(std_symbol) = registry.symbol(*symbol) else {
                    continue;
                };
                let Some(binding_symbol) = wildcard_alias_symbol(context, wildcard, name) else {
                    continue;
                };
                input
                    .symbol_bindings
                    .push(etas_types::StdSymbolBindingInput {
                        symbol: binding_symbol,
                        qualified_path: std_symbol.qualified_path.clone(),
                    });
            }
        }
    }

    for symbol in hir.symbols.iter() {
        if hir.source_import_targets.contains_key(&symbol.id) {
            continue;
        }
        let etas_hir::SymbolDef::ImportAlias { path, origin } = &symbol.def else {
            continue;
        };
        if !matches!(
            origin,
            etas_hir::ImportAliasOrigin::StdPrelude
                | etas_hir::ImportAliasOrigin::StdEnumVariant { .. }
        ) {
            continue;
        }
        let Some(std_symbol) = registry.lookup_qualified(path) else {
            continue;
        };
        input
            .symbol_bindings
            .push(etas_types::StdSymbolBindingInput {
                symbol: symbol.id,
                qualified_path: std_symbol.qualified_path.clone(),
            });
    }

    if context.standard_library_interface().is_some() {
        input.symbol_bindings.retain(|binding| {
            registry
                .lookup_qualified(&binding.qualified_path)
                .is_none_or(|symbol| registry.declaration_key(symbol.id).is_none())
        });
    }
    input
}

fn hir_module_for_source_module(
    context: &ProjectContext,
    source_module: ModuleId,
) -> Option<etas_hir::HirModuleId> {
    let hir = context.hir.as_ref().map(|output| &output.hir)?;
    let modules = context.modules.as_ref()?;
    let module_info = modules.modules.get(source_module)?;
    hir.modules.iter().find_map(|hir_module| {
        let hir_module_data = hir.modules_arena.get(*hir_module)?;
        let path = hir_module_data.name.as_ref()?;
        (path
            .segments
            .iter()
            .map(|segment| segment.name.as_str())
            .eq(module_info.path.segments.iter().map(String::as_str)))
        .then_some(*hir_module)
    })
}

fn source_signature_input(hir: &etas_hir::HirProgram) -> etas_types::SourceSignatureInput {
    let mut symbol_bindings = hir
        .source_import_targets
        .iter()
        .map(|(symbol, target)| etas_types::SourceSymbolBindingInput {
            symbol: *symbol,
            target: *target,
        })
        .collect::<Vec<_>>();
    symbol_bindings.sort_by_key(|binding| binding.symbol);
    etas_types::SourceSignatureInput { symbol_bindings }
}

fn import_binding_symbol_for_import(
    module: &etas_hir::HirModule,
    source: etas_core::SourceId,
    span: etas_core::Span,
    local_name: &str,
) -> Option<etas_hir::SymbolId> {
    module.imports.iter().find_map(|import| {
        let binding = import.binding.as_ref()?;
        (binding.local_name == local_name && import.span.source == source && import.span == span)
            .then_some(binding.symbol)
    })
}

fn wildcard_alias_symbol(
    context: &ProjectContext,
    wildcard: &ResolvedWildcardImport,
    name: &str,
) -> Option<etas_hir::SymbolId> {
    let hir = context.hir.as_ref().map(|output| &output.hir)?;
    let modules = context.modules.as_ref()?;
    let part = modules.parts.get(wildcard.from_part)?;
    let hir_module = hir_module_for_source_module(context, wildcard.from)?;
    let part_scope = hir_part_scope(hir, hir_module, part.source)?;
    let symbol = hir.scopes.lookup_local(part_scope, name)?;
    let symbol_data = hir.symbols.get(symbol)?;
    let etas_hir::SymbolDef::ImportAlias { path, origin } = &symbol_data.def else {
        return None;
    };
    if *origin != etas_hir::ImportAliasOrigin::SourceImport {
        return None;
    }
    let expected_path = wildcard
        .targets
        .get(name)?
        .catalog_path(context.module_catalog.as_ref()?)?;
    (path == &expected_path).then_some(symbol)
}

fn hir_part_scope(
    hir: &etas_hir::HirProgram,
    hir_module: etas_hir::HirModuleId,
    source: etas_core::SourceId,
) -> Option<etas_hir::ScopeId> {
    let module_scope = hir.modules_arena.get(hir_module)?.scope;
    hir.scopes.iter().find_map(|scope| {
        (scope.owner == etas_hir::ScopeOwner::Module(hir_module)
            && scope.parent == Some(module_scope)
            && scope.span.source == source)
            .then_some(scope.id)
    })
}

fn wildcard_import_name_counts(
    wildcard_imports: &[ResolvedWildcardImport],
) -> HashMap<(ModuleId, crate::ModulePartId, String), usize> {
    let mut counts = HashMap::new();
    for wildcard in wildcard_imports {
        for name in &wildcard.exported_names {
            *counts
                .entry((wildcard.from, wildcard.from_part, name.clone()))
                .or_insert(0) += 1;
        }
    }
    counts
}

impl crate::StandardLibraryInterface {
    pub fn prepare_imported_signatures(
        &self,
        registry: std::sync::Arc<etas_std::StdRegistry>,
    ) -> Result<etas_types::PreparedExternalSignatures, String> {
        let mut environment = crate::ProjectEnvironmentInput::default();
        self.append_environment(&mut environment);
        let reflection = reflection::signature_input_for_environment(&registry, Some(&environment))
            .map_err(|error| error.to_string())?;
        etas_types::prepare_external_signatures(registry, self.prepare_signatures()?, reflection)
    }

    /// Normalize complete source-owned signatures once, before installation.
    pub fn prepare_signatures(&self) -> Result<etas_types::ExternalPublicMetadataInput, String> {
        let mut environment = crate::ProjectEnvironmentInput::default();
        self.append_environment(&mut environment);
        convert_external_metadata(&environment.external_public_metadata[0], &environment)
            .map_err(|error| error.to_string())
    }
}
