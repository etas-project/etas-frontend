use etas_utils::{
    ArtifactSet, Pass, PassContext, PassDescriptor, PassKind, PassManager, PassResult,
    PreservedArtifacts,
};

use etas_core::{Diagnostic, DiagnosticCode, EffectDiagnosticCode, Severity};

use crate::{CheckedProgramData, ProjectContext, SourceBundle};

use crate::passes::artifacts::{
    CALLABLE_INSTANTIATIONS, CHECKED_PROJECT, CHECKED_REFLECTION_TARGETS,
    CHECKED_STD_LIBRARY_IMPLEMENTATIONS, CONCURRENCY_FACTS, CPU_PARALLEL_ELIGIBILITY,
    DEFINITION_SOURCES, EFFECT_OUTPUT, GENERIC_EFFECT_BINDINGS, HANDLER_INSTANTIATIONS, HIR_OUTPUT,
    INTERPRETER_SUPPORT, MODULE_INDEX, PROJECT_ENTRY, REACHABILITY_FACTS, RESIDUAL_BACKEND_SUPPORT,
    RESOLVED_IMPORTS, TOP_LEVEL_LET_FACTS, TYPE_OUTPUT, VALIDATED_EXTERNAL_ENVIRONMENT,
    VALIDATED_ITEM_ANNOTATIONS, VERIFIED_RESIDUAL_PLANS,
};

pub struct BuildCheckedProjectPass;

impl Pass<ProjectContext> for BuildCheckedProjectPass {
    fn descriptor(&self) -> PassDescriptor {
        PassDescriptor::new("BuildCheckedProjectPass", PassKind::Emit)
            .requires(ArtifactSet::from([
                HIR_OUTPUT,
                CHECKED_STD_LIBRARY_IMPLEMENTATIONS,
                MODULE_INDEX,
                RESOLVED_IMPORTS,
                TOP_LEVEL_LET_FACTS,
                TYPE_OUTPUT,
                CHECKED_REFLECTION_TARGETS,
                EFFECT_OUTPUT,
                CONCURRENCY_FACTS,
                CPU_PARALLEL_ELIGIBILITY,
                VERIFIED_RESIDUAL_PLANS,
                RESIDUAL_BACKEND_SUPPORT,
                INTERPRETER_SUPPORT,
                PROJECT_ENTRY,
                REACHABILITY_FACTS,
                VALIDATED_EXTERNAL_ENVIRONMENT,
                DEFINITION_SOURCES,
                VALIDATED_ITEM_ANNOTATIONS,
                CALLABLE_INSTANTIATIONS,
                GENERIC_EFFECT_BINDINGS,
                HANDLER_INSTANTIATIONS,
            ]))
            .produces(ArtifactSet::one(CHECKED_PROJECT))
    }

    fn run(
        &mut self,
        context: &mut ProjectContext,
        _pass_context: &PassContext<ProjectContext>,
        _manager: &mut PassManager<ProjectContext>,
    ) -> PassResult {
        context.checked = None;
        if !has_blocking_static_diagnostics(&context.diagnostics) {
            if let Err(reason) = crate::passes::execution::validate_residual_publication(context) {
                return PassResult::failed(reason);
            }
            let Some(resolved_imports) = context.resolved_imports.as_ref() else {
                return PassResult::failed(
                    "checked definition environment is missing resolved imports",
                );
            };
            let Some(definition_sources) = context.definition_sources.as_ref() else {
                return PassResult::failed(
                    "checked definition environment is missing its native source archive",
                );
            };
            let Some(hir_item_bindings) = context.hir_item_bindings.as_ref() else {
                return PassResult::failed("checked project is missing AST/HIR item bindings");
            };
            let hir = context.hir.as_ref().expect("HIR output should exist");
            let modules = context.modules.as_ref().expect("module index should exist");
            let top_level_lets = context
                .top_level_lets
                .as_ref()
                .expect("top-level let facts should exist");
            let types = context.types.as_ref().expect("type output should exist");
            let Some(reflection_targets) = &context.reflection_targets else {
                return PassResult::failed(
                    "checked project is missing resolved reflection targets",
                );
            };
            if let Err(reason) = reflection_targets.validate_owner(&types.facts) {
                return PassResult::failed(reason);
            }
            if !types.facts.deferred_handler_instantiations.is_empty() {
                return PassResult::failed(
                    "checked project has unproved handler request instantiations",
                );
            }
            let effects = context
                .effects
                .as_ref()
                .expect("effect output should exist");
            let Some(concurrency) = context.concurrency.as_ref() else {
                return PassResult::failed("checked project is missing concurrency facts");
            };
            let Some(cpu_parallel) = context.cpu_parallel.as_ref() else {
                return PassResult::failed("checked project is missing CPU parallel eligibility");
            };
            let Some(checked_std_library_implementations) =
                context.checked_std_library_implementations.as_ref()
            else {
                return PassResult::failed(
                    "checked project is missing standard library implementation facts",
                );
            };
            let effect_artifacts = context
                .effect_pipeline_artifacts
                .as_ref()
                .expect("effect pipeline artifacts should exist");
            let entry = context
                .entry
                .as_ref()
                .expect("project entry fact should exist");
            let reachability = context
                .reachability
                .as_ref()
                .expect("reachability facts should exist");
            let Some(definition_environment) = context.validated_external_environment.as_ref()
            else {
                return PassResult::failed(
                    "checked definition environment is missing validated external metadata",
                );
            };
            let environment = definition_environment.environment();
            let Some(instantiations) = &context.native_instantiations else {
                return PassResult::failed("checked program is missing prepared invocation types");
            };
            let (Some(residual_plans), Some(residual_support)) =
                (&context.residual_plans, &context.residual_support)
            else {
                return PassResult::failed("checked project requires verified residual artifacts");
            };
            let residual = match crate::residual::CheckedResidualPlans::new(
                residual_plans,
                residual_support,
                &context.input.options.residual_target,
                context.residual_identities.clone(),
                context
                    .candidate
                    .as_ref()
                    .is_some_and(|candidate| candidate.bound_application.is_some()),
                context
                    .candidate
                    .as_ref()
                    .map_or_else(Default::default, |candidate| candidate.descriptor_limits),
            ) {
                Ok(residual) => residual,
                Err(reason) => return PassResult::failed(reason),
            };
            let freeze = etas_utils::compiler_memory::stage("frontend.freeze_application");
            let mut data = CheckedProgramData {
                entry_interfaces: crate::project::EntryInterfaces::lower(
                    &hir.hir,
                    &types.facts,
                    &types.store,
                    &effects.facts,
                    entry.resolved.as_ref().map(|e| e.item),
                ),
                archived_effects: None,
                archived_item_summaries: None,
                archived_callable_symbols: None,
                archived_callable_proofs: None,
                standard_requirements: Default::default(),
                lowered_methods_sdk_required: None,
                entry_run_cache: None,
                definition_catalog_cache: std::sync::Arc::default(),
                semantic_dependencies: std::sync::Arc::default(),
                reflection_targets: reflection_targets.clone(),
                foreign_type_bindings: context
                    .candidate
                    .as_ref()
                    .and_then(|candidate| candidate.bound_application.as_ref())
                    .map(|application| application.foreign_type_bindings.clone())
                    .unwrap_or_default(),
                native_instantiations: instantiations.clone(),
                compiler_version: crate::FRONTEND_COMPILER_VERSION.to_owned(),
                std_registry: context.std_registry.clone(),
                standard_library: context.standard_library.clone(),
                standard_library_interface: context.standard_library_interface.clone().or_else(
                    || {
                        context
                            .standard_library
                            .as_ref()
                            .map(|library| library.interface.clone())
                    },
                ),
                toolchain_base: None,
                checked_std_library_implementations: checked_std_library_implementations.clone(),
                project_environment_fingerprint: definition_environment.fingerprint().to_owned(),
                dependency_metadata_fingerprints: definition_environment.dependency_fingerprints(),
                sources: SourceBundle {
                    stable_source_keys: context
                        .sources
                        .as_ref()
                        .map(|sources| sources.stable_source_keys.clone())
                        .unwrap_or_default(),
                    sources: context
                        .sources
                        .as_ref()
                        .map(|sources| {
                            sources
                                .files
                                .iter()
                                .map(|source| source.to_core_source_file())
                                .collect()
                        })
                        .unwrap_or_default(),
                },
                module_index: modules.clone(),
                hir_item_bindings: std::sync::Arc::new(hir_item_bindings.clone()),
                resolved_imports: resolved_imports.clone(),
                definition_sources: definition_sources.clone(),
                definition_environment: definition_environment.clone(),
                frozen_agent_call_boundaries: if context.candidate.is_some() {
                    hir.hir
                        .items
                        .iter()
                        .filter_map(|(item, declaration)| {
                            matches!(declaration, etas_hir::HirItem::Agent(_)).then_some(item)
                        })
                        .chain(types.facts.agent_methods.values().map(|method| method.body))
                        .collect()
                } else {
                    Default::default()
                },
                compile_options: context.input.options.clone(),
                kernels: context.kernels.clone(),
                optimization_report: context.optimization_report.clone(),
                hir: hir.hir.clone(),
                top_level_lets: top_level_lets.clone(),
                types: types.facts.clone(),
                type_store: types.store.clone(),
                effects: effects.facts.clone(),
                concurrency: concurrency.clone(),
                cpu_parallel: cpu_parallel.clone(),
                effect_registry: effect_artifacts.registry.clone(),
                external_tool_schemas: environment
                    .external_public_metadata
                    .iter()
                    .flat_map(|metadata| metadata.tool_schemas.iter().cloned())
                    .collect(),
                entry_fact: entry.clone(),
                entry: entry.resolved.as_ref().map(|entry| entry.item),
                reachability: reachability.clone(),
                residual: std::sync::Arc::default(),
            };
            if let Some(requirements) = context.standard_requirements.take() {
                requirements.publish(&data);
            }
            if !context.collect_body_artifacts {
                // The one-shot entry has completed all source and body passes.
                // Retire their state before materializing the SDK and its
                // checked call sites alongside the application.
                context.units = None;
                context.hir_body_bindings = None;
                context.body_index = None;
                context.module_catalog = None;
                context.resolved_paths = None;
                context.types = None;
                context.definition_sources = None;
                context.parsed_sources.clear();
                context.prepared_effect_registry = None;
                data.release_parsed_sources();
                if context.for_fir {
                    context.hir = None;
                    context.reflection_targets = None;
                    context.effects = None;
                    data.release_inference_for_fir(true);
                }
            }
            if matches!(
                context.input.options.standard_library_mode,
                crate::StandardLibraryMode::SourceBootstrap | crate::StandardLibraryMode::Artifact
            ) {
                // Public library callables need an ABI type even when no body
                // in this compilation references them as a function value.
                let mut types =
                    match std::sync::Arc::try_unwrap(std::mem::take(&mut data.type_store)) {
                        Ok(store) => etas_types::TypeInterner::from_store(store),
                        Err(store) => etas_types::TypeInterner::from_checked_store(&store),
                    };
                let signatures = data
                    .types
                    .item_signatures
                    .iter()
                    .collect::<std::collections::BTreeMap<_, _>>();
                for (item, signature) in signatures {
                    let etas_types::ItemSignature::Flow(signature) = signature else {
                        continue;
                    };
                    let ty = etas_types::Type::Function(etas_types::FlowType {
                        input: signature.params.clone(),
                        output: signature.output,
                        effects: signature.effects.clone(),
                    });
                    types.intern(ty);
                    if let Some(contract) = data
                        .effects
                        .public_contracts
                        .iter()
                        .find(|contract| contract.item == *item)
                    {
                        let row = match crate::project::instantiation::checked_row(
                            &contract.public_row,
                            &data.effect_registry,
                            Some(signature),
                            crate::project::instantiation::owner_effect_parameters(
                                &data.hir,
                                &data.types,
                                *item,
                            ),
                        ) {
                            Ok(row) => row,
                            Err(reason) => return PassResult::failed(reason),
                        };
                        let ty = etas_types::Type::Function(etas_types::FlowType {
                            input: signature.params.clone(),
                            output: signature.output,
                            effects: Some(row),
                        });
                        types.intern(ty);
                    }
                }
                if context.input.options.standard_library_mode
                    == crate::StandardLibraryMode::Artifact
                {
                    let signatures = data
                        .types
                        .std_callable_signatures
                        .iter()
                        .collect::<std::collections::BTreeMap<_, _>>();
                    for signature in signatures.into_values() {
                        types.intern(etas_types::Type::Function(etas_types::FlowType {
                            input: signature.params.clone(),
                            output: signature.output,
                            effects: signature.effects.clone(),
                        }));
                    }
                }
                data.type_store = std::sync::Arc::new(types.into_store());
            }
            drop(freeze);
            if context.for_fir && !context.collect_body_artifacts {
                let _release = etas_utils::compiler_memory::stage("frontend.release_workspaces");
                context.type_environment = None;
                context.hir_lowering = None;
                context.optimization_legality = None;
                context.parsed_source_reuse.clear();
                context.standard_method_loader = None;
                context.residual_plans = None;
                context.residual_support = None;
                context.residual_identities = None;
                context.effect_revision = None;
                // The last editing pass and source diagnostics have completed.
                // Linkage still sees every checked node by its original ID.
                // Resolve the executable closure before freezing. The initial
                // demand query scans symbols and expressions exactly once.
                if context.deferred_standard_library.is_some() {
                    data.requires_executable_standard_library();
                }
                if let Err(reason) = data.hir.freeze_body_pages() {
                    return PassResult::failed(reason);
                }
                if let Some(Err(reason)) = data
                    .reflection_targets
                    .edit_pages(&mut data.types, |facts| facts.freeze_body_columns())
                {
                    return PassResult::failed(reason);
                }
            }
            if let Err(reason) = link_library(context, &mut data) {
                return PassResult::failed(reason);
            }
            let binding = etas_utils::compiler_memory::stage("frontend.bind_residual");
            if context.candidate.is_none() && !residual.is_empty() {
                data.residual = std::sync::Arc::new(residual);
                let binding = match data.residual.bind_ordinary(&data) {
                    Ok(binding) => binding,
                    Err(error) => {
                        return PassResult::failed(format!(
                            "residual plans cannot be bound to their checked revisions: {error:?}"
                        ));
                    }
                };
                let Ok(residual) = std::sync::Arc::try_unwrap(std::mem::take(&mut data.residual))
                else {
                    return PassResult::failed("residual plans were shared before binding");
                };
                data.residual = std::sync::Arc::new(residual.with_binding(binding));
            } else {
                data.residual = std::sync::Arc::new(residual);
            }
            drop(binding);
            let _publish = etas_utils::compiler_memory::stage("frontend.publish");
            if data.compile_options.standard_library_mode
                == crate::StandardLibraryMode::SourceBootstrap
            {
                data.semantic_dependencies =
                    match crate::project::CheckedSemanticDependencies::build(&data) {
                        Ok(graph) => std::sync::Arc::new(graph),
                        Err(error) => return PassResult::failed(error),
                    };
            }
            let checked = std::sync::Arc::new(data);
            if let Some(cache) = checked
                .standard_library
                .as_ref()
                .and_then(|library| library.run_cache.as_ref())
            {
                cache.set_owner(&checked);
            }
            context.checked = Some(checked);
        }
        PassResult::changed(PreservedArtifacts::All, ArtifactSet::one(CHECKED_PROJECT))
    }
}

/// Neither the unlinked application nor a partially relocated library is
/// published. Only the final checked owner may escape this pass.
fn link_library(context: &ProjectContext, data: &mut CheckedProgramData) -> Result<(), String> {
    // Ordinary plans are bound to their owners' checked revisions only
    // now that every contract fact has been finalized. A candidate
    // binds to its frozen-contract revision when it is emitted.
    if let Some(load) = &context.deferred_standard_library
        && data.requires_executable_standard_library()
    {
        let _load = etas_utils::compiler_memory::stage("sdk.decode");
        match load(data) {
            Ok(library) => data.standard_library = Some(library),
            Err(reason) => return Err(reason),
        }
    }
    let preserves_base = !data.checked_reflections().is_empty();
    if context.for_fir
        && let Some(library) = data
            .standard_library
            .as_mut()
            .and_then(std::sync::Arc::get_mut)
        && let Some(program) = std::sync::Arc::get_mut(&mut library.program)
    {
        program.release_inference_for_fir(false);
        if !preserves_base {
            program.hir.freeze_body_pages()?;
            program
                .reflection_targets
                .edit_pages(&mut program.types, |facts| facts.freeze_body_columns())
                .transpose()?;
        }
    }
    let transient_fir = context.for_fir && !context.collect_body_artifacts && !preserves_base;
    if transient_fir && let Some(interface) = &mut data.standard_library_interface {
        // Trim before the link creates any reverse owner edges. Keep a
        // reusable provider and its checking interface untouched.
        let execution = interface.for_execution(&data.std_registry);
        if let Some(library) = &mut data.standard_library
            && std::sync::Arc::ptr_eq(interface, &library.interface)
            && !std::sync::Arc::ptr_eq(interface, &execution)
        {
            std::sync::Arc::make_mut(library).interface = execution.clone();
            library
                .profile
                .counter("std.queries.released_checking_interface", 1);
        }
        *interface = execution;
    }
    if let Some(library) = data.standard_library.clone() {
        let _link = etas_utils::compiler_memory::stage("sdk.link");
        // Reflection freezes before lowering. Its object budget discounts
        // allocations shared with the installed toolchain revision.
        if !context.for_fir || !data.checked_reflections().is_empty() {
            data.toolchain_base = Some(
                library
                    .program
                    .toolchain_base
                    .clone()
                    .unwrap_or_else(|| library.program.clone()),
            );
        }
        data.standard_library = match library.link_for_execution(data, transient_fir) {
            Ok(library) => Some(library),
            Err(reason) => return Err(reason),
        };
    }
    Ok(())
}

fn has_blocking_static_diagnostics(diagnostics: &[Diagnostic]) -> bool {
    diagnostics.iter().any(|diagnostic| {
        diagnostic.severity == Severity::Error
            && !matches!(
                diagnostic.code,
                DiagnosticCode::Effect(EffectDiagnosticCode::RuntimeRequiredInPhase1)
            )
    })
}
