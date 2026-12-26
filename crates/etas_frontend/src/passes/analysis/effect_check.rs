mod anchors;
mod body_artifacts;
mod external_metadata;
mod json_codec;
pub(super) mod residual_identity;
mod task_rows;

use std::sync::Arc;
use std::time::Instant;

use etas_effects::pipeline::{EffectAnalysisMode, EffectRoundSession};
use etas_utils::{
    ArtifactSet, Pass, PassContext, PassDescriptor, PassKind, PassManager, PassResult,
    PreservedArtifacts,
};

use self::anchors::{ExternalImportAnchorIndex, external_artifact_anchors};
use self::body_artifacts::record_reused_effect_body_artifacts;
use self::external_metadata::{
    external_effect_metadata, external_effect_summaries, external_trace_spec_summaries,
    tool_provider_bindings,
};
use crate::ProjectContext;
use crate::incremental::CheckScope;
use crate::library_hir::{ArchivedEffectTypes, LibraryEffectAnalysisMode, PreparedLibraryEffects};
use crate::passes::artifacts::{
    ANALYSIS_REACHABILITY_FACTS, EFFECT_OUTPUT, HIR_OUTPUT, MODULE_CATALOG, MODULE_INDEX,
    PARSED_SOURCE_SET, PREPARED_EFFECT_REGISTRY, PROJECT_ENTRY, RESOLVED_IMPORTS, SIGNATURE_FACTS,
    SOURCE_SET, TYPE_ENVIRONMENT, TYPE_OUTPUT, VALIDATED_EXTERNAL_ENVIRONMENT,
    VERIFIED_RESIDUAL_PLANS, global_with_diagnostics,
};

pub struct PrepareEffectRegistryPass;

impl Pass<ProjectContext> for PrepareEffectRegistryPass {
    fn descriptor(&self) -> PassDescriptor {
        PassDescriptor::new("PrepareEffectRegistryPass", PassKind::Analysis)
            .requires(ArtifactSet::from([
                HIR_OUTPUT,
                MODULE_INDEX,
                MODULE_CATALOG,
                SIGNATURE_FACTS,
                TYPE_ENVIRONMENT,
                RESOLVED_IMPORTS,
                VALIDATED_EXTERNAL_ENVIRONMENT,
            ]))
            .produces(global_with_diagnostics([PREPARED_EFFECT_REGISTRY]))
    }

    fn run(
        &mut self,
        context: &mut ProjectContext,
        _pass_context: &PassContext<ProjectContext>,
        manager: &mut PassManager<ProjectContext>,
    ) -> PassResult {
        let (
            Some(hir),
            Some(modules),
            Some(signatures),
            Some(type_environment),
            Some(imports),
            Some(environment),
        ) = (
            context.hir.as_ref(),
            context.modules.as_ref(),
            context.signature_types.as_ref(),
            context.type_environment.as_ref(),
            context.resolved_imports.as_ref(),
            context.validated_external_environment.as_ref(),
        )
        else {
            return PassResult::failed(
                "effect registry preparation requires checked signature and import artifacts",
            );
        };
        let environment = environment.environment();
        let Some(catalog) = context.module_catalog.as_ref() else {
            return PassResult::failed("effect preparation requires the module catalog");
        };
        let anchors = ExternalImportAnchorIndex::build(imports, environment, catalog);
        let mut diagnostics = Vec::new();
        let mut metadata =
            match external_effect_metadata(environment, signatures, &anchors, &mut diagnostics) {
                Ok(metadata) => metadata,
                Err(error) => return PassResult::failed(error),
            };
        if let Err(error) = bind_overlay_effects(&hir.hir, modules, environment, &mut metadata) {
            return PassResult::failed(error);
        }
        let prepared = match etas_effects::PreparedEffectRegistry::build(
            &hir.hir,
            signatures,
            type_environment,
            context.std_registry.clone(),
            std::sync::Arc::new(metadata),
            manager.execution_control(),
        ) {
            Ok(prepared) => prepared,
            Err(error) => return pipeline_failure(error),
        };
        context.diagnostics.extend(diagnostics);
        context.prepared_effect_registry = Some(prepared);
        PassResult::changed(
            PreservedArtifacts::All,
            ArtifactSet::one(PREPARED_EFFECT_REGISTRY),
        )
    }
}

fn bind_overlay_effects(
    hir: &etas_hir::HirProgram,
    modules: &crate::ModuleIndex,
    environment: &crate::ProjectEnvironmentInput,
    metadata: &mut etas_effects::DependencyEffectMetadata,
) -> Result<(), String> {
    if !metadata.source_bindings.is_empty() {
        return Err("external metadata must not supply session-local effect bindings".into());
    }
    for (_, item) in hir.items.iter() {
        let etas_hir::HirItem::Effect(effect) = item else {
            continue;
        };
        let Some(module) = modules
            .by_source
            .get(&effect.span.source)
            .and_then(|id| modules.modules.get(*id))
        else {
            continue;
        };
        let crate::ModuleOrigin::DependencySourceOverlay { package, .. } = &module.origin else {
            continue;
        };
        let name = &hir
            .symbols
            .get(effect.symbol)
            .ok_or("overlay effect is missing its symbol")?
            .name;
        let mut path = module.path.segments.clone();
        path.push(name.to_string());
        if !metadata.tags.iter().any(|tag| tag.path == path) {
            continue;
        }
        let origins = environment
            .external_definition_origins
            .iter()
            .find(|input| input.package == *package)
            .ok_or_else(|| {
                format!(
                    "overlay effect `{}` has no checked package origins",
                    path.join(".")
                )
            })?;
        let canonical_module = origins
            .origins
            .modules
            .iter()
            .find(|candidate| candidate.path == module.path.segments)
            .ok_or_else(|| {
                format!(
                    "overlay effect `{}` has no checked module origin",
                    path.join(".")
                )
            })?;
        let matching = origins.origins.declarations.iter().any(|binding| {
            binding.path() == path
                && binding.definition.kind() == etas_code::DefinitionKind::Effect
                && binding.definition.package() == origins.origins.package
                && binding.definition.module() == canonical_module.canonical_path
                && binding.definition.declaration() == binding.declaration
        });
        if !matching {
            return Err(format!(
                "overlay effect `{}` does not match its checked definition origin",
                path.join(".")
            ));
        }
        metadata
            .source_bindings
            .push(etas_effects::DependencySourceEffectBinding {
                symbol: effect.symbol,
                path,
            });
    }
    Ok(())
}

pub struct RunEffectPipelinePass;

impl Pass<ProjectContext> for RunEffectPipelinePass {
    fn descriptor(&self) -> PassDescriptor {
        PassDescriptor::new("RunEffectPipelinePass", PassKind::Transform)
            .requires(ArtifactSet::from([
                HIR_OUTPUT,
                MODULE_INDEX,
                MODULE_CATALOG,
                TYPE_OUTPUT,
                PREPARED_EFFECT_REGISTRY,
                RESOLVED_IMPORTS,
                VALIDATED_EXTERNAL_ENVIRONMENT,
                PROJECT_ENTRY,
                ANALYSIS_REACHABILITY_FACTS,
                SOURCE_SET,
                PARSED_SOURCE_SET,
            ]))
            .produces(global_with_diagnostics([
                TYPE_OUTPUT,
                EFFECT_OUTPUT,
                VERIFIED_RESIDUAL_PLANS,
            ]))
    }

    fn run(
        &mut self,
        context: &mut ProjectContext,
        _pass_context: &PassContext<ProjectContext>,
        manager: &mut PassManager<ProjectContext>,
    ) -> PassResult {
        // Typed reachability can repeat type finalization. Once it has
        // converged, only incremental clients need the per-body deltas.
        if !context.collect_body_artifacts {
            if let Some(cache) = context.fir_cache.take() {
                cache.capture(context);
            }
            context.type_body_outputs.clear();
            context.type_environment = None;
        }
        if let Err(error) = context.load_standard_method_behaviors() {
            return PassResult::failed(error);
        }

        // A source-library bundle requires valid declarations and types before
        // whole-library effect/provenance analysis can produce usable facts.
        if context.input.options.standard_library_mode
            == crate::StandardLibraryMode::SourceBootstrap
            && context
                .diagnostics
                .iter()
                .any(|diagnostic| diagnostic.severity == etas_core::Severity::Error)
        {
            return PassResult::stop();
        }
        let limit = context
            .candidate
            .as_ref()
            .map_or_else(
                etas_code::descriptor::DescriptorLimits::default,
                |candidate| candidate.descriptor_limits,
            )
            .max_nodes;
        let library_analysis = context.library_effect_analysis.clone();
        let mut capture_types = None;
        let analysis_mode = match &library_analysis {
            None => EffectAnalysisMode::Compute,
            Some(LibraryEffectAnalysisMode::Capture(_)) => {
                capture_types = context.types.clone();
                EffectAnalysisMode::Compute
            }
            Some(LibraryEffectAnalysisMode::Replay(snapshot)) => {
                if let Some(types) = &snapshot.types {
                    context.types = Some(etas_types::TypeOutput {
                        facts: types.facts.clone(),
                        store: types.store.clone(),
                        diagnostics: Vec::new(),
                    });
                }
                EffectAnalysisMode::Replay(&snapshot.analysis)
            }
            Some(LibraryEffectAnalysisMode::Prepared(snapshot)) => {
                if let Some(types) = &snapshot.types {
                    context.types = Some(etas_types::TypeOutput {
                        facts: types.facts.clone(),
                        store: types.store.clone(),
                        diagnostics: Vec::new(),
                    });
                }
                EffectAnalysisMode::ReplayPrepared(&snapshot.effects)
            }
        };
        let replaying = matches!(
            analysis_mode,
            EffectAnalysisMode::Replay(_) | EffectAnalysisMode::ReplayPrepared(_)
        );
        // Checked substitutions can append structural types during inference.
        // Otherwise a missing nested substitution restarts the entire Effect
        // pipeline once per layer before task rows can even be refined.
        let materialize_substitutions = !replaying
            && (context.input.options.standard_library_mode
                == crate::StandardLibraryMode::SourceBootstrap
                || (context.input.options.execution_target == crate::ExecutionTarget::Abc
                    && context.candidate.is_none()));
        let diagnostics_before = context.diagnostics.len();
        let mut session = EffectRoundSession::default();
        for _ in 0..limit {
            #[cfg(test)]
            if tests::FRESH.get() {
                session = EffectRoundSession::default();
            }
            let started = Instant::now();
            let mut requested = None;
            let prepared = std::sync::OnceLock::new();
            let mode = if matches!(
                library_analysis,
                Some(LibraryEffectAnalysisMode::Capture(_))
            ) {
                EffectAnalysisMode::CapturePrepared(&prepared)
            } else {
                analysis_mode
            };
            let before = context.types.as_ref().map_or(0, |types| types.store.len());
            let result = if materialize_substitutions {
                let Some(mut input_types) = context.types.clone() else {
                    return PassResult::failed("effect checking requires finalized type output");
                };
                let result = input_types.with_specializations(limit, |types| {
                    self.run_once(
                        context,
                        manager,
                        &mut requested,
                        mode,
                        Some(types),
                        &mut session,
                    )
                });
                match result {
                    Ok(result) => {
                        context.types = Some(input_types);
                        result
                    }
                    Err(error) => {
                        return PassResult::failed(format!(
                            "Effect type materialization failed: {error}"
                        ));
                    }
                }
            } else {
                self.run_once(context, manager, &mut requested, mode, None, &mut session)
            };
            let run_once_ns = started.elapsed().as_nanos() as u64;
            let Some(requested_types) = requested else {
                if matches!(&result.control, etas_utils::PassControl::Continue) {
                    let refine = Instant::now();
                    let changes = match task_rows::refine(context) {
                        Ok(changes) => changes,
                        Err(error) => return PassResult::failed(error),
                    };
                    session.finish_round(
                        started,
                        run_once_ns,
                        refine.elapsed().as_nanos() as u64,
                        (before, context.types.as_ref().unwrap().store.len()),
                        Some(&changes),
                    );
                    if !changes.is_empty() {
                        if replaying {
                            return PassResult::failed(
                                "installed Effect analysis changed task rows on replay",
                            );
                        }
                        context.effects = None;
                        context.effect_pipeline_artifacts = None;
                        context.diagnostics.truncate(diagnostics_before);
                        continue;
                    }
                    let artifacts =
                        Arc::make_mut(context.effect_pipeline_artifacts.as_mut().unwrap());
                    session.publish(artifacts);
                    // The revision store may find matching projection metadata
                    // even when the solver ran. Only analysis replay skips work.
                    let owners = artifacts
                        .units
                        .iter()
                        .filter_map(|unit| unit.owner())
                        .collect::<std::collections::HashSet<_>>()
                        .len();
                    if replaying {
                        context.body_counts.effect_reused = owners;
                    } else {
                        context.body_counts.effect_checked = owners;
                    }
                    if context.collect_body_artifacts
                        && let Err(error) = body_artifacts::project(context)
                    {
                        return PassResult::failed(error);
                    }
                    if let Some(LibraryEffectAnalysisMode::Capture(capture)) = &library_analysis {
                        let effects = prepared
                            .into_inner()
                            .expect("successful Effect facts were captured");
                        let initial = capture_types.as_ref().expect("checked input types");
                        let final_types = context.types.as_ref().expect("checked solved types");
                        let types = (!Arc::ptr_eq(&initial.facts, &final_types.facts)
                            || !Arc::ptr_eq(&initial.store, &final_types.store))
                        .then(|| ArchivedEffectTypes {
                            facts: final_types.facts.clone(),
                            store: final_types.store.clone(),
                        });
                        assert!(
                            capture
                                .set(PreparedLibraryEffects { effects, types })
                                .is_ok()
                        );
                    }
                }
                return result;
            };
            if replaying {
                return PassResult::failed(
                    "installed Effect analysis requires a missing materialized type",
                );
            }
            let types = context.types.as_mut().expect("checked type phase");
            let mut interner = etas_types::TypeInterner::from_store(types.store.as_ref().clone());
            let roots = requested_types
                .into_iter()
                .map(|ty| interner.intern(ty))
                .collect::<Vec<_>>();
            if let Err(error) = etas_types::ty::materialize_representations(&mut interner, roots) {
                return PassResult::failed(format!("Effect type materialization failed: {error}"));
            }
            assert!(
                interner.store().len() > before,
                "requested type must be absent from the checked store"
            );
            types.store = std::sync::Arc::new(interner.into_store());
            session.finish_round(started, run_once_ns, 0, (before, types.store.len()), None);
        }
        pipeline_failure(etas_effects::EffectPipelineError::AnalysisLimitExceeded {
            resource: "request and task row materializations",
            limit,
        })
    }
}

impl RunEffectPipelinePass {
    fn run_once(
        &mut self,
        context: &mut ProjectContext,
        manager: &mut PassManager<ProjectContext>,
        requested: &mut Option<Vec<etas_types::Type>>,
        analysis_mode: EffectAnalysisMode<'_>,
        specialized_types: Option<&etas_types::TypeOutput>,
        session: &mut EffectRoundSession,
    ) -> PassResult {
        context.residual_plans = None;
        context.residual_support = None;
        context.residual_identities = None;
        if let Err(error) = record_reused_effect_body_artifacts(context) {
            return PassResult::failed(error);
        }
        let Some(hir) = context.hir.as_ref() else {
            return PassResult::failed("effect checking requires finalized HIR output");
        };
        let Some(types) = specialized_types.or(context.types.as_ref()) else {
            return PassResult::failed("effect checking requires finalized type output");
        };
        let Some(resolved_imports) = context.resolved_imports.as_ref() else {
            return PassResult::failed(
                "effect checking requires resolved imports for external metadata anchors",
            );
        };
        let Some(validated_environment) = context.validated_external_environment.as_ref() else {
            return PassResult::failed("effect checking requires validated external metadata");
        };
        let environment = validated_environment.environment();
        let standard_package = context.standard_library_interface().and_then(|library| {
            environment
                .external_packages
                .iter()
                .find(|package| package.import_root == library.package.import_root)
                .map(|package| package.id)
        });
        let Some(catalog) = context.module_catalog.as_ref() else {
            return PassResult::failed("effect checking requires the module catalog");
        };
        let mut external_anchors =
            ExternalImportAnchorIndex::build(resolved_imports, environment, catalog);
        if let Some(package) = standard_package {
            external_anchors.add_standard_library(package, &hir.hir, &context.std_registry);
        }
        let mut external_metadata_diagnostics = Vec::new();
        let Some(prepared) = context.prepared_effect_registry.take() else {
            return PassResult::failed("effect checking requires the prepared effect registry");
        };
        let external_effect_metadata = prepared.dependencies().clone();
        let mut external_contracts = match external_metadata::ExternalContractIndex::new(
            environment,
            &context.std_registry,
            context.standard_library_interface(),
        ) {
            Ok(contracts) => contracts,
            Err(error) => return PassResult::failed(error),
        };
        let external_summaries = match external_effect_summaries(
            environment,
            types,
            &mut external_contracts,
            &external_anchors,
            &mut external_metadata_diagnostics,
        ) {
            Ok(summaries) => summaries,
            Err(error) => return PassResult::failed(error),
        };
        let external_implementations = match external_metadata::external_implementations(
            environment,
            types,
            &mut external_contracts,
            &external_anchors,
            &mut external_metadata_diagnostics,
        ) {
            Ok(implementations) => implementations,
            Err(error) => return PassResult::failed(error),
        };
        let external_defaults = match external_metadata::external_parameter_defaults(
            environment,
            types,
            &external_anchors,
        ) {
            Ok(defaults) => defaults,
            Err(error) => return PassResult::failed(error),
        };
        let external_trace_specs = external_trace_spec_summaries(
            environment,
            types,
            &external_anchors,
            &mut external_metadata_diagnostics,
        );
        let external_artifact_anchors = external_artifact_anchors(environment, &external_anchors);
        let tool_bindings = tool_provider_bindings(environment);
        let reachable_items = (context.check_scope == CheckScope::EntryReachable)
            .then_some(context.reachability.as_ref())
            .flatten()
            .map(|reachability| &reachability.analysis_items);
        let Some(source_set) = context.sources.as_ref() else {
            return PassResult::failed("effect checking requires source snapshots");
        };
        let frozen_calls = match &context.candidate {
            Some(candidate) => {
                let Some(modules) = context.modules.as_ref() else {
                    return PassResult::failed("frozen callable binding requires the module index");
                };
                let Some(reachable_items) = reachable_items else {
                    return PassResult::failed(
                        "frozen callable binding requires checked candidate reachability",
                    );
                };
                Some(crate::code::definition::FrozenCalls {
                    sources: source_set.to_source_bundle(),
                    overlay: &candidate.overlay,
                    hir: &hir.hir,
                    types,
                    imports: resolved_imports,
                    modules,
                    std_registry: context.std_registry.as_ref(),
                    limits: candidate.descriptor_limits,
                    reachable_items,
                    foreign_type_bindings: candidate
                        .bound_application
                        .as_ref()
                        .map(|application| application.foreign_type_bindings.as_ref()),
                })
            }
            None => None,
        };
        let Some(modules) = context.modules.as_ref() else {
            return PassResult::failed("residual identity projection requires the module index");
        };
        let residual_identity = residual_identity::CheckedResidualIdentities::new(
            residual_identity::CheckedResidualIdentityInput {
                hir: &hir.hir,
                types,
                std_registry: context.std_registry.as_ref(),
                imports: resolved_imports,
                standard_library_mode: context.input.options.standard_library_mode,
                modules,
                sources: source_set,
                parsed: &context.parsed_sources,
                environment: validated_environment,
                overlay: context
                    .candidate
                    .as_ref()
                    .map(|candidate| &candidate.overlay),
                control: manager.execution_control(),
                foreign_type_bindings: context
                    .candidate
                    .as_ref()
                    .and_then(|candidate| candidate.bound_application.as_ref())
                    .map(|application| application.foreign_type_bindings.as_ref()),
                limits: context
                    .candidate
                    .as_ref()
                    .map_or_else(Default::default, |candidate| candidate.descriptor_limits),
            },
        );
        let mut source_snapshots = Vec::new();
        for source in &source_set.files {
            match crate::output::resolve_stable_source_key(
                &source_set.stable_source_keys,
                source.id,
            ) {
                Ok(key) => source_snapshots.push(etas_effects::EffectSourceSnapshot {
                    source: source.id,
                    key,
                    text: &source.text,
                }),
                Err(crate::SourcePackageOriginError::Missing) => {}
                Err(error) => {
                    return PassResult::failed(format!(
                        "invalid stable effect source identity: {error:?}"
                    ));
                }
            }
        }
        let input = etas_effects::EffectPipelineInput {
            external_defaults: &external_defaults,
            source_snapshots: &source_snapshots,
            residual_identity: Some(&residual_identity),
            trace_monitor_projector: Some(&residual_identity),
            external_implementations: &external_implementations,
            frozen_calls: frozen_calls
                .as_ref()
                .map(|provider| provider as &dyn etas_effects::FrozenCallableSummaryProvider),
            hir: &hir.hir,
            types,
            std_registry: context.std_registry.as_ref(),
            dependency_metadata: Some(external_effect_metadata.as_ref()),
            tool_bindings: &tool_bindings,
            external_summaries: &external_summaries,
            external_trace_specs: &external_trace_specs,
            external_artifact_anchors: &external_artifact_anchors,
            reachable_items,
        };
        let result = etas_effects::RunEffectPipeline::run_prepared_round(
            input,
            prepared.clone(),
            manager.execution_control_handle(),
            analysis_mode,
            session,
        );
        let pipeline_output = match result {
            Ok(output) => output,
            Err(etas_effects::EffectPipelineError::TypeMaterializationRequired(ty)) => {
                context.prepared_effect_registry = Some(prepared);
                *requested = Some(ty);
                return PassResult::unchanged();
            }
            Err(error) => return pipeline_failure(error),
        };
        let mut output = pipeline_output.effects;
        match json_codec::validate(&hir.hir, types, &output.facts) {
            Ok(diagnostics) => output.diagnostics.extend(diagnostics),
            Err(reason) => return PassResult::failed(reason),
        }
        match super::session_lease::returned_captures(&hir.hir, types, &output.facts) {
            Ok(diagnostics) => output.diagnostics.extend(diagnostics),
            Err(reason) => return PassResult::failed(reason),
        }
        let residual_plans = pipeline_output.trace_specs.into_residual_plans();
        if !residual_plans.is_empty() {
            // Concrete actions are later projected with exactly the identities
            // that projected these plans' patterns.
            let Some(index) = residual_identity.into_identity_index() else {
                return PassResult::failed("verified residual plans have no identity index");
            };
            context.residual_identities = Some(std::sync::Arc::new(index));
        }
        context.residual_plans = Some(std::sync::Arc::new(residual_plans));
        let Some(entry) = context.entry.as_ref() else {
            return PassResult::failed(
                "effect checking requires the resolved project entry artifact",
            );
        };
        output.facts.interpreter_support.entry = entry
            .resolved
            .as_ref()
            .and_then(|entry| output.facts.interpreter_support.items.get(&entry.item))
            .cloned();
        context.effect_pipeline_artifacts = Some(std::sync::Arc::new(pipeline_output.artifacts));
        context.effect_body_outputs.clear();
        context.diagnostics.extend(external_metadata_diagnostics);
        context
            .diagnostics
            .extend(output.diagnostics.iter().cloned());
        context.effects = Some(output.into());
        context.prepared_effect_registry = Some(prepared);
        PassResult::changed(
            PreservedArtifacts::All,
            ArtifactSet::from([TYPE_OUTPUT, EFFECT_OUTPUT, VERIFIED_RESIDUAL_PLANS]),
        )
    }
}

fn pipeline_failure(error: etas_effects::EffectPipelineError) -> PassResult {
    match error {
        etas_effects::EffectPipelineError::Interrupted(interruption) => {
            PassResult::interrupted(interruption)
        }
        etas_effects::EffectPipelineError::AnalysisLimitExceeded { .. } => {
            PassResult::interrupted(etas_utils::PipelineInterruption {
                kind: etas_utils::PipelineInterruptionKind::ResourceLimit,
                reason: error.to_string(),
            })
        }
        error => PassResult::failed(error.to_string()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Frontend, ProjectInput, SourceInput};
    use etas_effects::pipeline::{RoundReason, with_effect_workers};

    thread_local! {
        pub(super) static FRESH: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    }

    #[test]
    fn reused_task_round_matches_fresh_serial_inference() {
        let mut source = String::from(
            r#"module demo;
import std.task.{Async, Task, Scheduler, run, start, await};
import std.task.scheduler.{park, requeue};
effect Echo { action<T, effect E> task(value: Task<T, ![E]>) -> Task<T, ![E]>; }
flow forward<T, effect E>(value: Task<T, ![E]>) -> Task<T, ![E]> ![Echo::task] {
    return perform Echo::task(value);
}
flow main() -> i32 {
    return run((scheduler: Scheduler) => {
        return handle {
            let task = forward(start(() => 7));
            let value: i32 = await(task);
            value
        } with {
            Echo::task(value) => { resume value; }
            Async::await(task) as continuation => { park(scheduler, task, continuation); }
            Async::yield() as continuation => { requeue(scheduler, continuation, ()); }
        };
    });
}
"#,
        );
        for number in 0..96 {
            source.push_str(&format!(
                "flow local{number}(x: i32) -> i32 ![] {{ return x + {number}; }}\n"
            ));
        }
        let compare = |source: &str| {
            let check = || {
                Frontend.check_project(ProjectInput::single_source(SourceInput::anonymous(source)))
            };
            let incremental = with_effect_workers(8, check);
            FRESH.set(true);
            let reference = with_effect_workers(1, check);
            FRESH.set(false);
            (incremental, reference)
        };
        let (incremental, reference) = compare(&source);
        assert_eq!(incremental.diagnostics, reference.diagnostics);
        assert!(
            incremental.checked.is_some(),
            "{:?}",
            incremental.diagnostics
        );
        let artifacts = incremental.effect_pipeline_artifacts.as_ref().unwrap();
        let rounds = &artifacts.rounds;
        assert_eq!(rounds.len(), 3, "{rounds:?}");
        assert_eq!(rounds[0].reason, RoundReason::MaterializeTypes);
        assert_eq!(rounds[1].reason, RoundReason::RefineTasks);
        assert!(rounds[1].changed_expressions > 0);
        assert_eq!(rounds[1].changed_signatures, 1);
        assert!(rounds[0].affected_units < artifacts.units.len());
        if std::thread::available_parallelism().is_ok_and(|n| n.get() >= 2) {
            assert!(rounds[0].parallel_components > 0, "{rounds:?}");
        }
        assert_eq!(rounds[2].reason, RoundReason::Converged);
        assert!(rounds[1].reused_from_previous_round >= 96);
        assert!(rounds[2].reused_from_previous_round >= 96, "{rounds:?}");
        assert_eq!(
            artifacts
                .pass_timings
                .iter()
                .filter(|t| t.pass == "effects.solve_summaries")
                .count(),
            3
        );
        assert_eq!(
            artifacts
                .pass_timings
                .iter()
                .map(|t| t.duration_ns)
                .sum::<u64>(),
            rounds.iter().map(|r| r.elapsed_ns).sum::<u64>()
        );
        let a = &incremental.effects.as_ref().unwrap().facts;
        let b = &reference.effects.as_ref().unwrap().facts;
        assert_eq!(a.unit_effects, b.unit_effects);
        assert_eq!(a.expr_effects, b.expr_effects);
        assert_eq!(a.stmt_effects, b.stmt_effects);
        assert_eq!(a.generic_effect_rows, b.generic_effect_rows);
        assert_eq!(a.handler_values, b.handler_values);
        assert_eq!(a.handle_applications, b.handle_applications);
        assert_eq!(a.task_calls, b.task_calls);
        assert_eq!(a.performed_actions, b.performed_actions);
        let a = &incremental.types.as_ref().unwrap().facts;
        let b = &reference.types.as_ref().unwrap().facts;
        assert_eq!(a.expr_types, b.expr_types);
        assert_eq!(a.generic_instantiations, b.generic_instantiations);
        assert_eq!(a.action_calls, b.action_calls);
        assert_eq!(a.std_intrinsic_calls, b.std_intrinsic_calls);
        assert_eq!(a.checked_method_calls.len(), b.checked_method_calls.len());
        for (call, method) in &a.checked_method_calls {
            assert_eq!(method.signature, b.checked_method_calls[call].signature);
        }

        source.push_str(
            r#"flow bad() -> unit ![] { perform Console::stdout_write("outside"); return; }"#,
        );
        let (incremental, reference) = compare(&source);
        assert!(incremental.checked.is_none());
        assert!(
            incremental
                .diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code
                    == etas_core::DiagnosticCode::Effect(
                        etas_core::EffectDiagnosticCode::EffectOutsideDeclaredRow
                    )),
            "{:?}",
            incremental.diagnostics
        );
        assert_eq!(incremental.diagnostics, reference.diagnostics);
    }

    #[test]
    fn task_row_closure_preserves_independent_callback_environments() {
        let source = r#"module app;
import std.task.{run, start, Scheduler};
flow leaf() -> i32 ![] { return 4; }
flow capture<T, effect E>(job: () -> T ![E]) -> (() -> T ![E]) ![] {
    return () => job();
}
flow independent() -> i32 ![] {
    let operation = capture(() => leaf());
    return operation();
}
flow main() -> i32 {
    return run((scheduler: Scheduler) => {
        let task = start(() => { return 7; });
        return independent();
    });
}
"#;
        let check =
            || Frontend.check_project(ProjectInput::single_source(SourceInput::anonymous(source)));
        let incremental = with_effect_workers(1, check);
        FRESH.set(true);
        let reference = with_effect_workers(1, check);
        FRESH.set(false);
        assert_eq!(incremental.diagnostics, reference.diagnostics);
        assert!(
            incremental.checked.is_some(),
            "{:?}",
            incremental.diagnostics
        );
        let rounds = &incremental
            .effect_pipeline_artifacts
            .as_ref()
            .unwrap()
            .rounds;
        assert!(
            rounds
                .iter()
                .any(|round| round.reason == RoundReason::RefineTasks
                    && round.changed_signatures == 0),
            "{rounds:?}"
        );
        assert!(
            rounds.last().unwrap().reused_from_previous_round > 0,
            "{rounds:?}"
        );
        let a = &incremental.effects.as_ref().unwrap().facts;
        let b = &reference.effects.as_ref().unwrap().facts;
        assert!(!a.callable_environments.is_empty());
        assert_eq!(a.callable_environments, b.callable_environments);
        assert_eq!(a.parameter_projections, b.parameter_projections);
        assert_eq!(
            a.external_parameter_projections,
            b.external_parameter_projections
        );
        assert_eq!(a.unit_effects, b.unit_effects);
        assert_eq!(a.task_calls, b.task_calls);
        assert_eq!(a.generic_effect_rows, b.generic_effect_rows);
        assert_eq!(a.handle_applications, b.handle_applications);
    }

    #[test]
    fn effect_resource_exhaustion_preserves_its_operational_failure_kind() {
        let result = pipeline_failure(etas_effects::EffectPipelineError::AnalysisLimitExceeded {
            resource: "metadata callable nodes",
            limit: 100,
        });
        let etas_utils::PassControl::Failed(failure) = result.control else {
            panic!("resource limit must stop the pass");
        };
        assert!(matches!(
            failure.interruption,
            Some(etas_utils::PipelineInterruption {
                kind: etas_utils::PipelineInterruptionKind::ResourceLimit,
                ..
            })
        ));
        assert!(failure.message.contains("metadata callable nodes"));
        assert!(result.produced.is_empty());
    }

    #[test]
    fn inconsistent_callable_facts_are_not_reported_as_a_resource_limit() {
        let result = pipeline_failure(etas_effects::EffectPipelineError::InvalidCallableFacts {
            reason: "missing checked graph".into(),
        });
        let etas_utils::PassControl::Failed(failure) = result.control else {
            panic!("missing facts must stop the pass");
        };
        assert!(failure.interruption.is_none());
        assert!(failure.message.contains("missing checked graph"));
        assert!(result.produced.is_empty());
    }
}
