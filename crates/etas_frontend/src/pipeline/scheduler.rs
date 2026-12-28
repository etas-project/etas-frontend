use etas_core::SourceId;
use etas_utils::{PassControl, PassManager, PassRunRecord, Pipeline, PipelineConfig};

use crate::incremental::{BodyArtifactReuseInput, CheckScope};
use crate::{ParsedSource, ProjectContext, ProjectInput, ProjectOutput};
use std::{collections::HashMap, sync::Arc};

use super::adapters::project_output_from_context;
use super::passes::{BodySchedule, project_pipeline_for_source_build};

pub(crate) struct FrontendPipelineRun {
    pub(crate) body_counts: crate::BodyCheckCounts,
    pub(crate) output: ProjectOutput,
    pub(crate) reused_artifacts: Vec<etas_cache::ArtifactKey>,
    pub(crate) control: PassControl,
    pub(crate) records: Vec<PassRunRecord>,
    pub(crate) memory_samples: Vec<crate::session::PassMemorySample>,
    pub(crate) candidate_contract: Option<crate::code::contract::CandidateContractAnalysis>,
    pub(crate) candidate_emission: Option<crate::code::service::CandidateEmission>,
    pub(crate) candidate_descriptors: Option<crate::code::pipeline::passes::CandidateDescriptors>,
}

pub(crate) struct FrontendPipelineRequest {
    pub(crate) input: ProjectInput,
    pub(crate) incremental: bool,
    pub(crate) changed_sources: Vec<SourceId>,
    pub(crate) project_wide_change: bool,
    pub(crate) pipeline_plan_change: bool,
    pub(crate) body_artifact_reuse: BodyArtifactReuseInput,
    pub(crate) parsed_source_reuse: HashMap<SourceId, ParsedSource>,
    pub(crate) check_scope: CheckScope,
    pub(crate) collect_body_artifacts: bool,
    pub(crate) for_fir: bool,
    pub(crate) effect_revision: Option<Arc<crate::session::effect_revision::Session>>,
    pub(crate) fir_cache: Option<crate::session::fir_cache::EntryCache>,
    pub(crate) collect_timing: bool,
    pub(crate) std_registry: Arc<etas_std::StdRegistry>,
    pub(crate) standard_library: Option<crate::session::StandardLibraryInput>,
    pub(crate) memory_probe: Option<crate::session::FrontendMemoryProbe>,
}

pub(crate) fn run_check_pipeline(request: FrontendPipelineRequest) -> FrontendPipelineRun {
    run_controlled_check_pipeline(request, None)
}

pub(crate) fn run_controlled_check_pipeline(
    request: FrontendPipelineRequest,
    control: Option<Arc<dyn etas_utils::PipelineExecutionControl>>,
) -> FrontendPipelineRun {
    let FrontendPipelineRequest {
        input,
        incremental,
        changed_sources,
        project_wide_change,
        pipeline_plan_change,
        body_artifact_reuse,
        parsed_source_reuse,
        check_scope,
        collect_body_artifacts,
        for_fir,
        effect_revision,
        fir_cache,
        collect_timing,
        std_registry,
        standard_library,
        memory_probe,
    } = request;
    let optimization_plan = crate::optimization::OptimizationPlan::from_options(&input.options);
    let mut context = if incremental {
        ProjectContext::new_incremental_with_reuse_and_std_registry(
            input,
            changed_sources,
            project_wide_change,
            body_artifact_reuse,
            parsed_source_reuse,
            std_registry,
        )
    } else {
        ProjectContext::new_with_std_registry(input, std_registry)
    }
    .with_check_scope(check_scope);
    context.collect_body_artifacts = collect_body_artifacts;
    context.for_fir = for_fir;
    context.fir_cache = fir_cache;
    context.effect_revision = effect_revision;
    context.pipeline_plan_change = pipeline_plan_change;
    if context.input.options.standard_library_mode == crate::StandardLibraryMode::Artifact {
        match standard_library {
            Some(crate::session::StandardLibraryInput::Executable(library)) => {
                context.standard_library = Some(library);
            }
            Some(crate::session::StandardLibraryInput::Interface(interface)) => {
                context.standard_library_interface = Some(interface);
            }
            Some(crate::session::StandardLibraryInput::Installed {
                interface,
                methods,
                load,
            }) => {
                context.standard_library_interface = Some(interface);
                context.standard_method_loader = Some(methods);
                context.deferred_standard_library = load;
            }
            Some(crate::session::StandardLibraryInput::Deferred { interface, load }) => {
                context.standard_library_interface = Some(interface);
                context.deferred_standard_library = Some(load);
            }
            None => {}
        }
    }
    let schedule = if context.input.options.standard_library_mode
        == crate::StandardLibraryMode::SourceBootstrap
    {
        BodySchedule::SourceBuild
    } else if context.fir_cache.is_some() && context.streams_type_bodies() {
        BodySchedule::LazyCache
    } else {
        BodySchedule::Standard
    };
    run_controlled_context_pipeline(
        context,
        project_pipeline_for_source_build(&optimization_plan, schedule, for_fir),
        collect_timing,
        memory_probe,
        control,
    )
}

pub(crate) fn run_controlled_context_pipeline(
    mut context: ProjectContext,
    mut pipeline: Pipeline<ProjectContext>,
    collect_timing: bool,
    memory_probe: Option<crate::session::FrontendMemoryProbe>,
    control: Option<std::sync::Arc<dyn etas_utils::PipelineExecutionControl>>,
) -> FrontendPipelineRun {
    let mut manager =
        PassManager::with_config(PipelineConfig::default().with_timing(collect_timing));
    if context.for_fir {
        manager.set_history(etas_utils::PassHistory::Aggregate);
    }
    if let Some(execution) = control {
        manager.set_execution_control(execution);
    }
    let memory = memory_probe.map(crate::session::MemoryInstrumentation::new);
    if let Some(hook) = &memory {
        manager.add_instrumentation(hook.clone());
    }
    // Standalone checks own the same request scope as compiler-driven checks.
    let result = etas_utils::CompilerExecutor::for_request(8)
        .scope(|| manager.run_pipeline(&mut pipeline, &mut context));
    if etas_utils::compiler_memory::enabled() {
        use etas_utils::compiler_memory::count;
        count("pipeline.max_live_artifacts", manager.max_live_artifacts());
        count(
            "pipeline.live_artifacts",
            manager.available_artifacts().len(),
        );
        count(
            "pipeline.live_artifact_estimate",
            etas_core::memory::MemoryFootprint::of(manager.available_artifacts()).estimated_bytes()
                as usize,
        );
        count("pipeline.history_records", result.records.len());
    }
    let control = result.control.clone();
    let records = result.records;
    let reused_artifacts = context.reused_cache_artifacts.clone();
    let candidate_contract = context
        .candidate
        .as_mut()
        .and_then(|candidate| candidate.contract_analysis.take());
    let candidate_emission = context
        .candidate
        .as_mut()
        .and_then(|candidate| candidate.emission.take());
    let candidate_descriptors = context
        .candidate
        .as_mut()
        .and_then(|candidate| candidate.descriptors.take());
    let body_counts = context.body_counts;
    let output = project_output_from_context(context);
    FrontendPipelineRun {
        body_counts,
        output,
        reused_artifacts,
        control,
        records,
        memory_samples: memory.map(|hook| hook.take_samples()).unwrap_or_default(),
        candidate_contract,
        candidate_emission,
        candidate_descriptors,
    }
}
