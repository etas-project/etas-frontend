use etas_core::Diagnostic;
use etas_hir_analysis::HirAnalysisContext;
use etas_utils::{PassResult, Pipeline};

use crate::{
    EffectAnalysisOutput, EffectOutput, EffectPipelineError, EffectRegistry, EffectStage,
    EffectUnit,
};

use super::passes::build_effect_pipeline;
use super::{
    EffectAnalysisMode, EffectPipelineArtifacts, EffectPipelineInput, EffectPipelineOutput,
};

pub(super) enum RegistrySource {
    CheckedTypes,
    Prepared(Box<super::PreparedEffectRegistry>),
    Consumed,
}

pub(super) struct EffectPipelineContext<'a> {
    pub(super) input: EffectPipelineInput<'a>,
    pub(super) registry_source: RegistrySource,
    pub(super) session: Option<&'a mut super::EffectRoundSession>,
    pub(super) analysis_context: HirAnalysisContext,
    pub(super) type_indexes: std::sync::Arc<crate::infer::semantics::latent_shape::TypeIndexes>,
    pub(super) registry: Option<EffectRegistry>,
    pub(super) frozen_calls: Option<std::sync::Arc<crate::FrozenCallableEnvironment>>,
    pub(super) units: Option<Vec<EffectUnit>>,
    pub(super) memory_provenance:
        Option<std::sync::Arc<crate::infer::memory_provenance::MemoryProvenanceQuery<'a>>>,
    pub(super) registry_diagnostics: Vec<Diagnostic>,
    pub(super) artifacts: Option<EffectPipelineArtifacts>,
    pub(super) analysis: Option<EffectAnalysisOutput>,
    pub(super) analysis_mode: EffectAnalysisMode<'a>,
    pub(super) captured_analysis: Option<std::sync::Arc<EffectAnalysisOutput>>,
    pub(super) effects: Option<EffectOutput>,
    pub(super) trace_partition: Option<crate::trace_spec::TracePartition>,
    pub(super) trace_spec_demand: super::TraceSpecDemand,
    pub(super) trace_spec_models: Option<crate::trace_spec::TraceSpecModelStore>,
    pub(super) trace_spec_analysis: Option<crate::trace_spec::TraceSpecAnalysisOutput>,
    pub(super) trace_static_dispositions: Option<crate::trace_spec::TraceStaticDispositions>,
    pub(super) residual_monitor_plans: Option<crate::residual::ResidualMonitorPlans>,
    pub(super) verified_residual_plans: Option<crate::residual::VerifiedResidualPlans>,
    pub(super) failure: Option<EffectPipelineError>,
}

impl<'a> EffectPipelineContext<'a> {
    pub(super) fn new(input: EffectPipelineInput<'a>) -> Self {
        Self {
            analysis_context: HirAnalysisContext::new(input.hir),
            type_indexes: Default::default(),
            input,
            session: None,
            registry_source: RegistrySource::CheckedTypes,
            registry: None,
            frozen_calls: None,
            units: None,
            memory_provenance: None,
            registry_diagnostics: Vec::new(),
            artifacts: None,
            analysis: None,
            analysis_mode: EffectAnalysisMode::Compute,
            captured_analysis: None,
            effects: None,
            trace_partition: None,
            trace_spec_demand: super::TraceSpecDemand::Full,
            trace_spec_models: None,
            trace_spec_analysis: None,
            trace_static_dispositions: None,
            residual_monitor_plans: None,
            verified_residual_plans: None,
            failure: None,
        }
    }

    pub(super) fn into_output(self) -> Result<EffectPipelineOutput, EffectPipelineError> {
        Ok(EffectPipelineOutput {
            artifacts: self
                .artifacts
                .ok_or(EffectPipelineError::MissingStageArtifact {
                    stage: EffectStage::Emit,
                    artifact: "pipeline artifacts",
                })?,
            effects: self
                .effects
                .ok_or(EffectPipelineError::MissingStageArtifact {
                    stage: EffectStage::Emit,
                    artifact: "effect output",
                })?,
            trace_specs: super::TraceSpecPipelineAnalysis {
                analysis: self.trace_spec_analysis.ok_or(
                    EffectPipelineError::MissingStageArtifact {
                        stage: EffectStage::Emit,
                        artifact: "trace spec analysis",
                    },
                )?,
                dispositions: self.trace_static_dispositions.ok_or(
                    EffectPipelineError::MissingStageArtifact {
                        stage: EffectStage::Emit,
                        artifact: "trace static dispositions",
                    },
                )?,
                residual_plans: self.verified_residual_plans.ok_or(
                    EffectPipelineError::MissingStageArtifact {
                        stage: EffectStage::Emit,
                        artifact: "verified residual plans",
                    },
                )?,
            },
        })
    }

    pub(super) fn fail(&mut self, error: EffectPipelineError) -> PassResult {
        if let EffectPipelineError::Interrupted(interruption) = &error {
            let result = PassResult::interrupted(interruption.clone());
            self.failure = Some(error);
            return result;
        }
        let message = error.to_string();
        self.failure = Some(error);
        PassResult::failed(message)
    }
}

pub(super) fn effect_pipeline<'a>(replay: bool) -> Pipeline<EffectPipelineContext<'a>> {
    build_effect_pipeline(replay)
}
