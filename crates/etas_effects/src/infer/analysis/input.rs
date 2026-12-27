use crate::{
    AnchoredExternalMetadata, EffectRegistry, ExternalEffectSummaryMetadata,
    ToolProviderBindingMetadata,
};

#[derive(Default)]
pub(crate) struct EffectSourceSnapshots<'a> {
    opaque_equations: std::sync::atomic::AtomicBool,
    pub(crate) equation_types: std::sync::Mutex<std::collections::BTreeSet<etas_types::TypeId>>,
    sources: std::collections::HashMap<etas_core::SourceId, crate::EffectSourceSnapshot<'a>>,
    checked: std::sync::Mutex<
        std::collections::HashMap<
            etas_core::SourceId,
            etas_code::residual::identity::CheckedSourceSnapshot<'a>,
        >,
    >,
}

impl<'a> EffectSourceSnapshots<'a> {
    pub(crate) fn new(
        sources: &[crate::EffectSourceSnapshot<'a>],
        control: Option<&dyn etas_utils::PipelineExecutionControl>,
    ) -> Result<Self, crate::EffectPipelineError> {
        crate::pipeline::validate_source_snapshot_identities(sources, control)?;
        Ok(Self {
            sources: sources
                .iter()
                .map(|source| (source.source, *source))
                .collect(),
            opaque_equations: Default::default(),
            equation_types: Default::default(),
            checked: Default::default(),
        })
    }

    pub(crate) fn record_exit_inputs(&self, exits: &crate::CallableExitSummary) {
        use crate::{CallableOutcome::*, ReturnObservation};
        let mut ids = self.equation_types.lock().unwrap();
        for exit in &exits.exits {
            match &exit.outcome {
                Returned { ty, observation }
                | HandlerFinished { ty, observation }
                | HandlerResumed { ty, observation } => {
                    if matches!(observation, ReturnObservation::CallableSources(_)) {
                        self.mark_opaque_equation();
                    }
                    ids.insert(*ty);
                }
                Raised { error } => {
                    ids.insert(*error);
                }
                NonReturn => {}
            }
        }
        if !exits.parameter_exits.is_empty() {
            self.mark_opaque_equation();
        }
    }
    pub(crate) fn mark_opaque_equation(&self) {
        self.opaque_equations
            .store(true, std::sync::atomic::Ordering::Relaxed);
    }
    pub(crate) fn opaque_equations(&self) -> bool {
        self.opaque_equations
            .load(std::sync::atomic::Ordering::Relaxed)
    }
    pub(crate) fn read_source_identity(&self) -> bool {
        self.checked
            .lock()
            .map_or(true, |sources| !sources.is_empty())
    }

    pub(crate) fn get(
        &self,
        id: etas_core::SourceId,
    ) -> Result<Option<etas_code::residual::identity::CheckedSourceSnapshot<'a>>, ()> {
        let Some(source) = self.sources.get(&id) else {
            return Ok(None);
        };
        let mut checked = self.checked.lock().map_err(|_| ())?;
        Ok(Some(*checked.entry(id).or_insert_with(|| {
            etas_code::residual::identity::CheckedSourceSnapshot::new(
                source.key,
                source.text.as_bytes(),
            )
        })))
    }
}

// Each solver round can retain the previous graph while replacing a few
// frames. Copying the index must not duplicate every frame's origin sets.
pub(crate) type CallableEnvironments = std::sync::Arc<
    std::collections::BTreeMap<
        crate::facts::CallableEnvironmentId,
        std::sync::Arc<crate::facts::CallableEnvironment>,
    >,
>;

#[derive(Clone)]
pub struct EffectAnalysisInput<'a> {
    pub(crate) type_indexes: std::sync::Arc<super::super::semantics::latent_shape::TypeIndexes>,
    pub external_defaults:
        &'a [AnchoredExternalMetadata<crate::ExternalParameterDefaultMetadata>],
    pub external_parameter_projections: std::sync::Arc<
        std::collections::BTreeMap<
            etas_code::CodeFingerprint,
            crate::facts::ExternalParameterProjection,
        >,
    >,
    pub(crate) spec_unit_targets: std::sync::Arc<
        std::collections::HashMap<
            etas_hir::HirItemId,
            std::collections::BTreeSet<crate::EffectUnit>,
        >,
    >,
    pub(crate) spec_method_targets: std::sync::Arc<
        std::collections::HashMap<
            etas_hir::HirExprId,
            std::collections::BTreeSet<crate::EffectUnit>,
        >,
    >,
    pub external_implementations:
        &'a [AnchoredExternalMetadata<crate::ExternalSpecImplementationMetadata>],
    pub method_evidence: std::sync::Arc<
        std::collections::BTreeMap<
            etas_code::CodeFingerprint,
            std::sync::Arc<crate::facts::MetadataSpecMethodDefinition>,
        >,
    >,
    pub frozen_graphs: std::sync::Arc<
        std::collections::BTreeMap<
            etas_code::CodeFingerprint,
            std::sync::Arc<crate::FrozenCallableGraph>,
        >,
    >,
    pub callable_environments: CallableEnvironments,
    pub parameter_projections: std::sync::Arc<
        std::collections::BTreeMap<
            etas_code::CodeFingerprint,
            crate::facts::NativeParameterProjection,
        >,
    >,
    pub(crate) global_values: std::sync::Arc<super::super::semantics::state::LatentEnv>,
    pub(crate) call_results: std::sync::Arc<super::super::semantics::state::LatentEnv>,
    pub(crate) captured_values: std::sync::Arc<
        std::collections::HashMap<crate::EffectUnit, super::super::semantics::state::LatentEnv>,
    >,
    pub frozen_calls: std::sync::Arc<
        std::collections::HashMap<etas_hir::HirItemId, crate::FrozenCallableSummary>,
    >,
    pub parameter_effects:
        std::sync::Arc<std::collections::HashMap<etas_hir::SymbolId, crate::EffectSummary>>,
    pub frozen_parameter_effects:
        std::sync::Arc<std::collections::HashMap<etas_hir::SymbolId, crate::EffectSummary>>,
    pub hir: &'a etas_hir::HirRevision,
    pub residual_identity: Option<&'a dyn crate::ResidualIdentityProvider>,
    pub(crate) source_snapshots: std::sync::Arc<EffectSourceSnapshots<'a>>,
    pub types: &'a etas_types::TypeOutput,
    pub std_registry: &'a etas_std::StdRegistry,
    pub(crate) memory_provenance:
        std::sync::Arc<crate::infer::memory_provenance::MemoryProvenanceQuery<'a>>,
    pub registry: &'a EffectRegistry,
    pub tool_bindings: &'a [ToolProviderBindingMetadata],
    pub external_summaries: &'a [AnchoredExternalMetadata<ExternalEffectSummaryMetadata>],
}
