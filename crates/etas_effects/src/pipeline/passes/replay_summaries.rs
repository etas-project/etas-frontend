use crate::pipeline::EffectAnalysisMode;

use super::*;

pub(super) struct ReplaySummariesPass;
pub(super) struct ReplayPreparedFactsPass;

impl<'a> Pass<EffectPipelineContext<'a>> for ReplayPreparedFactsPass {
    fn descriptor(&self) -> PassDescriptor {
        PassDescriptor::new("effects.replay_prepared_facts", PassKind::Analysis)
            .requires(ArtifactSet::from([
                EFFECT_REGISTRY,
                EFFECT_UNITS,
                FROZEN_CALL_SUMMARIES,
            ]))
            .produces(ArtifactSet::one(EFFECT_FACTS))
    }

    fn run(
        &mut self,
        context: &mut EffectPipelineContext<'a>,
        _: &PassContext<EffectPipelineContext<'a>>,
        manager: &mut PassManager<EffectPipelineContext<'a>>,
    ) -> PassResult {
        let effects = match context.analysis_mode {
            EffectAnalysisMode::ReplayPrepared(saved) => saved.clone(),
            EffectAnalysisMode::ReplayRevision(slot) => {
                // Only the IDE retains another reference. Move the decoded
                // FIR snapshot directly into the pipeline on disk hits.
                let Some(saved) = slot.lock().expect("revision slot").take() else {
                    return context.fail(missing(
                        EffectStage::MaterializeFacts,
                        "revision Effect facts",
                    ));
                };
                let mut output = std::sync::Arc::unwrap_or_clone(saved);
                if let Err(error) = crate::facts::effect_facts::bind_descriptor_graphs(
                    &mut output.facts.external_descriptor_graphs,
                    context.input.external_summaries,
                    manager.execution_control(),
                ) {
                    return context.fail(error);
                }
                output
            }
            _ => {
                return context.fail(missing(
                    EffectStage::MaterializeFacts,
                    "installed Effect facts",
                ));
            }
        };
        context.effects = Some(effects);
        produced(EFFECT_FACTS)
    }
}

impl<'a> Pass<EffectPipelineContext<'a>> for ReplaySummariesPass {
    fn descriptor(&self) -> PassDescriptor {
        PassDescriptor::new("effects.replay_summaries", PassKind::Analysis)
            .requires(ArtifactSet::from([
                EFFECT_REGISTRY,
                EFFECT_UNITS,
                FROZEN_CALL_SUMMARIES,
            ]))
            .produces(ArtifactSet::one(EFFECT_SUMMARIES))
    }

    fn run(
        &mut self,
        context: &mut EffectPipelineContext<'a>,
        _pass_context: &PassContext<EffectPipelineContext<'a>>,
        _manager: &mut PassManager<EffectPipelineContext<'a>>,
    ) -> PassResult {
        let EffectAnalysisMode::Replay(analysis) = context.analysis_mode else {
            return context.fail(missing(
                EffectStage::SolveSummaries,
                "archived effect analysis",
            ));
        };
        context.analysis = Some(analysis.clone());
        produced(EFFECT_SUMMARIES)
    }
}
