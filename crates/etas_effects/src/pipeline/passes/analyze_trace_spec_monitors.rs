use super::*;

pub(crate) struct AnalyzeTraceSpecMonitorsPass;

impl<'a> Pass<EffectPipelineContext<'a>> for AnalyzeTraceSpecMonitorsPass {
    fn descriptor(&self) -> PassDescriptor {
        PassDescriptor::new("effects.trace_spec.analyze_monitors", PassKind::Analysis)
            .requires(ArtifactSet::from([
                EFFECT_REGISTRY,
                EFFECT_UNITS,
                VALIDATED_EFFECT_FACTS,
                TRACE_SPEC_MODELS,
            ]))
            .produces(ArtifactSet::one(TRACE_SPEC_ANALYSIS))
    }

    fn run(
        &mut self,
        context: &mut EffectPipelineContext<'a>,
        _pass_context: &PassContext<EffectPipelineContext<'a>>,
        manager: &mut PassManager<EffectPipelineContext<'a>>,
    ) -> PassResult {
        let Some(registry) = context.registry.as_ref() else {
            return context.fail(missing(EffectStage::AnalyzeTraceSpecs, "effect registry"));
        };
        let Some(models) = context.trace_spec_models.as_ref() else {
            return context.fail(missing(EffectStage::AnalyzeTraceSpecs, "trace spec models"));
        };
        let Some(units) = context.units.as_deref() else {
            return context.fail(missing(EffectStage::AnalyzeTraceSpecs, "effect units"));
        };
        let Some(mut effects) = context.effects.take() else {
            return context.fail(missing(EffectStage::AnalyzeTraceSpecs, "effect facts"));
        };
        let input = crate::trace_spec::TraceSpecAnalysisInput {
            source_snapshots: context.input.source_snapshots,
            external_trace_specs: context.input.external_trace_specs,
            hir: context.input.hir,
            types: context.input.types,
            registry,
            models,
            units,
            external_summaries: context.input.external_summaries,
        };
        let previous = context.trace_partition.take();
        let analysis = crate::trace_spec::analyze_with_control(
            input,
            &mut effects,
            manager.execution_control(),
            context.trace_spec_demand,
            previous.as_ref(),
        );
        match analysis {
            Ok(analysis) => {
                if let Some(session) = context.session.as_deref_mut() {
                    session.current.trace_spec_units += analysis.summaries.iter().count();
                    session.current.trace_spec_total_units += units.len();
                }
                context.trace_spec_analysis = Some(analysis);
            }
            Err(error) => return context.fail(error),
        }
        context.effects = Some(effects);
        produced(TRACE_SPEC_ANALYSIS)
    }
}
