use super::*;

pub(crate) struct SolveSummariesPass;

impl<'a> Pass<EffectPipelineContext<'a>> for SolveSummariesPass {
    fn descriptor(&self) -> PassDescriptor {
        PassDescriptor::new("effects.solve_summaries", PassKind::Analysis)
            .requires(ArtifactSet::from([
                EFFECT_REGISTRY,
                EFFECT_UNITS,
                MEMORY_PROVENANCE,
                FROZEN_CALL_SUMMARIES,
            ]))
            .produces(ArtifactSet::one(EFFECT_SUMMARIES))
    }

    fn run(
        &mut self,
        context: &mut EffectPipelineContext<'a>,
        _pass_context: &PassContext<EffectPipelineContext<'a>>,
        manager: &mut PassManager<EffectPipelineContext<'a>>,
    ) -> PassResult {
        let Some(registry) = context.registry.as_ref() else {
            return context.fail(missing(EffectStage::SolveSummaries, "effect registry"));
        };
        let Some(units) = context.units.as_deref() else {
            return context.fail(missing(EffectStage::SolveSummaries, "effect units"));
        };
        let Some(memory_provenance) = context.memory_provenance.as_ref() else {
            return context.fail(missing(EffectStage::SolveSummaries, "memory provenance"));
        };
        let Some(frozen_calls) = context.frozen_calls.as_ref() else {
            return context.fail(missing(
                EffectStage::SolveSummaries,
                "frozen call summaries",
            ));
        };
        let parameter_effects = std::sync::Arc::new(frozen_calls.parameter_effects.clone());
        let source_snapshots = match crate::infer::analysis::EffectSourceSnapshots::new(
            context.input.source_snapshots,
            manager.execution_control(),
        ) {
            Ok(snapshots) => std::sync::Arc::new(snapshots),
            Err(error) => return context.fail(error),
        };
        let analysis = crate::pipeline::revision::solve(
            EffectAnalysisInput {
                type_indexes: context.type_indexes.clone(),
                external_defaults: context.input.external_defaults,
                external_parameter_projections: std::sync::Arc::new(
                    frozen_calls.external_parameter_projections.clone(),
                ),
                parameter_projections: std::sync::Arc::new(
                    frozen_calls.parameter_projections.clone(),
                ),
                spec_unit_targets: Default::default(),
                spec_method_targets: Default::default(),
                external_implementations: context.input.external_implementations,
                method_evidence: std::sync::Arc::new(frozen_calls.method_evidence.clone()),
                frozen_graphs: std::sync::Arc::new(frozen_calls.graphs.clone()),
                callable_environments: std::sync::Arc::new(
                    frozen_calls
                        .callable_environments
                        .iter()
                        .map(|(&id, frame)| (id, std::sync::Arc::new(frame.clone())))
                        .collect(),
                ),
                global_values: Default::default(),
                call_results: Default::default(),
                captured_values: Default::default(),
                frozen_calls: std::sync::Arc::new(frozen_calls.callables.clone()),
                parameter_effects: parameter_effects.clone(),
                frozen_parameter_effects: parameter_effects,
                hir: context.input.hir,
                residual_identity: context.input.residual_identity,
                source_snapshots: source_snapshots.clone(),
                types: context.input.types,
                std_registry: context.input.std_registry,
                memory_provenance: memory_provenance.clone(),
                registry,
                tool_bindings: context.input.tool_bindings,
                external_summaries: context.input.external_summaries,
            },
            units,
            manager.execution_control(),
            context.session.as_deref_mut(),
            matches!(
                context.analysis_mode,
                crate::pipeline::EffectAnalysisMode::Capture
            ),
        );
        if let Some(session) = context.session.as_deref_mut() {
            session.metrics().read_source_identity = source_snapshots.read_source_identity();
        }
        match analysis {
            Ok((mut analysis, graph)) => {
                if matches!(
                    context.trace_spec_demand,
                    crate::trace_spec::TraceSpecDemand::ResidualPlans
                ) && !context.input.types.facts.trace_spec_conformances.is_empty()
                    && analysis.diagnostics.is_empty()
                    && !matches!(
                        context.analysis_mode,
                        crate::pipeline::EffectAnalysisMode::Capture
                    )
                {
                    // Materialization consumes the summaries, not the convergence
                    // report. Move the partition into this round's trace check.
                    let components = std::mem::take(&mut analysis.convergence)
                        .into_iter()
                        .map(|component| component.units)
                        .collect();
                    context.trace_partition = Some((graph, components));
                }
                context.analysis = Some(analysis);
            }
            Err(error) => return context.fail(error),
        }
        produced(EFFECT_SUMMARIES)
    }
}
