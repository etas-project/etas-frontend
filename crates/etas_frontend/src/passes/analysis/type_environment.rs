use etas_utils::{
    ArtifactSet, Pass, PassContext, PassDescriptor, PassKind, PassManager, PassResult,
    PreservedArtifacts,
};

use crate::{
    ProjectContext,
    passes::artifacts::{
        ANALYSIS_REACHABILITY_FACTS, CALLABLE_OUTPUT_FACTS, HIR_OUTPUT, SIGNATURE_FACTS,
        TOP_LEVEL_LET_FACTS, TYPE_ENVIRONMENT, VALIDATED_ITEM_ANNOTATIONS,
    },
};

pub struct PrepareBodyTypeEnvironmentPass;

impl Pass<ProjectContext> for PrepareBodyTypeEnvironmentPass {
    fn descriptor(&self) -> PassDescriptor {
        PassDescriptor::new("PrepareBodyTypeEnvironmentPass", PassKind::Analysis)
            .requires(ArtifactSet::from([
                HIR_OUTPUT,
                SIGNATURE_FACTS,
                TOP_LEVEL_LET_FACTS,
                CALLABLE_OUTPUT_FACTS,
                ANALYSIS_REACHABILITY_FACTS,
                VALIDATED_ITEM_ANNOTATIONS,
            ]))
            .produces(ArtifactSet::one(TYPE_ENVIRONMENT))
    }

    fn run(
        &mut self,
        context: &mut ProjectContext,
        _: &PassContext<ProjectContext>,
        _: &mut PassManager<ProjectContext>,
    ) -> PassResult {
        if context.for_fir
            && !context.collect_body_artifacts
            && let Some(hir) = context.hir.as_mut()
            && let Err(message) = hir.hir.freeze_bound_bodies()
        {
            return PassResult::failed(message);
        }
        let (Some(hir), Some(signatures)) = (&context.hir, &context.signature_types) else {
            return PassResult::failed("body type environment requires HIR and signature facts");
        };
        let mut base = etas_types::SignatureEnvironment::new(&hir.hir, signatures);
        if context.collect_body_artifacts || context.fir_cache.is_some() {
            base.track_method_dependencies();
        }
        context.type_environment = Some(base);
        PassResult::changed(PreservedArtifacts::All, ArtifactSet::one(TYPE_ENVIRONMENT))
    }
}
