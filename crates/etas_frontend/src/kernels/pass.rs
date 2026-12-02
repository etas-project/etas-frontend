use super::*;
use crate::passes::artifacts::{HIR_OUTPUT, TYPE_OUTPUT};
use crate::{HirOptimizationGroup, HirOptimizationPassReport, OptimizationLevel, ProjectContext};
use etas_utils::{
    ArtifactSet, Pass, PassContext, PassDescriptor, PassKind, PassManager, PassResult,
    PreservedArtifacts,
};

pub(crate) struct LowerCheckedKernelsPass;

impl Pass<ProjectContext> for LowerCheckedKernelsPass {
    fn descriptor(&self) -> PassDescriptor {
        PassDescriptor::new("LowerCheckedKernelsPass", PassKind::Transform)
            .requires(ArtifactSet::from([HIR_OUTPUT, TYPE_OUTPUT]))
            .produces(ArtifactSet::one(crate::passes::artifacts::CHECKED_KERNELS))
    }
    fn run(
        &mut self,
        context: &mut ProjectContext,
        _: &PassContext<ProjectContext>,
        _: &mut PassManager<ProjectContext>,
    ) -> PassResult {
        if context
            .input
            .options
            .optimization_level
            .enables(OptimizationLevel::O2)
            && let (Some(hir), Some(types)) = (&context.hir, &context.types)
        {
            let project = CheckedHir {
                hir: &hir.hir,
                types: &types.facts,
                type_store: &types.store,
                specs: etas_types::SpecFacts::from(types.facts.as_ref()),
            };
            let literals = numeric_literals(project.hir, project.types, project.type_store);
            let mut kernels = prepare(&project, &literals);
            words::prepare(&project, &literals, &mut kernels);
            control::prepare(&project, &literals, &mut kernels);
            byte_cursor::prepare(&project, &literals, &mut kernels);
            let n = kernels.len();
            context.kernels = std::sync::Arc::new(kernels);
            context
                .optimization_report
                .record(HirOptimizationPassReport::new(
                    "LowerCheckedKernels",
                    HirOptimizationGroup::O2,
                    n,
                    n,
                    n,
                    n != 0,
                ));
        }
        PassResult::changed(
            PreservedArtifacts::All,
            ArtifactSet::one(crate::passes::artifacts::CHECKED_KERNELS),
        )
    }
}

impl CheckedHir<'_> {
    pub(super) fn projection(
        &self,
        id: HirExprId,
        index: usize,
    ) -> Option<etas_types::value_representation::ValueProjection> {
        let fact = self.types.field_projections.get(&id)?.get(index)?;
        let projection = etas_types::value_representation::checked_value_projection(
            self.type_store,
            &self.specs,
            fact.receiver,
            &fact.field,
        )?;
        (projection.output_type(self.type_store, fact.receiver) == Some(fact.output))
            .then_some(projection)
    }

    pub(super) fn primitive_constructor(&self, id: HirExprId) -> Option<etas_types::TypeId> {
        let ty = self.types.expression_producer_type(id)?;
        let input = etas_types::value_representation::checked_primitive_input(
            self.type_store,
            &self.specs,
            ty,
        )?;
        let HirExpr::Record(rec) = &self.hir.exprs[id] else {
            return None;
        };
        if rec.base.is_some() {
            return None;
        }
        rec.path.as_ref()?;
        let [etas_hir::HirFieldInit::Named { name, value, .. }] = rec.fields.as_slice() else {
            return None;
        };
        (name == input.name()
            && input.matches(
                self.type_store,
                self.types.expression_producer_type(*value)?,
            ))
        .then_some(ty)
    }
}
