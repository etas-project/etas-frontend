use etas_utils::{
    ArtifactSet, Pass, PassContext, PassDescriptor, PassKind, PassManager, PassResult,
    PreservedArtifacts,
};

use crate::passes::artifacts::{HIR_OUTPUT, SIGNATURE_FACTS, TYPE_ENVIRONMENT, TYPE_OUTPUT};
use crate::{CheckScope, ProjectContext, UnitId};

pub struct FinalizeTypeFactsPass;

impl Pass<ProjectContext> for FinalizeTypeFactsPass {
    fn descriptor(&self) -> PassDescriptor {
        PassDescriptor::new("FinalizeTypeFactsPass", PassKind::Transform)
            .requires(ArtifactSet::from([
                HIR_OUTPUT,
                SIGNATURE_FACTS,
                TYPE_ENVIRONMENT,
            ]))
            .produces(ArtifactSet::from([HIR_OUTPUT, TYPE_OUTPUT]))
    }

    fn run(
        &mut self,
        context: &mut ProjectContext,
        _pass_context: &PassContext<ProjectContext>,
        _manager: &mut PassManager<ProjectContext>,
    ) -> PassResult {
        let Some(base) = &context.type_environment else {
            return PassResult::failed("type finalization requires prepared signature environment");
        };
        // A cache can also contain bodies discovered in later rounds. Merge
        // those only when reached, just as in a cold build, for identical IDs.
        let units = if context.check_scope == CheckScope::EntryReachable {
            let Some(reachable) = &context.reachability else {
                return PassResult::failed("type finalization requires entry reachability");
            };
            reachable
                .analysis_bodies
                .iter()
                .copied()
                .collect::<Vec<_>>()
        } else {
            let mut units = context
                .type_body_outputs
                .keys()
                .copied()
                .collect::<Vec<_>>();
            units.sort_unstable();
            units
        };
        let bodies = units
            .iter()
            .filter_map(|unit| context.type_body_outputs.get(unit).map(AsRef::as_ref));
        let bound = context
            .candidate
            .as_ref()
            .and_then(|candidate| candidate.bound_body.as_ref());
        let result = match bound {
            Some(bound) => etas_types::finalize_body_deltas_with_application(base, bodies, bound),
            None if context
                .candidate
                .as_ref()
                .is_some_and(|candidate| candidate.bound_application.is_some()) =>
            {
                return PassResult::failed("bound candidate body was not checked");
            }
            None => etas_types::finalize_body_deltas(base, bodies),
        };
        match result {
            Ok(output) => publish(context, output),
            Err(error) => PassResult::failed(error),
        }
    }
}

impl FinalizeTypeFactsPass {
    pub(crate) fn additional(units: Vec<UnitId>) -> impl Pass<ProjectContext> {
        ExtendTypeFactsPass(units)
    }
}

struct ExtendTypeFactsPass(Vec<UnitId>);

impl Pass<ProjectContext> for ExtendTypeFactsPass {
    fn descriptor(&self) -> PassDescriptor {
        PassDescriptor::new("ExtendTypeFactsPass", PassKind::Transform)
            .requires(ArtifactSet::from([
                HIR_OUTPUT,
                SIGNATURE_FACTS,
                TYPE_ENVIRONMENT,
                TYPE_OUTPUT,
            ]))
            .produces(ArtifactSet::from([HIR_OUTPUT, TYPE_OUTPUT]))
    }

    fn run(
        &mut self,
        context: &mut ProjectContext,
        _: &PassContext<ProjectContext>,
        _: &mut PassManager<ProjectContext>,
    ) -> PassResult {
        let (Some(base), Some(previous), Some(reachable)) = (
            &context.type_environment,
            context.types.take(),
            &context.reachability,
        ) else {
            return PassResult::failed(
                "type extension requires previously finalized reachable types",
            );
        };
        let bound = context
            .candidate
            .as_ref()
            .and_then(|candidate| candidate.bound_body.as_ref());
        let mut bodies = Vec::with_capacity(self.0.len());
        for unit in &self.0 {
            let Some(body) = context.type_body_outputs.get(unit) else {
                return PassResult::failed("newly reachable body has no type delta");
            };
            if bound.is_some_and(|bound| body.owner == bound.owner()) {
                return PassResult::failed(
                    "instantiated body cannot replace a separately checked generic body",
                );
            }
            bodies.push(body.as_ref());
        }
        let old_count = previous.diagnostics.len();
        let mut output = match previous.extend_body_deltas(base, bodies) {
            Ok(output) => output,
            Err(error) => return PassResult::failed(error),
        };
        // Diagnostics use source unit order, independent of discovery order.
        // No clean round needs to revisit earlier units.
        if output.diagnostics.len() != old_count {
            output.diagnostics.truncate(base.diagnostics().len());
            output.diagnostics.extend(
                reachable
                    .analysis_bodies
                    .iter()
                    .filter_map(|unit| context.type_body_outputs.get(unit))
                    .flat_map(|body| &body.diagnostics)
                    .chain(bound.into_iter().flat_map(|body| body.diagnostics()))
                    .cloned(),
            );
        }
        publish(context, output)
    }
}

fn publish(context: &mut ProjectContext, mut output: etas_types::TypeOutput) -> PassResult {
    if let Err(error) = super::collection_literals::reify(
        context.hir.as_mut().expect("type checking has HIR"),
        &mut output,
    ) {
        return PassResult::failed(error);
    }
    context
        .diagnostics
        .extend(super::standard_library::execution_role_diagnostics(
            &context.hir.as_ref().unwrap().hir,
            &context.std_registry,
            &output,
        ));
    let hir = &context.hir.as_ref().unwrap().hir;
    context.diagnostics.extend(super::field_visibility::check(
        hir,
        &output,
        context.input.options.standard_library_mode,
    ));
    let layouts = match hir.runtime_captures() {
        Ok(layouts) => layouts,
        Err(reason) => return PassResult::failed(reason),
    };
    match super::lexical_capture::escape_diagnostics(hir, &output.facts, layouts) {
        Ok(diagnostics) => context.diagnostics.extend(diagnostics),
        Err(reason) => return PassResult::failed(reason),
    }
    match super::session_lease::check(hir, &mut output, layouts) {
        Ok(diagnostics) => context.diagnostics.extend(diagnostics),
        Err(reason) => return PassResult::failed(reason),
    }
    context.types = Some(output);
    PassResult::changed(
        PreservedArtifacts::All,
        ArtifactSet::from([HIR_OUTPUT, TYPE_OUTPUT]),
    )
}
