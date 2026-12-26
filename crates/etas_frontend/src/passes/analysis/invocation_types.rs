use std::sync::Arc;

use etas_utils::{
    ArtifactSet, Pass, PassContext, PassDescriptor, PassKind, PassManager, PassResult,
    PreservedArtifacts,
};

use crate::passes::artifacts::{
    CALLABLE_INSTANTIATIONS, DIAGNOSTICS, DIRECT_APPLICATIONS, EFFECT_OUTPUT,
    GENERIC_EFFECT_BINDINGS, HIR_OUTPUT, TYPE_OUTPUT,
};
use crate::{
    ProjectContext,
    project::instantiation::{self, InstantiationError},
};

pub struct PrepareInvocationTypesPass;

/// Materializes types for statically resolved source calls and callable values
/// before effect analysis. Dynamic and deferred calls remain the responsibility of the
/// later, effect-informed invocation pass.
pub struct PrepareDirectInvocationTypesPass;

impl Pass<ProjectContext> for PrepareDirectInvocationTypesPass {
    fn descriptor(&self) -> PassDescriptor {
        PassDescriptor::new("PrepareDirectInvocationTypesPass", PassKind::Transform)
            .requires(ArtifactSet::from([HIR_OUTPUT, TYPE_OUTPUT, DIAGNOSTICS]))
            .produces(ArtifactSet::from([TYPE_OUTPUT, DIAGNOSTICS]))
    }

    fn run(
        &mut self,
        context: &mut ProjectContext,
        _: &PassContext<ProjectContext>,
        manager: &mut PassManager<ProjectContext>,
    ) -> PassResult {
        if context
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.severity == etas_core::Severity::Error)
        {
            return PassResult::unchanged();
        }
        let (Some(hir), Some(types)) = (&context.hir, &mut context.types) else {
            return PassResult::failed(
                "direct invocation preparation requires checked HIR and types",
            );
        };
        let limits = context.candidate.as_ref().map_or_else(
            etas_code::descriptor::DescriptorLimits::default,
            |candidate| candidate.descriptor_limits,
        );
        // Consume the snapshot here so later phases need not retain old
        // stores. A standalone pass, or a revision change, prepares afresh.
        let shared = manager
            .analyses_mut()
            .get_mut::<Option<instantiation::DirectApplications>>(DIRECT_APPLICATIONS)
            .and_then(Option::take)
            .filter(|prepared| prepared.matches(&hir.hir, types, limits));
        let prepared = match shared.map_or_else(
            || {
                instantiation::DirectApplications::prepare(
                    &hir.hir,
                    types,
                    limits,
                    manager.execution_control(),
                    None,
                )
            },
            Ok,
        ) {
            Ok(prepared) => prepared,
            Err(InstantiationError::Invalid(reason)) => return PassResult::failed(reason),
            Err(InstantiationError::Source { span, reason }) => {
                context.diagnostics.push(etas_core::Diagnostic::type_check(
                    etas_core::TypeDiagnosticCode::IncompleteTypeFacts,
                    span,
                    reason,
                ));
                return PassResult::changed(PreservedArtifacts::All, self.descriptor().produces);
            }
            Err(InstantiationError::Interrupted(interruption)) => {
                return PassResult::interrupted(interruption);
            }
            Err(InstantiationError::Resource { owner, reason }) => {
                if context.candidate.is_some() || manager.execution_control().is_some() {
                    return PassResult::interrupted(etas_utils::PipelineInterruption {
                        kind: etas_utils::PipelineInterruptionKind::ResourceLimit,
                        reason,
                    });
                }
                let Some(item) = hir.hir.items.get(owner) else {
                    return PassResult::failed("resource diagnostic has no checked callable owner");
                };
                context.diagnostics.push(etas_core::Diagnostic::type_check(
                    etas_core::TypeDiagnosticCode::CompilerResourceLimit,
                    item.span(),
                    reason,
                ));
                return PassResult::changed(PreservedArtifacts::All, self.descriptor().produces);
            }
        };
        let Some(store) = prepared.store else {
            return PassResult::unchanged();
        };
        types.store = store;
        PassResult::changed(PreservedArtifacts::All, self.descriptor().produces)
    }
}

impl Pass<ProjectContext> for PrepareInvocationTypesPass {
    fn descriptor(&self) -> PassDescriptor {
        PassDescriptor::new("PrepareInvocationTypesPass", PassKind::Transform)
            .requires(ArtifactSet::from([
                HIR_OUTPUT,
                TYPE_OUTPUT,
                EFFECT_OUTPUT,
                GENERIC_EFFECT_BINDINGS,
                DIAGNOSTICS,
            ]))
            .produces(ArtifactSet::from([
                CALLABLE_INSTANTIATIONS,
                TYPE_OUTPUT,
                DIAGNOSTICS,
            ]))
    }

    fn run(
        &mut self,
        context: &mut ProjectContext,
        _: &PassContext<ProjectContext>,
        manager: &mut PassManager<ProjectContext>,
    ) -> PassResult {
        if context
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.severity == etas_core::Severity::Error)
        {
            context.native_instantiations = Some(Arc::default());
            return PassResult::changed(PreservedArtifacts::All, self.descriptor().produces);
        }
        let (Some(hir), Some(types), Some(effects)) =
            (&context.hir, &mut context.types, &context.effects)
        else {
            return PassResult::failed(
                "invocation preparation requires checked HIR, type and effect artifacts",
            );
        };
        let prepared = match instantiation::prepare(
            instantiation::PreparationInput {
                hir: &hir.hir,
                types,
                effects: &effects.facts,
                limits: context.candidate.as_ref().map_or_else(
                    etas_code::descriptor::DescriptorLimits::default,
                    |candidate| candidate.descriptor_limits,
                ),
                control: manager.execution_control(),
            },
            &[],
            None,
        ) {
            Ok(prepared) => prepared,
            Err(InstantiationError::Invalid(reason)) => return PassResult::failed(reason),
            Err(InstantiationError::Source { span, reason }) => {
                context.diagnostics.push(etas_core::Diagnostic::type_check(
                    etas_core::TypeDiagnosticCode::IncompleteTypeFacts,
                    span,
                    reason,
                ));
                context.native_instantiations = Some(Arc::default());
                return PassResult::changed(PreservedArtifacts::All, self.descriptor().produces);
            }
            Err(InstantiationError::Interrupted(interruption)) => {
                return PassResult::interrupted(interruption);
            }
            Err(InstantiationError::Resource { owner, reason }) => {
                if context.candidate.is_some() || manager.execution_control().is_some() {
                    return PassResult::interrupted(etas_utils::PipelineInterruption {
                        kind: etas_utils::PipelineInterruptionKind::ResourceLimit,
                        reason,
                    });
                }
                let Some(item) = hir.hir.items.get(owner) else {
                    return PassResult::failed("resource diagnostic has no checked callable owner");
                };
                context.diagnostics.push(etas_core::Diagnostic::type_check(
                    etas_core::TypeDiagnosticCode::CompilerResourceLimit,
                    item.span(),
                    reason,
                ));
                context.native_instantiations = Some(Arc::default());
                return PassResult::changed(PreservedArtifacts::All, self.descriptor().produces);
            }
        };
        types.store = prepared.store;
        context.native_instantiations = Some(prepared.plan);
        PassResult::changed(PreservedArtifacts::All, self.descriptor().produces)
    }
}
