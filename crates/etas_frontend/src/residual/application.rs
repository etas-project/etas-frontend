use serde::{Deserialize, Serialize};
use std::{collections::BTreeMap, sync::Arc};

use etas_code::{
    CodeFingerprint,
    contract::CanonicalEffect,
    descriptor::GenericParameterKind,
    residual::{
        identity::{GenericArgumentIdentity, GenericParameterId},
        type_binding::TypeArgumentDescriptors,
    },
};
use etas_types::CallableGenericArg;

use super::{CheckedResidualPlans, DefinitionDescriptorProjector, ResidualActionError, item_owner};

/// One application proved by this checked program. Preparation can share it;
/// each invocation still owns its monitor state.
#[derive(Clone, Debug)]
pub struct CheckedResidualApplication {
    operands: Vec<Operand>,
    pub fingerprint: CodeFingerprint,
    pub arguments: Vec<CallableGenericArg>,
    pub type_bindings: Vec<(String, etas_types::TypeId)>,
    pub effect_row_bindings: Vec<(String, etas_types::EffectRowRef)>,
    pub bindings: BTreeMap<GenericParameterId, GenericArgumentIdentity>,
    pub type_descriptors: TypeArgumentDescriptors,
    pub actions: Vec<CanonicalEffect>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
enum Operand {
    Type(
        String,
        etas_types::TypeId,
        etas_code::descriptor::TypeInfoRef,
    ),
    Row(
        String,
        etas_types::EffectRowRef,
        etas_code::descriptor::EffectRowInfoRef,
    ),
}

#[derive(Serialize, Deserialize)]
pub(super) struct ApplicationImage {
    graph: etas_code::descriptor::DescriptorGraphInput,
    operands: Vec<Operand>,
    actions: Vec<CanonicalEffect>,
}

impl ApplicationImage {
    pub(super) fn capture(app: &CheckedResidualApplication) -> Self {
        Self {
            graph: app.type_descriptors.graph().data().clone(),
            operands: app.operands.clone(),
            actions: app.actions.clone(),
        }
    }

    pub(super) fn bind(
        self,
        owner: etas_code::residual::identity::ResidualOwnerId,
        limits: etas_code::descriptor::DescriptorLimits,
    ) -> Result<CheckedResidualApplication, ResidualActionError> {
        let Self {
            graph,
            operands,
            actions,
        } = self;
        let fail = |e: etas_code::descriptor::DescriptorError| {
            ResidualActionError::Projection(e.to_string())
        };
        let graph = etas_code::descriptor::DescriptorGraph::new(graph, limits).map_err(fail)?;
        Self::bind_graph(graph, operands, actions, owner, limits)
    }

    fn bind_graph(
        graph: etas_code::descriptor::DescriptorGraph,
        operands: Vec<Operand>,
        actions: Vec<CanonicalEffect>,
        owner: etas_code::residual::identity::ResidualOwnerId,
        limits: etas_code::descriptor::DescriptorLimits,
    ) -> Result<CheckedResidualApplication, ResidualActionError> {
        let fail = |e: etas_code::descriptor::DescriptorError| {
            ResidualActionError::Projection(e.to_string())
        };
        let mut arguments = Vec::with_capacity(operands.len());
        let mut type_bindings = Vec::new();
        let mut effect_row_bindings = Vec::new();
        let mut bindings = BTreeMap::new();
        let mut type_roots = BTreeMap::new();
        let mut parts = Vec::new();
        for (position, operand) in operands.iter().enumerate() {
            let (id, fingerprint, identity) = match operand {
                Operand::Type(name, ty, root) => {
                    let id = GenericParameterId::from_source_owner(
                        owner,
                        position as u32,
                        GenericParameterKind::Type,
                    );
                    let fp = graph.type_fingerprint(*root).map_err(fail)?;
                    type_roots.insert(id, *root);
                    arguments.push(CallableGenericArg::Type(*ty));
                    type_bindings.push((name.clone(), *ty));
                    (id, fp, GenericArgumentIdentity::Type(fp))
                }
                Operand::Row(name, row, root) => {
                    let id = GenericParameterId::from_source_owner(
                        owner,
                        position as u32,
                        GenericParameterKind::EffectRow,
                    );
                    let fp = graph.row_fingerprint(*root).map_err(fail)?;
                    arguments.push(CallableGenericArg::EffectRow(row.clone()));
                    effect_row_bindings.push((name.clone(), row.clone()));
                    (id, fp, GenericArgumentIdentity::EffectRow(fp))
                }
            };
            parts.push(id.fingerprint().as_bytes().to_vec());
            parts.push(fingerprint.as_bytes().to_vec());
            bindings.insert(id, identity);
        }
        Ok(CheckedResidualApplication {
            fingerprint: CodeFingerprint::of_parts(
                "etas.frontend.residual.application.v1",
                parts.iter().map(Vec::as_slice),
            ),
            arguments,
            operands,
            type_bindings,
            effect_row_bindings,
            bindings,
            type_descriptors: TypeArgumentDescriptors::new(graph, type_roots, limits)
                .map_err(fail)?,
            actions,
        })
    }
}

impl CheckedResidualPlans {
    pub fn applications(
        &self,
        program: &crate::CheckedProgram,
        item: etas_hir::HirItemId,
    ) -> Result<Vec<CheckedResidualApplication>, ResidualActionError> {
        Ok(self
            .executable_applications(program, item)?
            .iter()
            .map(|app| (**app).clone())
            .collect())
    }

    /// Checked monitor operands for this revision. Loaded entries already carry each
    /// reachable generic application and its concrete action labels.
    pub fn executable_applications(
        &self,
        program: &crate::CheckedProgram,
        item: etas_hir::HirItemId,
    ) -> Result<Vec<Arc<CheckedResidualApplication>>, ResidualActionError> {
        if let Some(saved) = &self.applications {
            return saved
                .get(&item)
                .cloned()
                .ok_or(ResidualActionError::UnknownOwner(item));
        }
        let fail = |error: String| ResidualActionError::Projection(error);
        let identities = self
            .identities
            .as_deref()
            .ok_or(ResidualActionError::MissingIdentityIndex)?;
        let owner = item_owner(identities, &program.hir, item)
            .map_err(|_| ResidualActionError::UnknownOwner(item))?;
        let source_owner = self
            .item_plans(item)
            .next()
            .and_then(|plan| plan.plan().obligations().iter().next())
            .ok_or(ResidualActionError::UnknownOwner(item))?
            .identity()
            .owner;
        let applications = match program.hir.items.get(item) {
            Some(etas_hir::HirItem::Flow(flow)) if flow.type_params.is_empty() => vec![None],
            Some(etas_hir::HirItem::Tool(tool)) if tool.type_params.is_empty() => vec![None],
            Some(etas_hir::HirItem::Flow(_) | etas_hir::HirItem::Tool(_)) => program
                .checked_callable_applications(item)
                .map_err(|error| fail(error.to_string()))?
                .into_iter()
                .map(Some)
                .collect(),
            Some(etas_hir::HirItem::Agent(_)) => vec![None],
            _ => return Err(ResidualActionError::UnknownOwner(item)),
        };
        let signature = crate::project::instantiation::signature(&program.types, item);
        let mut result = Vec::with_capacity(applications.len());
        for application in applications {
            let arguments = application
                .as_ref()
                .map_or(&[][..], |value| value.arguments());
            let mut projector = DefinitionDescriptorProjector::from_input(
                self.descriptor_input(program),
                identities,
                self.limits,
            );
            let mut operands = Vec::with_capacity(arguments.len());
            for (position, argument) in arguments.iter().enumerate() {
                let name = signature
                    .and_then(|s| s.generic_params.get(position))
                    .ok_or_else(|| {
                        fail("residual application argument has no declared parameter".into())
                    })?
                    .name
                    .clone();
                operands.push(match argument {
                    CallableGenericArg::Type(ty) => Operand::Type(
                        name,
                        *ty,
                        projector
                            .project_closed_types(owner.clone(), &[*ty])
                            .map_err(|e| fail(e.to_string()))?[0],
                    ),
                    CallableGenericArg::EffectRow(row) => Operand::Row(
                        name,
                        row.clone(),
                        projector
                            .project_closed_rows(owner.clone(), std::slice::from_ref(row))
                            .map_err(|e| fail(e.to_string()))?[0],
                    ),
                });
            }
            let graph = projector.finish().map_err(|e| fail(e.to_string()))?;
            let mut prepared = ApplicationImage::bind_graph(
                graph,
                operands,
                Vec::new(),
                source_owner,
                self.limits,
            )?;
            let behavior = application
                .as_ref()
                .map(|application| {
                    application
                        .applied_behavior_with_residual_bindings(
                            self.limits,
                            None,
                            Some(&prepared.bindings),
                        )
                        .map_err(|error| fail(error.to_string()))
                })
                .transpose()?;
            let summary = match &behavior {
                Some(behavior) => behavior.summary(),
                None => program
                    .compiler_item_summaries()
                    .map_err(|e| fail(e.into()))?
                    .get(&item)
                    .ok_or_else(|| fail("residual owner has no effect summary".into()))?,
            };
            let mut actions = Vec::new();
            for effect in summary
                .requested_actions
                .effects
                .iter()
                .chain(summary.default_actions.effects.iter())
                .filter(|effect| effect.is_action())
            {
                let action = self.canonical_action(program, item, effect)?;
                if !actions.contains(&action) {
                    actions.push(action);
                }
            }
            prepared.actions = actions;
            result.push(Arc::new(prepared));
        }
        Ok(result)
    }
}
