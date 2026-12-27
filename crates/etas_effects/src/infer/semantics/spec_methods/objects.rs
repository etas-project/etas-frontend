use std::collections::{BTreeSet, HashMap};

use super::super::{
    engine::EffectSemantics,
    specialize::{CheckedGenericBindings, EffectSpecializationError},
    state::LatentSource,
};
use crate::{
    ParameterCallTarget,
    facts::{CallableEnvironment, CallableEnvironmentId},
    infer::unit::EffectUnit,
};
use etas_types::{Type, TypeId, method::MethodTarget};

fn invalid(reason: &str) -> EffectSpecializationError {
    EffectSpecializationError::InvalidCallableEnvironment {
        reason: reason.into(),
    }
}

#[derive(Clone, Copy)]
pub(super) struct ObjectMethodInput<'a> {
    pub call: etas_hir::HirExprId,
    pub invocation: CallableEnvironmentId,
    pub snapshot: &'a CallableEnvironment,
    pub method: &'a etas_types::SpecMethodFact,
    pub declaration: &'a etas_types::CallableSignature,
    pub arguments: &'a CheckedGenericBindings,
    pub spec_args: &'a [TypeId],
}

impl EffectSemantics<'_> {
    pub(super) fn existential_method_sources(
        &self,
        input: ObjectMethodInput<'_>,
    ) -> Result<Option<crate::facts::Origins>, EffectSpecializationError> {
        let ObjectMethodInput {
            call,
            invocation,
            snapshot,
            method,
            declaration,
            arguments,
            spec_args,
        } = input;
        let mut pending = snapshot
            .parameters
            .get(&ParameterCallTarget::Interface(0))
            .ok_or_else(|| invalid("existential method receiver has no checked value origins"))?
            .iter()
            .copied()
            .collect::<Vec<_>>();
        let mut visited = BTreeSet::new();
        let mut result = crate::facts::Origins::default();
        while let Some(origin) = pending.pop() {
            if !visited.insert(origin) {
                continue;
            }
            if let LatentSource::Projection(id) = origin
                && self.shared_projection_position(id).is_some()
            {
                let state =
                    super::super::state::EffectState::for_unit(EffectUnit::Item(snapshot.owner));
                if let Some(sources) = self.shared_projection_sources(id, &state, Some(call)) {
                    if sources.is_empty() || sources.contains(&origin) {
                        return Ok(None);
                    }
                    pending.extend(sources);
                    continue;
                }
            }
            if let LatentSource::MethodResultProjection(id) = origin {
                let (target, path) = self
                    .parameter_projection_target(ParameterCallTarget::ExternalProjection(id))
                    .ok_or_else(|| invalid("method result receiver has no checked projection"))?;
                let [
                    etas_code::descriptor::ValueProjectionStep::CallResult,
                    suffix @ ..,
                ] = path.as_slice()
                else {
                    return Err(invalid("method result receiver has no checked result path"));
                };
                let state =
                    super::super::state::EffectState::for_unit(EffectUnit::Item(snapshot.owner));
                let sources = self
                    .method_result_origins(target, suffix, &state, call)
                    .ok_or_else(|| {
                        invalid("method result receiver has no checked returned origins")
                    })?;
                if sources.contains(&origin) {
                    return Ok(None);
                }
                pending.extend(sources);
                continue;
            }
            if let LatentSource::MetadataObject(source) = origin {
                match self.metadata_object_method(source, input)? {
                    super::object_metadata::ObjectResolution::Implementation(source) => {
                        result.insert(source);
                    }
                    super::object_metadata::ObjectResolution::Repack(sources) => {
                        pending.extend(sources)
                    }
                    super::object_metadata::ObjectResolution::Deferred => return Ok(None),
                }
                continue;
            }
            let LatentSource::Existential { pack, environment } = origin else {
                if matches!(
                    origin,
                    LatentSource::Parameter { .. } | LatentSource::Projection(_)
                ) {
                    return Ok(None);
                }
                return Err(invalid(&format!(
                    "existential method receiver is missing checked packing evidence: {origin:?} at {call:?}",
                )));
            };
            let pack_fact = self
                .types
                .facts
                .existential_packs
                .get(&pack)
                .ok_or_else(|| invalid("existential value references a missing checked pack"))?;
            let packed = self.shared_callable_environment(environment)?;
            let owner = *self
                .context
                .view()
                .index()
                .expr_item
                .get(&pack)
                .ok_or_else(|| invalid("existential pack has no lexical owner"))?;
            let (types, rows) = self.native_environment_generics(owner, &packed.generics)?;
            let type_parameters =
                self.native_environment_type_parameters(owner, &packed.generics)?;
            let names = types.into_iter().collect::<HashMap<_, _>>();
            let rows = self.type_row_arguments(&rows, Some(packed.owner))?;
            let mut substitution = self
                .type_substitution(&names)
                .with_type_parameters(&type_parameters)
                .with_effect_arguments(&rows);
            let source_type = substitution.substitute(pack_fact.source_type)?;
            let mut selected = None;
            for witness in &pack_fact.witnesses {
                if witness.member != method.identity {
                    continue;
                }
                let args = witness
                    .bound
                    .args
                    .iter()
                    .map(|arg| substitution.substitute(*arg))
                    .collect::<Result<Vec<_>, _>>()?;
                if args == spec_args && selected.replace(witness).is_some() {
                    return Err(invalid(
                        "existential value has ambiguous checked member evidence",
                    ));
                }
            }
            let witness = selected.ok_or_else(|| {
                invalid("existential value has no evidence for the selected spec member")
            })?;
            if matches!(witness.target, MethodTarget::BoundSpec { .. }) {
                if matches!(
                    self.types.store.get(source_type),
                    Some(Type::Existential { .. })
                ) {
                    pending.extend(
                        packed
                            .parameters
                            .get(&ParameterCallTarget::Interface(0))
                            .ok_or_else(|| {
                                invalid("repacked existential lost its producer evidence")
                            })?,
                    );
                    continue;
                }
                if matches!(self.types.store.get(source_type), Some(Type::Named(named)) if named.source_parameter.is_some())
                {
                    return Ok(None);
                }
            }
            let resolved = self
                .types
                .facts
                .methods
                .resolve_witness(
                    &self.types.store,
                    &self.spec_facts,
                    source_type,
                    spec_args,
                    &method.identity,
                )
                .map_err(|reason| invalid(&reason))?
                .ok_or_else(|| {
                    invalid("existential generic source has no checked member witness")
                })?;
            if !matches!(witness.target, MethodTarget::BoundSpec { .. })
                && resolved.declaration.target != witness.target
            {
                return Err(invalid(
                    "existential target differs from its checked member witness",
                ));
            }
            let target = &resolved.declaration.target;
            let mut actual = snapshot.clone();
            actual.parameters.insert(
                ParameterCallTarget::Interface(0),
                packed
                    .parameters
                    .get(&ParameterCallTarget::Interface(0))
                    .cloned()
                    .ok_or_else(|| invalid("existential producer capture is missing"))?,
            );
            let arguments = super::MethodInstantiation {
                owner_bindings: resolved.owner_bindings,
                generics: etas_types::GenericInstantiationFact {
                    type_bindings: arguments.types.clone(),
                    effect_row_bindings: arguments.effect_rows.clone(),
                    deferred_effect_row_obligations: Vec::new(),
                },
            };
            let source = match target {
                MethodTarget::Source { callable, .. } => {
                    self.discovered_spec_targets
                        .borrow_mut()
                        .entry((self.dependencies.reader(), call))
                        .or_default()
                        .insert(EffectUnit::Item(*callable));
                    self.capture_spec_implementation(
                        *callable,
                        invocation,
                        &actual,
                        declaration,
                        method,
                        arguments,
                    )?
                }
                MethodTarget::External { .. } => self.capture_external_spec_implementation(
                    resolved.declaration,
                    invocation,
                    &actual,
                    declaration,
                    method,
                    arguments,
                )?,
                _ => {
                    return Err(invalid(
                        "existential method has no executable checked target",
                    ));
                }
            };
            result.insert(source);
        }
        // A checked empty receiver set is bottom (for example, the payload of
        // a variant excluded by this invocation), rather than missing evidence.
        Ok(Some(result))
    }
}
