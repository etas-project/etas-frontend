use std::collections::BTreeSet;

use etas_code::{CodeFingerprint, descriptor::ValueProjectionStep as Step};
use etas_hir::HirExprId;

use crate::ParameterCallTarget as Target;
use crate::infer::semantics::{
    engine::EffectSemantics,
    specialize::{EffectSpecializationError as Error, TraceArgumentBindings},
    state::{EffectState, LatentSource},
};

fn invalid() -> Error {
    Error::InvalidCallableEnvironment {
        reason: "method result has no checked invocation projection".into(),
    }
}

impl EffectSemantics<'_> {
    pub(crate) fn method_result_environment(
        &self,
        id: CodeFingerprint,
    ) -> Option<crate::facts::CallableEnvironmentId> {
        let (Target::SpecMethod { environment, .. }, _) =
            self.parameter_projection_target(Target::ExternalProjection(id))?
        else {
            return None;
        };
        Some(environment)
    }
    pub(crate) fn symbolic_method_result(
        &self,
        target: Target,
        path: &[Step],
    ) -> Option<LatentSource> {
        let mut selected = vec![Step::CallResult];
        selected.extend_from_slice(path);
        let Target::ExternalProjection(id) =
            self.intern_external_parameter_projection(target, selected)?
        else {
            return None;
        };
        Some(LatentSource::MethodResultProjection(id))
    }

    pub(crate) fn record_deferred_method_returns(
        &self,
        call: HirExprId,
        target: Target,
        output: etas_types::TypeId,
        state: &mut EffectState,
    ) -> Result<(), Error> {
        let paths = self.value_payload_paths(output).ok_or_else(invalid)?;
        for path in paths {
            let source = self
                .symbolic_method_result(target, &path)
                .ok_or_else(invalid)?;
            state
                .local_latent_values
                .value_projections
                .entry((call, path))
                .or_default()
                .insert(source);
        }
        if self.type_contains_flow(output) || self.type_has_parameters(output) {
            let root = self
                .symbolic_method_result(target, &[])
                .ok_or_else(invalid)?;
            self.record_callable_result_sources(call, vec![root], state)?;
        }
        Ok(())
    }

    pub(crate) fn method_result_origins(
        &self,
        target: Target,
        path: &[Step],
        state: &EffectState,
        application: HirExprId,
    ) -> Option<BTreeSet<LatentSource>> {
        let evidence = match target {
            Target::SpecMethod { call, environment } => {
                self.spec_method_evidence(call, environment).ok()?
            }
            Target::MetadataSpecMethod {
                invocation,
                environment: Some(environment),
            } => self
                .metadata_spec_method_evidence(invocation, environment)
                .ok()?,
            _ => return None,
        };
        match evidence {
            super::MethodEvidence::Resolved(source) => {
                self.invoked_value_projection(&[source], path, state, application)
            }
            super::MethodEvidence::Alternatives(sources) => self.invoked_value_projection(
                &sources.into_iter().collect::<Vec<_>>(),
                path,
                state,
                application,
            ),
            super::MethodEvidence::Deferred { .. } | super::MethodEvidence::Contract { .. } => {
                Some([self.symbolic_method_result(target, path)?].into())
            }
        }
    }

    pub(crate) fn bind_method_result_projection(
        &self,
        id: CodeFingerprint,
        bindings: &TraceArgumentBindings,
        state: &EffectState,
        application: HirExprId,
    ) -> Result<BTreeSet<LatentSource>, Error> {
        let (target, path) = self
            .parameter_projection_target(Target::ExternalProjection(id))
            .ok_or_else(invalid)?;
        let Target::SpecMethod { call, environment } = target else {
            return Err(invalid());
        };
        let environment =
            self.instantiate_callable_environment(environment, application, bindings, state)?;
        let [Step::CallResult, suffix @ ..] = path.as_slice() else {
            return Err(invalid());
        };
        self.method_result_origins(
            Target::SpecMethod { call, environment },
            suffix,
            state,
            application,
        )
        .ok_or_else(invalid)
    }

    pub(crate) fn remap_method_result_projection(
        &self,
        id: CodeFingerprint,
        map: impl FnOnce(crate::facts::CallableEnvironmentId) -> crate::facts::CallableEnvironmentId,
    ) -> Option<LatentSource> {
        let (Target::SpecMethod { call, environment }, path) =
            self.parameter_projection_target(Target::ExternalProjection(id))?
        else {
            return None;
        };
        let [Step::CallResult, suffix @ ..] = path.as_slice() else {
            return None;
        };
        self.symbolic_method_result(
            Target::SpecMethod {
                call,
                environment: map(environment),
            },
            suffix,
        )
    }
}
