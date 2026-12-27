use super::{EffectSemantics, EffectSpecializationError};
use crate::{
    EffectCoverage, EffectRow, EffectSet, EffectSummary, ParameterCallTarget,
    RequestInstantiationSummary,
};
use etas_core::Span;

impl EffectSemantics<'_> {
    pub(in crate::infer::semantics) fn apply_callback_handlers(
        &self,
        requests: &RequestInstantiationSummary,
        parameter: ParameterCallTarget,
        span: Span,
        callback: &mut EffectSummary,
    ) -> Result<(), EffectSpecializationError> {
        let intercepted = self.intercepted_callback_actions(requests, parameter, span, callback)?;
        if !intercepted.is_empty() {
            let coverage = EffectCoverage {
                registry: self.registry,
                types: self.types.store.as_ref(),
            };
            callback
                .subtract_handled_effects(&coverage, &intercepted)
                .map_err(
                    |reason| EffectSpecializationError::InvalidCallableEnvironment { reason },
                )?;
            callback.default_actions =
                coverage.subtract_handled(&callback.default_actions, &intercepted);
            callback.record_handled_action_row(intercepted);
        }
        Ok(())
    }

    pub(super) fn intercepted_callback_actions(
        &self,
        requests: &RequestInstantiationSummary,
        parameter: ParameterCallTarget,
        span: Span,
        callback: &EffectSummary,
    ) -> Result<EffectRow, EffectSpecializationError> {
        let RequestInstantiationSummary::Available { parameters, .. } = requests
        else {
            return Ok(EffectRow::empty());
        };
        let matching = parameters
            .iter()
            .filter(|request| request.target == parameter && request.span == span)
            .collect::<Vec<_>>();
        if matching.is_empty() {
            return Ok(EffectRow::empty());
        }
        let coverage = EffectCoverage {
            registry: self.registry,
            types: self.types.store.as_ref(),
        };
        let mut handled = EffectSet::new();
        for action in callback
            .requested_actions
            .effects
            .iter()
            .chain(callback.default_actions.effects.iter())
            // A typed raise has an escaping Error even when it needs no host request.
            .chain(
                callback
                    .escaping_effects
                    .effects
                    .iter()
                    .filter(|effect| matches!(effect, crate::Effect::Error(_))),
            )
        {
            let mut every_path = true;
            for request in &matching {
                if let Some(control) = self.query_control {
                    control
                        .checkpoint()
                        .map_err(EffectSpecializationError::Interrupted)?;
                }
                if !request
                    .excluded
                    .iter()
                    .any(|handled| coverage.covers(handled, action))
                {
                    every_path = false;
                    break;
                }
            }
            if every_path {
                handled.insert(action.clone());
            }
        }
        Ok(EffectRow::closed(handled))
    }
}
