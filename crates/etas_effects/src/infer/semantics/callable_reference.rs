use etas_hir::{HirExpr, HirExprId, HirItem, ResolveResult, SymbolDef};
use etas_types::Type;

use super::specialize::EffectSpecializationError;
use super::{engine::EffectSemantics, state::LatentSource};
use crate::{CallableReferenceTarget, CallableReturnReference, EffectUnit};

pub(in crate::infer::semantics) mod environment;

fn invalid(reason: &str) -> EffectSpecializationError {
    EffectSpecializationError::InvalidCallableEnvironment {
        reason: reason.into(),
    }
}

impl EffectSemantics<'_> {
    pub(super) fn bound_method_source(
        &self,
        state: &super::state::EffectState,
        value: HirExprId,
    ) -> Option<LatentSource> {
        use crate::facts::{CallableEnvironment, CallableEnvironmentId};
        use etas_types::{
            facts::BoundMethodReceiver,
            method::{MethodReceiver, MethodTarget},
        };
        let fact = self.types.facts.bound_method_values.get(&value)?;
        let MethodTarget::Source { callable, .. } = fact.method.target else {
            return None;
        };
        let (MethodReceiver::Value { slot } | MethodReceiver::Updating { slot }) =
            fact.method.receiver
        else {
            unreachable!()
        };
        let unit = EffectUnit::Item(callable);
        let receiver = *self.unit_params(unit)?.get(slot as usize)?;
        let sources = match &fact.receiver {
            BoundMethodReceiver::Expr(expr) => self.latent_payload_sources(state, *expr),
            BoundMethodReceiver::Path { symbol, .. } => {
                self.latent_sources_for_symbol(state, *symbol)
            }
        }
        .unwrap_or_default();
        let site = self.callable_environment_site(value).ok()?;
        let generics = self.lexical_generic_values(state.owner?).ok()?;
        let environment = CallableEnvironmentId {
            generic_context: CallableEnvironment::generic_identity(&generics),
            instance: None,
            scope: Some(self.callable_environment_scope(state.owner?).ok()?),
            origin: site,
            application: site,
        };
        self.record_callable_environment(
            environment,
            CallableEnvironment {
                invocation_origin: None,
                invocation_inputs: Default::default(),
                owner: state.owner?,
                parameters: [(
                    crate::ParameterCallTarget::Native(receiver),
                    sources.into_iter().collect(),
                )]
                .into(),
                generics,
            },
        )
        .ok()?;
        Some(LatentSource::Reference {
            unit,
            value,
            environment: Some(environment),
        })
    }

    pub(super) fn reference_summary(
        &self,
        source: LatentSource,
        span: etas_core::Span,
    ) -> Result<crate::EffectSummary, EffectSpecializationError> {
        let reference = self
            .callable_reference_for_source(source)
            .ok_or_else(|| invalid("callable reference has no checked signature"))?;
        let mut summary = match source {
            LatentSource::Reference { unit, value, .. } => {
                let summary = self
                    .latent_leaf_summary(LatentSource::Unit(unit), span)
                    .ok_or_else(|| invalid("referenced source callable has no solved summary"))?;
                let rows = reference
                    .effect_row_bindings
                    .iter()
                    .map(|(name, row)| (name.clone(), self.row_from_type_ref(row)))
                    .collect::<Vec<_>>();
                self.require_effect_type_bindings(unit, &summary, &reference.type_bindings)?;
                self.require_effect_row_bindings(unit, &summary, &rows)?;
                let owner_bindings = self
                    .types
                    .facts
                    .bound_method_values
                    .get(&value)
                    .into_iter()
                    .flat_map(|fact| fact.method.owner_bindings.iter().copied())
                    .collect();
                self.specialize_summary_with_residual_bindings(
                    &summary,
                    &[],
                    &reference.type_bindings,
                    &owner_bindings,
                    &rows,
                    None,
                    Some(reference.owner),
                )?
            }
            LatentSource::StdReference { value, .. } => self
                .std_callable_value(&value)
                .ok_or_else(|| invalid("standard reference has no checked intrinsic summary"))?
                .summary
                .clone(),
            LatentSource::ExternalFrozen { reflection } => {
                self.external_frozen_summary(reflection, span)?
            }
            LatentSource::ExternalReference { value, .. } => {
                self.external_reference_summary(value, span)?
            }
            _ => {
                return Err(invalid(
                    "summary target is not a checked callable reference",
                ));
            }
        };
        if let LatentSource::Reference { value, .. } = source
            && let Some(bound) = self.types.facts.bound_method_values.get(&value)
            && bound.method.kind == etas_types::facts::methods::MethodCallKind::AgentRequest
        {
            let context = bound
                .method
                .request_context
                .ok_or_else(|| invalid("bound Agent request has no checked method identity"))?;
            let mut boundary = self
                .managed_agent_boundary("call", context, span)
                .ok_or_else(|| invalid("Agentic.call metadata identity is missing"))?;
            boundary.seq_assign(&summary);
            summary = boundary;
        }
        let (types, rows) = self.reference_environment_bindings(&reference)?;
        let parameters = self.reference_environment_type_parameters(&reference)?;
        self.specialize_summary_with_residual_bindings(
            &summary,
            &[],
            &types,
            &parameters,
            &rows,
            None,
            Some(
                reference
                    .environment
                    .map(|id| self.shared_callable_environment(id).map(|env| env.owner))
                    .transpose()?
                    .unwrap_or(reference.owner),
            ),
        )
    }
}

impl EffectSemantics<'_> {
    pub(super) fn callable_reference_key(
        &self,
        target: CallableReferenceTarget,
        value: HirExprId,
    ) -> Option<CallableReturnReference> {
        let mut signature = *self.types.facts.expr_types.get(&value)?;
        if self.types.facts.reflections.contains_key(&value) {
            signature = self.descriptor_contract_type(signature)?;
        }
        if !matches!(self.types.store.get(signature), Some(Type::Function(_))) {
            return None;
        }
        let fact = self.types.facts.generic_instantiations.get(&value);
        if fact.is_some_and(|fact| !fact.deferred_effect_row_obligations.is_empty()) {
            return None;
        }
        let mut type_bindings = fact
            .map(|fact| fact.type_bindings.clone())
            .unwrap_or_default();
        let mut effect_row_bindings = fact
            .map(|fact| fact.effect_row_bindings.clone())
            .unwrap_or_default();
        type_bindings.sort();
        effect_row_bindings.sort();
        Some(CallableReturnReference {
            value,
            owner: *self.context.view().index().expr_item.get(&value)?,
            environment: None,
            target,
            signature,
            type_bindings,
            effect_row_bindings,
        })
    }

    pub(super) fn collect_callable_references(
        &mut self,
    ) -> std::collections::BTreeMap<CallableReturnReference, LatentSource> {
        let mut references = std::collections::BTreeMap::new();
        for (value, fact) in &self.types.facts.bound_method_values {
            if let etas_types::method::MethodTarget::Source { callable, .. } = fact.method.target
                && let Some(key) =
                    self.callable_reference_key(CallableReferenceTarget::Source(callable), *value)
            {
                self.inputs
                    .native_call_targets
                    .entry(*value)
                    .or_default()
                    .insert(EffectUnit::Item(callable));
                references.insert(
                    key,
                    LatentSource::Reference {
                        unit: EffectUnit::Item(callable),
                        value: *value,
                        environment: None,
                    },
                );
            }
        }
        if !self.external.callables.is_empty() {
            for expr in self.types.facts.expr_types.keys() {
                if !matches!(self.hir.exprs.get(*expr), Some(HirExpr::Path(_))) {
                    continue;
                }
                let Some(callable) = self
                    .external_reference_metadata(*expr)
                    .and_then(|metadata| metadata.callable_contract.as_ref())
                    .map(|contract| contract.header.id.clone())
                else {
                    continue;
                };
                for frozen in [false, true] {
                    if let Some(key) = self.callable_reference_key(
                        CallableReferenceTarget::External {
                            callable: callable.clone(),
                            frozen,
                            reflection: false,
                        },
                        *expr,
                    ) {
                        references.insert(
                            key,
                            LatentSource::ExternalReference {
                                value: *expr,
                                frozen,
                            },
                        );
                    }
                }
            }
        }
        for (expr, fact) in &self.types.facts.reflections {
            if let etas_types::CheckedReflectionTarget::ExternalCallable { callable, .. } =
                &fact.target
                && self.external_reflection_metadata(*expr).is_some()
                && let Some(key) = self.callable_reference_key(
                    CallableReferenceTarget::External {
                        callable: callable.clone(),
                        frozen: true,
                        reflection: true,
                    },
                    *expr,
                )
            {
                references.insert(key, LatentSource::ExternalFrozen { reflection: *expr });
            }
        }
        for (expr, fact) in &self.inputs.std_callable_values {
            if let Some(key) = self.callable_reference_key(
                CallableReferenceTarget::StdIntrinsic(fact.intrinsic),
                *expr,
            ) {
                references.insert(
                    key,
                    LatentSource::StdReference {
                        value: *expr,
                        environment: None,
                    },
                );
            }
        }
        for expr in self.types.facts.generic_instantiations.keys() {
            let symbol = match self.hir.exprs.get(*expr) {
                Some(HirExpr::Path(path)) => match path.resolution {
                    ResolveResult::Resolved(symbol) => symbol,
                    _ => continue,
                },
                Some(HirExpr::Reflect(_)) => match self.types.facts.reflections.get(expr) {
                    Some(etas_types::CheckedReflectionFact {
                        target: etas_types::CheckedReflectionTarget::Callable { declaration },
                        ..
                    }) => *declaration,
                    _ => continue,
                },
                _ => continue,
            };
            let Some(symbol) = self.type_symbols.canonical_symbol(self.hir, symbol) else {
                continue;
            };
            let Some(SymbolDef::Item { item }) =
                self.hir.symbols.get(symbol).map(|symbol| &symbol.def)
            else {
                continue;
            };
            if !matches!(
                self.hir.items.get(*item),
                Some(HirItem::Flow(_) | HirItem::Tool(_))
            ) {
                continue;
            }
            if let Some(key) =
                self.callable_reference_key(CallableReferenceTarget::Source(*item), *expr)
            {
                self.inputs
                    .native_call_targets
                    .entry(*expr)
                    .or_default()
                    .insert(EffectUnit::Item(*item));
                references.insert(
                    key,
                    LatentSource::Reference {
                        unit: EffectUnit::Item(*item),
                        value: *expr,
                        environment: None,
                    },
                );
            }
        }
        references
    }
}
