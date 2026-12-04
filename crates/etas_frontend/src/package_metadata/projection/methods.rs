use super::*;
use etas_types::method::{MethodReceiver, MethodTarget};

impl ProjectMetadataProjection<'_> {
    pub(super) fn methods(
        &self,
        identities: Option<&crate::code::identity::DefinitionIdentityIndex>,
    ) -> Result<Vec<etas_package_metadata::PublishedMethod>, PackageMetadataError> {
        let declarations = self
            .checked
            .types
            .methods
            .entries()
            .filter(|method| {
                (method.public || self.internal_value_operation(method, identities))
                    && matches!(
                        method.target,
                        MethodTarget::Source { .. } | MethodTarget::Agent { .. }
                    )
            })
            .collect::<Vec<_>>();
        if declarations.is_empty() {
            return Ok(Vec::new());
        }
        let mut methods = BTreeMap::new();
        let mut graph_errors = BTreeMap::new();
        let selection = self.exported_definition_items()?;
        for method in declarations {
            let (symbol, callable) = match method.target {
                MethodTarget::Source {
                    symbol, callable, ..
                }
                | MethodTarget::Agent { symbol, callable } => (symbol, callable),
                _ => continue,
            };
            let internal = self.internal_value_operation(method, identities);
            if !internal
                && !crate::code::definition::selected_callable(
                    self.checked,
                    identities,
                    symbol,
                    callable,
                    Some(&selection),
                )
                .map_err(|error| invalid(&error.to_string()))?
            {
                continue;
            }
            let identities = identities
                .ok_or_else(|| invalid("public method requires canonical package origins"))?;
            let identity = identities
                .method(symbol)
                .cloned()
                .ok_or_else(|| invalid("public method requires a canonical method identity"))?;
            let names = method
                .owner_params
                .iter()
                .filter(|param| param.kind == etas_types::CallableGenericParamKind::Type)
                .map(|param| param.name.clone())
                .collect();
            let callable_graph =
                match self.implementation_callable_graph(callable, Some(identities)) {
                    Ok(graph) => graph,
                    Err(error) => {
                        let subject = identity.implementation().subject();
                        let path = subject
                            .module()
                            .iter()
                            .chain(subject.declaration())
                            .cloned()
                            .collect::<Vec<_>>()
                            .join(".");
                        graph_errors.insert(
                            identity.clone(),
                            format!("{path}.{}: {error}", identity.name()),
                        );
                        continue;
                    }
                };
            let published = etas_package_metadata::PublishedMethod {
                identity: identity.clone(),
                internal,
                parameter_defaults: self
                    .with_identities(Some(identities))
                    .parameter_defaults(method.signature.parameter_interface.as_deref())?,
                self_type: self.metadata_type_in_generic_scope(method.receiver_type, &names)?,
                receiver: match method.receiver {
                    MethodReceiver::Value { slot } => {
                        etas_package_metadata::MethodReceiver::Value { slot }
                    }
                    MethodReceiver::Updating { slot } => {
                        etas_package_metadata::MethodReceiver::Updating { slot }
                    }
                    MethodReceiver::Associated => etas_package_metadata::MethodReceiver::Associated,
                    MethodReceiver::Component => etas_package_metadata::MethodReceiver::Component,
                },
                owner_params: self.callable_generic_params_metadata(
                    self.checked
                        .types
                        .type_impl_methods
                        .get(&symbol)
                        .map_or(method.owner_params.as_slice(), |implementation| {
                            implementation.owner_params.as_slice()
                        }),
                )?,
                requirements: self.method_requirements(callable)?,
                callable: callable_graph,
            };
            published.validate()?;
            if let Some(previous) = methods.insert(identity.clone(), published.clone())
                && previous != published
            {
                let subject = identity.implementation().subject();
                let path = subject
                    .module()
                    .iter()
                    .chain(subject.declaration())
                    .cloned()
                    .collect::<Vec<_>>()
                    .join(".");
                return Err(invalid(&format!(
                    "method `{path}.{}` has conflicting checked declarations \
                     (receiver: {}, owner parameters: {}, requirements: {}, callable: {})",
                    identity.name(),
                    previous.self_type != published.self_type
                        || previous.receiver != published.receiver,
                    previous.owner_params != published.owner_params,
                    previous.requirements != published.requirements,
                    previous.callable != published.callable,
                )));
            }
        }
        if !graph_errors.is_empty() {
            return Err(invalid(&format!(
                "public method callable graphs are unavailable:\n{}",
                graph_errors.into_values().collect::<Vec<_>>().join("\n"),
            )));
        }
        Ok(methods.into_values().collect())
    }

    pub(in crate::package_metadata) fn internal_value_operation(
        &self,
        method: &etas_types::method::MethodSignatureFact,
        identities: Option<&crate::code::identity::DefinitionIdentityIndex>,
    ) -> bool {
        if !self.checked.hir.source_standard_types || method.public {
            return false;
        }
        let MethodTarget::Source { symbol, .. } = method.target else {
            return false;
        };
        identities
            .and_then(|identities| identities.method(symbol))
            .is_some_and(|identity| {
                let owner = identity.implementation().subject();
                (method.name == etas_std::SOURCE_VALUE_EQUALITY_METHOD
                    && etas_std::source_value_equality_owner(owner.module(), owner.declaration()))
                    || etas_std::source_storage_method(
                        owner.module(),
                        owner.declaration(),
                        &method.name,
                    )
            })
    }

    fn method_requirements(
        &self,
        item: HirItemId,
    ) -> Result<etas_package_metadata::MethodRequirements, PackageMetadataError> {
        let summary = self
            .checked
            .compiler_unit_summary(&etas_effects::EffectUnit::Item(item))
            .map_err(|e| PackageMetadataError::InvalidMetadataType { reason: e.into() })?
            .ok_or_else(|| invalid("published method has no solved behavior requirements"))?;
        self.summary_requirements(summary)
    }

    pub(super) fn summary_requirements(
        &self,
        summary: &etas_effects::EffectSummary,
    ) -> Result<etas_package_metadata::MethodRequirements, PackageMetadataError> {
        use etas_effects::{LimitKind as K, LimitValue as V, RequirementFact};
        use etas_package_metadata::{MethodLimitKind as M, MethodLimitValue as W};
        let mut requirements = etas_package_metadata::MethodRequirements::default();
        for requirement in summary.requirements.iter() {
            match requirement {
                RequirementFact::HostAuthority(_) => {} // Published in the guarded footprint.
                RequirementFact::Limit(limit) => {
                    requirements
                        .limits
                        .push(etas_package_metadata::MethodLimitRequirement {
                            kind: match limit.kind {
                                K::Iterations => M::Iterations,
                                K::Tokens => M::Tokens,
                                K::ContextTokens => M::ContextTokens,
                                K::Cost => M::Cost,
                                K::WallTime => M::WallTime,
                                K::Attempts => M::Attempts,
                                K::Concurrency => M::Concurrency,
                            },
                            value: limit.value.as_ref().map(|value| match value {
                                V::Count(count) => W::Count(*count),
                                V::DurationMillis(ms) => W::DurationMillis(*ms),
                                V::MoneyMicros { amount, currency } => W::MoneyMicros {
                                    amount: *amount,
                                    currency: currency.clone(),
                                },
                            }),
                        })
                }
                RequirementFact::TraceSpec(clause) => requirements
                    .trace_requirements
                    .push(self.method_trace_requirement(clause)?),
            }
        }
        for requirement in summary.trace_spec_obligations.iter() {
            let RequirementFact::TraceSpec(clause) = requirement else {
                return Err(invalid(
                    "trace obligation unexpectedly contains an execution limit",
                ));
            };
            requirements
                .trace_obligations
                .push(self.method_trace_requirement(clause)?);
        }
        Ok(requirements)
    }

    fn method_trace_requirement(
        &self,
        clause: &TraceSpecClauseFact,
    ) -> Result<etas_package_metadata::MethodTraceRequirement, PackageMetadataError> {
        use etas_package_metadata::MethodTraceRequirement as R;
        match clause {
            TraceSpecClauseFact::PendingTypedTraceSpecModel => {
                Err(invalid("published method still has pending trace facts"))
            }
            TraceSpecClauseFact::TraceSpecReference { name } => Ok(R::Reference(name.clone())),
            TraceSpecClauseFact::Limit { count } => Ok(R::Limit(*count as u64)),
            _ => self
                .trace_spec_clause_metadata(clause)?
                .map(R::Clause)
                .ok_or_else(|| invalid("published method trace requirement is not representable")),
        }
    }
}
