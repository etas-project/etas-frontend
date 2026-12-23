use etas_types::{Type, TypeId, facts::reflection::CheckedReflectionTarget};

use super::{engine::EffectSemantics, shared::*};

#[cfg(test)]
mod tests;

impl EffectSemantics<'_> {
    pub(super) fn symbolic_contract_expr(&self, state: &EffectState, expr: HirExprId) -> bool {
        self.types.facts.expr_types.get(&expr).is_some_and(|ty| {
            self.latent_sources_for_expr(state, expr)
                .is_some_and(|sources| self.symbolic_contract_value(*ty, &sources))
        })
    }

    pub(super) fn symbolic_contract_value(&self, ty: TypeId, sources: &[LatentSource]) -> bool {
        !sources.is_empty()
            && sources.iter().all(|source| match source {
                LatentSource::Projection(id) => {
                    self.parameter_projection(*id).is_some_and(|projection| {
                        projection.ty == ty
                            || self.descriptor_contract_type(projection.ty) == Some(ty)
                            || self.generic_value_parameters(projection.ty).iter().any(
                                |parameter| self.generic_value_parameters(ty).contains(parameter),
                            )
                    })
                }
                LatentSource::Parameter { symbol, .. } => {
                    let payloads = self.generic_parameter_payloads(*symbol);
                    self.symbol_value_type(*symbol).is_some_and(|parameter| {
                        self.descriptor_contract_type(parameter) == Some(ty)
                            || (parameter == ty && self.symbolic_callable_parameter(*symbol))
                            || (!payloads.is_empty()
                                && (parameter == ty
                                    || self
                                        .generic_value_parameters(ty)
                                        .iter()
                                        .any(|payload| payloads.contains(payload))))
                    })
                }
                _ => false,
            })
    }

    // Generic data may later contain a callable. Preserve its origin through
    // containers and patterns without granting the generic value a call contract.
    pub(super) fn generic_parameter_payloads(&self, symbol: etas_hir::SymbolId) -> Vec<TypeId> {
        if !matches!(
            self.hir.symbols.get(symbol).map(|symbol| &symbol.def),
            Some(SymbolDef::Param { .. })
        ) {
            return Vec::new();
        }
        self.symbol_value_type(symbol)
            .map(|ty| self.generic_value_parameters(ty))
            .unwrap_or_default()
    }

    fn generic_value_parameters(&self, ty: TypeId) -> Vec<TypeId> {
        let mut pending = vec![ty];
        let mut seen = std::collections::BTreeSet::new();
        let mut parameters = Vec::new();
        while let Some(ty) = pending.pop() {
            if !seen.insert(ty) {
                continue;
            }
            match self.types.store.get(ty) {
                Some(Type::Named(parameter)) if parameter.source_parameter.is_some() => {
                    parameters.push(ty);
                }
                Some(
                    Type::Array(inner)
                    | Type::List(inner)
                    | Type::Set(inner)
                    | Type::Slice(inner)
                    | Type::Option(inner)
                    | Type::Range { index: inner },
                ) => {
                    pending.push(*inner);
                }
                Some(
                    Type::Map { key, value }
                    | Type::Result {
                        ok: key,
                        err: value,
                    },
                ) => {
                    pending.extend([*key, *value]);
                }
                Some(Type::Tuple(elements)) => pending.extend(elements),
                Some(Type::Nominal(nominal)) => pending.extend(nominal.representation),
                Some(Type::Record(record)) => {
                    pending.extend(record.fields.iter().map(|field| field.ty));
                }
                Some(Type::Applied { args, .. }) => pending.extend(args),
                _ => {}
            }
        }
        parameters
    }

    pub(super) fn symbolic_callable_parameter(&self, symbol: etas_hir::SymbolId) -> bool {
        let Some(SymbolDef::Param { owner, .. }) =
            self.hir.symbols.get(symbol).map(|symbol| &symbol.def)
        else {
            return false;
        };
        let Some(ty) = self.symbol_value_type(symbol) else {
            return false;
        };
        if matches!(self.types.store.get(ty), Some(Type::Existential { .. }))
            || matches!(self.types.store.get(ty), Some(Type::Named(named)) if named.source_parameter.is_some_and(|parameter|
                self.types.facts.type_param_bounds.get(&parameter).is_some_and(|bounds| !bounds.is_empty())))
        {
            return true;
        }
        let signature = match self.types.facts.item_signatures.get(owner) {
            Some(
                etas_types::ItemSignature::Flow(signature)
                | etas_types::ItemSignature::Tool(signature),
            ) => Some(signature),
            Some(etas_types::ItemSignature::Agent(signature)) => signature.callable(),
            _ => None,
        };
        let Some(signature) = signature else {
            return false;
        };
        if !signature.generic_params.iter().any(|parameter| {
            parameter.kind == etas_types::CallableGenericParamKind::Type && parameter.subject == ty
        }) {
            return false;
        }
        // A typed descriptor proves the generic parameter's callable kind, not
        // that another value of F shares that descriptor's behavioral contract.
        self.unit_params(EffectUnit::Item(*owner))
            .is_some_and(|parameters| {
                parameters.into_iter().any(|parameter| {
                    self.symbol_value_type(parameter)
                        .and_then(|ty| self.descriptor_contract_type(ty))
                        == Some(ty)
                })
            })
    }

    pub(super) fn definition_contract_sources(
        &self,
        state: &EffectState,
        expr: HirExprId,
    ) -> Option<Vec<LatentSource>> {
        let input = self
            .types
            .facts
            .definition_operations
            .get(&expr)
            .map(|recipe| recipe.input)
            .or_else(|| self.source_with_body_input(expr))
            .or_else(|| self.source_compile_input(expr));
        if let Some(input) = input {
            // Both operations preserve the frozen contract. The compile request
            // itself contributes only its ordinary service effects elsewhere.
            return self.latent_sources_for_expr(state, input).map(|sources| {
                sources
                    .into_iter()
                    .map(|source| freeze(source, expr))
                    .collect()
            });
        }
        let fact = self.types.facts.reflections.get(&expr)?;
        match fact.target {
            CheckedReflectionTarget::Callable { declaration }
            | CheckedReflectionTarget::Agent { declaration, .. }
            | CheckedReflectionTarget::AgentDefaultEntry { declaration, .. } => {
                let symbol = self.type_symbols.canonical_symbol(self.hir, declaration)?;
                let SymbolDef::Item { item } = self.hir.symbols.get(symbol)?.def else {
                    return None;
                };
                let unit = match self.hir.items.get(item)? {
                    etas_hir::HirItem::Flow(_) | etas_hir::HirItem::Tool(_) => {
                        EffectUnit::Item(item)
                    }
                    etas_hir::HirItem::Agent(_) => match self.agent_default_call_target(item) {
                        CallTarget::Direct(unit) => unit,
                        _ => return None,
                    },
                    _ => return None,
                };
                Some(vec![LatentSource::FrozenContract {
                    unit,
                    reference: self
                        .types
                        .facts
                        .generic_instantiations
                        .contains_key(&expr)
                        .then_some(expr),
                    environment: None,
                }])
            }
            CheckedReflectionTarget::CallableValue { binding, .. }
            | CheckedReflectionTarget::AgentValue { binding, .. } => self
                .latent_sources_for_symbol(state, binding)
                .map(|sources| {
                    sources
                        .into_iter()
                        .map(|source| freeze(source, expr))
                        .collect()
                }),
            CheckedReflectionTarget::ExternalCallable { .. } => self
                .external_reflection_metadata(expr)
                .map(|_| vec![LatentSource::ExternalFrozen { reflection: expr }]),
        }
    }

    fn source_with_body_input(&self, expr: HirExprId) -> Option<HirExprId> {
        // Source SDK methods are resolved by their execution role. An ordinary
        // method with the same spelling or return type may replace its input.
        let facts = &self.types.facts;
        let call = facts.checked_method_calls.get(&expr)?;
        let code = &facts.known_std_types.code;
        let family = match etas_types::method::execution_role(self.hir, facts, &call.target)? {
            etas_std::StdExecutionRole::AgentWithBody => code.agent_definition?,
            etas_std::StdExecutionRole::CallableWithBody => code.callable_definition?,
            _ => return None,
        };
        let receiver = etas_types::method::argument_expression(self.hir, expr, call, 0)?;
        let ty = *facts.expr_types.get(&receiver)?;
        let Type::Applied { constructor, args } = self.types.store.get(ty)? else {
            return None;
        };
        (family == TypeId(constructor.0)
            && args.len() == 1
            && facts.expr_types.get(&expr) == Some(&ty))
        .then_some(receiver)
    }

    fn source_compile_input(&self, expr: HirExprId) -> Option<HirExprId> {
        let (symbol, signature, path) =
            if let Some(call) = self.types.facts.library_flow_calls.get(&expr) {
                let body = self
                    .std_registry
                    .flow_body_binding(call.symbol, call.overload)?;
                if body.callable != call.callable {
                    return None;
                }
                (
                    call.symbol,
                    &call.signature,
                    &["std", "compiler", "compile"][..],
                )
            } else {
                let call = self.types.facts.action_calls.get(&expr)?;
                (
                    call.target,
                    &call.signature,
                    &["std", "effects", "Code", "compile"][..],
                )
            };
        let declaration = self.std_registry.symbol(symbol)?;
        let [parameter] = signature.params.as_slice() else {
            return None;
        };
        if declaration.qualified_path != path
            || self.descriptor_contract_type(*parameter) != Some(signature.output)
        {
            return None;
        }
        let args = match self.hir.exprs.get(expr)? {
            HirExpr::Call { args, .. } | HirExpr::Perform { args, .. } => args,
            _ => return None,
        };
        let [arg] = args.as_slice() else {
            return None;
        };
        Some(*match arg {
            etas_hir::HirArg::Positional(value) | etas_hir::HirArg::Named { value, .. } => value,
        })
    }

    pub(super) fn descriptor_contract_type(&self, ty: TypeId) -> Option<TypeId> {
        let Type::Applied { constructor, args } = self.types.store.get(ty)? else {
            return None;
        };
        let code = &self.types.facts.known_std_types.code;
        if code.callable_definition != Some(TypeId(constructor.0))
            && code.agent_definition != Some(TypeId(constructor.0))
        {
            return None;
        }
        let [contract] = args.as_slice() else {
            return None;
        };
        Some(*contract)
    }
}

fn freeze(source: LatentSource, expr: HirExprId) -> LatentSource {
    match source {
        LatentSource::Unit(unit) => LatentSource::FrozenContract {
            unit,
            reference: None,
            environment: None,
        },
        LatentSource::Captured { unit, environment } => LatentSource::FrozenContract {
            unit,
            reference: None,
            environment: Some(environment),
        },
        LatentSource::Reference {
            unit,
            value,
            environment,
        } => LatentSource::FrozenContract {
            unit,
            reference: Some(value),
            environment,
        },
        LatentSource::Metadata(mut source) => {
            source.analysis = crate::CallableAnalysisKind::FrozenContract;
            LatentSource::Metadata(source)
        }
        LatentSource::ExternalReference { value, .. } => LatentSource::ExternalReference {
            value,
            frozen: true,
        },
        // A generic descriptor retains its symbolic parameter until application.
        source @ (LatentSource::FrozenContract { .. }
        | LatentSource::ExternalFrozen { .. }
        | LatentSource::Parameter { .. }
        | LatentSource::Unavailable { .. }) => source,
        _ => LatentSource::Unavailable { expr },
    }
}
