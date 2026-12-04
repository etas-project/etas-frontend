mod projection;
mod reference_bindings;
mod relocate;
pub(crate) use reference_bindings::{ReferenceBindings, relocate_reference_bindings};

use crate::code::{
    descriptor::{DescriptorInput, ProjectionError},
    identity::DefinitionOrigins,
};
use etas_effects::{
    EffectPipelineError, EffectRegistry, FrozenCallableEnvironment, FrozenCallableSummary,
};
use etas_hir::HirItemId;

#[derive(etas_core::RetainedSize)]
pub(crate) struct FrozenCalls<'a> {
    pub sources: crate::SourceBundle,
    pub overlay: &'a crate::code::draft::DefaultBodyOverlay,
    pub hir: &'a etas_hir::HirRevision,
    pub types: &'a etas_types::TypeOutput,
    pub imports: &'a crate::ResolvedImports,
    pub modules: &'a crate::ModuleIndex,
    pub std_registry: &'a etas_std::StdRegistry,
    pub limits: etas_code::descriptor::DescriptorLimits,
    pub reachable_items: &'a std::collections::BTreeSet<HirItemId>,
    pub foreign_type_bindings: Option<&'a crate::code::definition::ForeignTypeBindings>,
}

impl etas_effects::FrozenCallableSummaryProvider for FrozenCalls<'_> {
    fn project(
        &self,
        registry: &EffectRegistry,
    ) -> Result<FrozenCallableEnvironment, EffectPipelineError> {
        self.project_inner(registry)
            .map_err(|error| match error.resource_limit() {
                Some((resource, limit)) => {
                    EffectPipelineError::AnalysisLimitExceeded { resource, limit }
                }
                None => EffectPipelineError::InvalidFrozenSummary {
                    reason: error.to_string(),
                },
            })
    }
}

impl FrozenCalls<'_> {
    fn references_pinned_callable(&self, target: HirItemId) -> bool {
        let index = self.hir.index();
        self.hir.exprs.iter().any(|(expr, data)| {
            if !index
                .expr_item
                .get(&expr)
                .is_some_and(|owner| self.reachable_items.contains(owner))
            {
                return false;
            }
            if self
                .types
                .facts
                .agent_method_calls
                .get(&expr)
                .and_then(|symbol| self.types.facts.agent_methods.get(symbol))
                .is_some_and(|method| method.body == target)
            {
                return true;
            }
            let etas_hir::HirExpr::Path(path) = data else {
                return false;
            };
            let etas_hir::ResolveResult::Resolved(symbol) = path.resolution else {
                return false;
            };
            let Some(symbol) = self.hir.canonical_source_symbol(symbol) else {
                return false;
            };
            let Some(etas_hir::SymbolDef::Item { item }) =
                self.hir.symbols.get(symbol).map(|symbol| &symbol.def)
            else {
                return false;
            };
            if *item == target {
                return true;
            }
            match self.types.facts.item_signatures.get(item) {
                Some(etas_types::ItemSignature::Agent(signature)) => signature
                    .default_entry
                    .as_ref()
                    .and_then(|entry| entry.method)
                    .and_then(|symbol| self.types.facts.agent_methods.get(&symbol))
                    .is_some_and(|method| method.body == target),
                _ => false,
            }
        })
    }

    fn project_inner(
        &self,
        registry: &EffectRegistry,
    ) -> Result<FrozenCallableEnvironment, ProjectionError> {
        let frozen = self.overlay.frozen();
        let original = frozen.checked();
        let source_origins = frozen.origins_for(original)?;
        let origins: DefinitionOrigins = frozen.origins_for_hir(self.hir)?;
        let input = DescriptorInput {
            hir: self.hir,
            sources: Some(&self.sources),
            types: &self.types.facts,
            type_store: &self.types.store,
            std_registry: self.std_registry,
            standard_library_mode: original.compile_options.standard_library_mode,
            resolved_imports: self.imports,
            module_index: self.modules,
            effect_registry: registry,
            archived_effects: None,
            analysis: None,
            archived_callable_symbols: None,
            archived_items: None,
            foreign_type_bindings: self.foreign_type_bindings,
        };
        let from =
            projection::Projection::build(original.as_ref().into(), &source_origins, self.limits)?;
        let to = projection::Projection::build(input, &origins, self.limits)?;
        let relocation = relocate::Relocation::new(
            original,
            input,
            self.types,
            &from,
            &to,
            self.overlay,
            original
                .compiler_effects()
                .map_err(|e| crate::code::descriptor::ProjectionError::Invalid(e.into()))?
                .parameter_projections
                .values()
                .flat_map(|projection| projection.call_inputs.keys())
                .max()
                .map_or(0, |id| id + 1),
        )?;
        let mut output = FrozenCallableEnvironment::default();
        for (id, source) in &from.callables {
            let target = to.callables.get(id).copied().ok_or_else(|| {
                invalid("frozen callable is absent from the candidate declaration world")
            })?;
            if !self.reachable_items.contains(&target) {
                continue;
            }
            let replaced =
                frozen.default_body() == Some(*source) && !self.overlay.native_revision().unchanged;
            if replaced && !self.references_pinned_callable(target) {
                output
                    .callables
                    .insert(target, FrozenCallableSummary::AnalyzePinnedSource);
                continue;
            }
            let scope = projection::owner(id)?;
            let summary = match original
                .compiler_item_summaries()
                .map_err(invalid)?
                .get(source)
            {
                Some(summary) => {
                    let returned = if summary
                        .exits
                        .as_ref()
                        .and_then(|exits| exits.callable_return_sources())
                        .is_some()
                    {
                        let graph = match frozen.contract().latent_graph(id) {
                            Some(graph) => Some(graph.clone()),
                            None => crate::package_metadata::checked_callable_graph(
                                original,
                                *source,
                                summary,
                                Some(&from.identities),
                            )
                            .map_err(|error| invalid(&error.to_string()))?
                            .map(std::sync::Arc::new),
                        };
                        let Some(proof) = graph else {
                            output
                                .callables
                                .insert(target, FrozenCallableSummary::Unavailable);
                            continue;
                        };
                        let graph = &proof.graph;
                        let graph_fingerprint =
                            etas_package_metadata::callable_value_graph_fingerprint(graph)
                                .map_err(|error| invalid(&error.to_string()))?;
                        let identity = etas_effects::FrozenCallableGraphIdentity {
                            environment: frozen.fingerprint(),
                            callable: id.clone(),
                            graph: graph_fingerprint,
                            owner: target,
                        };
                        let key = identity.key();
                        let source_types = etas_types::TypeOutput {
                            facts: original.types.clone(),
                            store: original.type_store.clone(),
                            diagnostics: vec![],
                        };
                        let signature =
                            super::collect::callable_signature(original.as_ref().into(), *source)
                                .ok_or_else(|| {
                                invalid("frozen callable graph has no checked generic scope")
                            })?;
                        let values = crate::project::lower_callable_graph_in_scope(
                            graph,
                            &source_types,
                            &signature.generic_params,
                        )
                        .map_err(|error| invalid(&error))?;
                        let values = relocation.graph_values(values, &scope)?;
                        let objects = crate::project::lower_callable_objects_in_scope(
                            graph,
                            &source_types,
                            &signature.generic_params,
                        )
                        .map_err(|error| invalid(&error))?;
                        let objects = relocation.graph_objects(objects, &scope)?;
                        let exits = relocation.graph_exits(&proof.origins, &scope)?;
                        let returned = relocation.graph_roots(graph, key, *source)?;
                        let anchor = original
                            .hir
                            .items
                            .get(*source)
                            .ok_or_else(|| {
                                invalid("frozen callable graph has no declaration anchor")
                            })?
                            .span();
                        output.graphs.insert(
                            key,
                            std::sync::Arc::new(etas_effects::FrozenCallableGraph {
                                identity,
                                graph: graph.clone(),
                                values,
                                objects,
                                exits,
                                anchor,
                            }),
                        );
                        Some(returned)
                    } else {
                        None
                    };
                    let environments = if returned.is_none() {
                        relocation.captured_environments(summary)?
                    } else {
                        std::collections::BTreeMap::new()
                    };
                    for (id, snapshot) in environments {
                        if output
                            .callable_environments
                            .insert(id, snapshot.clone())
                            .is_some_and(|previous| previous != snapshot)
                        {
                            return Err(invalid(
                                "frozen captures have conflicting relocated environments",
                            ));
                        }
                    }
                    let pinned = std::sync::Arc::new(relocation.summary(
                        summary,
                        &scope,
                        *source,
                        returned.as_ref(),
                    )?);
                    if replaced {
                        FrozenCallableSummary::Replaced { pinned }
                    } else {
                        FrozenCallableSummary::Solved(pinned)
                    }
                }
                None if !original.reachability.analysis_items.contains(source)
                    && original.definition_sources.body(*source).is_some() =>
                {
                    FrozenCallableSummary::AnalyzePinnedSource
                }
                None => FrozenCallableSummary::Unavailable,
            };
            output.callables.insert(target, summary);
            let source_params = callable_params(&original.hir, *source)?;
            let target_params = callable_params(self.hir, target)?;
            if source_params.len() != target_params.len() {
                return Err(invalid("frozen callable parameter interface changed"));
            }
            for (source_param, target_param) in source_params.iter().zip(target_params) {
                if let Some(summary) = original
                    .compiler_effects()
                    .map_err(|e| crate::code::descriptor::ProjectionError::Invalid(e.into()))?
                    .inferred_parameter_effects
                    .get(source_param)
                {
                    for (id, snapshot) in relocation.captured_environments(summary)? {
                        if output
                            .callable_environments
                            .insert(id, snapshot.clone())
                            .is_some_and(|previous| previous != snapshot)
                        {
                            return Err(invalid(
                                "inferred callback captures have conflicting relocated environments",
                            ));
                        }
                    }
                    output.parameter_effects.insert(
                        *target_param,
                        relocation.summary(summary, &scope, *source, None)?,
                    );
                }
            }
        }
        output.external_parameter_projections =
            relocation.external_parameter_projections.borrow().clone();
        output.parameter_projections = relocation.parameter_projections.borrow().clone();
        output.method_evidence = relocation.into_method_evidence();
        Ok(output)
    }
}

fn callable_params(
    hir: &etas_hir::HirRevision,
    item: HirItemId,
) -> Result<&[etas_hir::SymbolId], ProjectionError> {
    match hir.items.get(item) {
        Some(etas_hir::HirItem::Flow(flow)) => Ok(&flow.params),
        Some(etas_hir::HirItem::Agent(agent)) => Ok(&agent.params),
        Some(etas_hir::HirItem::Tool(tool)) => Ok(&tool.params),
        _ => Err(invalid(
            "frozen callable has no checked parameter declaration",
        )),
    }
}

fn invalid(reason: &str) -> ProjectionError {
    ProjectionError::Invalid(reason.into())
}
