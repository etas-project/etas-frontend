use super::callable_summary::CacheClear;
use std::{collections::BTreeMap, sync::Arc};

use etas_code::CodeFingerprint;
use etas_hir::HirExprId;

use super::{
    engine::EffectSemantics,
    specialize::{EffectSpecializationError, TraceArgumentBindings},
    state::{EffectState, LatentSource},
};
use crate::{
    ParameterCallTarget,
    facts::{CallableEnvironment, CallableEnvironmentId},
};

fn invalid(reason: &str) -> EffectSpecializationError {
    EffectSpecializationError::InvalidCallableEnvironment {
        reason: reason.into(),
    }
}

fn node_count(snapshot: &CallableEnvironment) -> usize {
    1 + snapshot.generics.len()
        + snapshot
            .invocation_inputs
            .values()
            .map(|parameters| {
                1 + parameters
                    .values()
                    .map(|sources| 1 + sources.len())
                    .sum::<usize>()
            })
            .sum::<usize>()
        + snapshot
            .parameters
            .values()
            .map(|sources| 1 + sources.len())
            .sum::<usize>()
}

/// A capture belongs to a lexical definition and an occurrence within it.
/// Source positions belong to diagnostics and move independently of the site.
#[derive(Default)]
pub(super) struct CaptureSites {
    // Arena iteration is ordered by original ID, including linked subsets.
    // Most requests only need forward lookup. The reverse index stores
    // offsets, never a second copy of every fingerprint.
    keys: Vec<(HirExprId, CodeFingerprint)>,
    reverse: std::sync::OnceLock<Vec<u32>>,
}

impl EffectSemantics<'_> {
    pub(super) fn callable_invocation_context(id: CallableEnvironmentId) -> CodeFingerprint {
        CodeFingerprint::of_parts(
            "etas.effects.invocation-context.v1",
            [
                id.scope
                    .as_ref()
                    .map_or(&[][..], |scope| scope.as_bytes().as_slice()),
                id.origin.as_bytes().as_slice(),
                id.application.as_bytes().as_slice(),
            ],
        )
    }

    pub(super) fn callable_environment_scope(
        &self,
        owner: etas_hir::HirItemId,
    ) -> Result<CodeFingerprint, EffectSpecializationError> {
        if let Some(fingerprint) = self.type_queries.capture_scopes.borrow().get(&owner) {
            return Ok(*fingerprint);
        }
        let declaration = self
            .hir
            .items
            .get(owner)
            .ok_or_else(|| invalid("capture owner is missing"))?;
        let path = declaration
            .symbol()
            .and_then(|symbol| self.hir.declaration_path(symbol));
        let scope = serde_json::to_vec(&(path, declaration.span().source, owner))
            .map_err(|_| invalid("capture scope has no checked identity"))?;
        let fingerprint = CodeFingerprint::of_bytes("etas.effects.capture-owner-scope.v2", &scope);
        self.type_queries
            .capture_scopes
            .borrow_mut()
            .insert(owner, fingerprint);
        Ok(fingerprint)
    }

    pub(crate) fn callable_environment_site(
        &self,
        expr: HirExprId,
    ) -> Result<CodeFingerprint, EffectSpecializationError> {
        let keys = &self.capture_site_index().keys;
        if let Some(&(id, key)) = keys.get(expr.index())
            && id == expr
        {
            return Ok(key);
        }
        keys.binary_search_by_key(&expr, |(id, _)| *id)
            .map(|idx| keys[idx].1)
            .map_err(|_| invalid("capture site expression is missing"))
    }

    pub(super) fn capture_site_expression(&self, site: CodeFingerprint) -> Option<HirExprId> {
        let sites = self.capture_site_index();
        let reverse = sites.reverse.get_or_init(|| {
            let mut rows = (0..sites.keys.len() as u32).collect::<Vec<_>>();
            rows.sort_unstable_by_key(|&row| sites.keys[row as usize].1);
            rows
        });
        let idx = reverse
            .binary_search_by_key(&site, |&row| sites.keys[row as usize].1)
            .ok()?;
        Some(sites.keys[reverse[idx] as usize].0)
    }

    fn capture_site_index(&self) -> &CaptureSites {
        self.callables.capture_sites.get_or_init(|| {
            let mut sites = CaptureSites::default();
            sites.keys.reserve_exact(self.hir.index().expr_item.len());
            let mut ordinals = std::collections::HashMap::<_, u32>::new();
            let owners = &self.hir.index().expr_item;
            for (expr, node) in self.hir.exprs.iter() {
                // A closed scalar subtree can grow new operands without
                // introducing, removing or renumbering a call site. Give
                // these nodes a separate ordinal space and retain a total
                // bijection, including compiler-generated expressions.
                let scalar = matches!(
                    node,
                    etas_hir::HirExpr::Literal(_)
                        | etas_hir::HirExpr::Binary { .. }
                        | etas_hir::HirExpr::Perform { .. }
                );
                let source = node.span(&self.hir.blocks).source.0;
                let owner = owners.get(&expr).map_or(u32::MAX, |id| id.0);
                let ordinal = ordinals.entry((source, owner, scalar)).or_default();
                let mut bytes = [0u8; 13];
                bytes[..4].copy_from_slice(&source.to_le_bytes());
                bytes[4..8].copy_from_slice(&owner.to_le_bytes());
                bytes[8..12].copy_from_slice(&ordinal.to_le_bytes());
                bytes[12] = u8::from(scalar);
                let key =
                    CodeFingerprint::of_bytes("etas.effects.callable-capture-site.v3", &bytes);
                sites.keys.push((expr, key));
                *ordinal += 1;
            }
            sites
        })
    }

    pub(crate) fn callable_environment(
        &self,
        id: CallableEnvironmentId,
    ) -> Result<CallableEnvironment, EffectSpecializationError> {
        self.shared_callable_environment(id)
            .map(Arc::unwrap_or_clone)
    }

    /// Resolving pending origins may refine the parameters for this query.
    /// Readers of already resolved frames only need a snapshot handle.
    pub(super) fn shared_callable_environment(
        &self,
        id: CallableEnvironmentId,
    ) -> Result<Arc<CallableEnvironment>, EffectSpecializationError> {
        self.dependencies.read_frame(id);
        if self.callable_environment_nodes.get() > etas_package_metadata::MAX_METADATA_GRAPH_NODES {
            return Err(invalid(
                "callable environment graph exceeds the analysis node budget",
            ));
        }
        let snapshot = self
            .callable_environments
            .borrow()
            .get(&id)
            .cloned()
            .ok_or_else(|| invalid("checked callable environment is missing"))?;
        let mut refined = None;
        let mut nodes = 1 + snapshot.generics.len();
        for (parameter, sources) in snapshot.parameters.iter() {
            if !sources
                .iter()
                .any(|source| matches!(source, LatentSource::Unavailable { .. }))
            {
                nodes += 1 + sources.len();
                if nodes > etas_package_metadata::MAX_METADATA_GRAPH_NODES {
                    return Err(invalid(
                        "resolved callable environment exceeds the analysis node budget",
                    ));
                }
                continue;
            }
            let mut resolved = crate::facts::Origins::default();
            for source in sources.iter().copied() {
                if let LatentSource::Unavailable { expr } = source
                    && self.context.view().index().expr_item.get(&expr) == Some(&snapshot.owner)
                    && let Some(known) = self.checked_value_sources(expr)
                {
                    if nodes + resolved.len() + known.len()
                        > etas_package_metadata::MAX_METADATA_GRAPH_NODES
                    {
                        return Err(invalid(
                            "resolved callable environment exceeds the analysis node budget",
                        ));
                    }
                    resolved.extend(known);
                } else {
                    resolved.insert(source);
                }
            }
            nodes += 1 + resolved.len();
            if nodes > etas_package_metadata::MAX_METADATA_GRAPH_NODES {
                return Err(invalid(
                    "resolved callable environment exceeds the analysis node budget",
                ));
            }
            if &resolved != sources {
                let frame = refined.get_or_insert_with(|| snapshot.as_ref().clone());
                frame.parameters.insert(*parameter, resolved);
            }
        }
        Ok(refined.map_or(snapshot, Arc::new))
    }

    /// One frame joins the contributions of its input equations. Re-evaluating
    /// the same equation refines that contribution, preserving other callers.
    pub(super) fn record_invocation_environment(
        &self,
        id: CallableEnvironmentId,
        inputs: CodeFingerprint,
        mut snapshot: CallableEnvironment,
    ) -> Result<(), EffectSpecializationError> {
        let previous = self.callable_environments.borrow().get(&id).cloned();
        let previous = previous.as_deref();
        let prior = previous.and_then(|frame| frame.invocation_inputs.get(&inputs));
        if let Some(prior) = prior {
            for (target, sources) in snapshot.parameters.iter_mut() {
                if let Some(previous) = prior.get(target) {
                    self.close_origin_set(previous, sources);
                }
            }
        }
        // The incoming equation replaces its own contribution. Recompute the
        // aggregate from the other equations without copying the entire table.
        let changed = prior != Some(&snapshot.parameters);
        let contribution = changed.then(|| snapshot.parameters.clone());
        if let Some(previous) = previous {
            if previous.invocation_inputs.is_empty() {
                // Restored frames may have only a checked aggregate.
                snapshot.join_assign(previous).map_err(invalid)?;
            } else {
                snapshot.join_context(previous).map_err(invalid)?;
                for (key, other) in &previous.invocation_inputs {
                    if *key != inputs {
                        for (target, sources) in other.iter() {
                            snapshot.parameters.get_or_insert(*target).extend(sources);
                        }
                    }
                }
                if !changed
                    && snapshot.parameters == previous.parameters
                    && snapshot.generics == previous.generics
                {
                    self.dependencies.produces_input();
                    return Ok(());
                }
            }
        }
        snapshot.invocation_inputs = previous
            .map(|frame| frame.invocation_inputs.clone())
            .unwrap_or_default();
        if let Some(contribution) = contribution {
            snapshot.invocation_inputs.insert(inputs, contribution);
        }
        let nodes = self
            .callable_environment_nodes
            .get()
            .saturating_sub(previous.map_or(0, node_count))
            .saturating_add(node_count(&snapshot));
        if nodes > etas_package_metadata::MAX_METADATA_GRAPH_NODES {
            return Err(invalid(
                "callable environment graph exceeds the analysis node budget",
            ));
        }
        // Keep the per-equation contributions even when they produce
        // the same joined arguments. Only a change to the observable
        // environment can invalidate a summary or a prior frame read.
        let unchanged = previous.is_some_and(|frame| {
            frame.owner == snapshot.owner
                && frame.invocation_origin == snapshot.invocation_origin
                && frame.parameters == snapshot.parameters
                && frame.generics == snapshot.generics
        });
        self.loop_traces.input_changed();
        if unchanged {
            self.dependencies.produces_input();
        } else {
            self.dependencies.wrote_frame(id);
            self.callable_summaries
                .borrow_mut()
                .invalidate(CacheClear::Environment);
        }
        Arc::make_mut(&mut self.callable_environments.borrow_mut()).insert(id, Arc::new(snapshot));
        self.callable_environment_nodes.set(nodes);
        Ok(())
    }

    pub(crate) fn record_callable_environment(
        &self,
        id: CallableEnvironmentId,
        snapshot: impl std::borrow::Borrow<CallableEnvironment> + Into<Arc<CallableEnvironment>>,
    ) -> Result<(), EffectSpecializationError> {
        let mut environments = self.callable_environments.borrow_mut();
        let existing = environments.get(&id).map(Arc::as_ref);
        // Refinement can only remove prior origins absent from the incoming
        // set, and loop closure only looks at new origins. Equal frames need
        // neither operation, including captures with non-empty parameters.
        if existing.is_some_and(|frame| {
            std::ptr::eq(frame, snapshot.borrow()) || frame == snapshot.borrow()
        }) && self.callable_environment_nodes.get()
            <= etas_package_metadata::MAX_METADATA_GRAPH_NODES
        {
            self.dependencies.produces_input();
            return Ok(());
        }
        let old_nodes = existing.map_or(0, node_count);
        let mut incoming = snapshot.into();
        if let Some(existing) = existing {
            let joined = Arc::make_mut(&mut incoming);
            let mut previous = existing.clone();
            // Refine only the same checked call's pending origin after a later
            // transfer has supplied its complete, scoped return-source evidence.
            for (parameter, sources) in previous.parameters.iter_mut() {
                if let Some(current) = joined.parameters.get(parameter) {
                    let refined_application = !current.is_empty()
                        && current.iter().all(|source| {
                            !matches!(
                                source,
                                LatentSource::Unavailable { .. }
                                    | LatentSource::Parameter { .. }
                                    | LatentSource::Projection(_)
                            )
                        })
                        && self.concrete_application_base(
                            *parameter,
                            joined
                                .parameters
                                .iter()
                                .map(|(target, sources)| (*target, sources)),
                        );
                    if refined_application {
                        sources.retain(|source| {
                            !matches!(
                                source,
                                LatentSource::Unavailable { .. }
                                    | LatentSource::Parameter { .. }
                                    | LatentSource::Projection(_)
                            )
                        });
                    }
                    sources.retain(|source| match source {
                        LatentSource::Unavailable { expr } => self.checked_value_sources(*expr).is_none()
                            || current.is_empty()
                            || current.iter().any(|source| matches!(source, LatentSource::Unavailable { expr: missing } if missing == expr)),
                        _ => true,
                    });
                }
            }
            joined.join_assign(&previous).map_err(|reason| {
                invalid(&format!(
                    "{reason}: environment {id:?}, existing owner {:?}, incoming owner {:?}",
                    previous.owner, joined.owner
                ))
            })?;
            for (parameter, sources) in joined.parameters.iter_mut() {
                if let Some(previous) = previous.parameters.get(parameter) {
                    self.close_origin_set(previous, sources);
                }
            }
        }
        let nodes = self
            .callable_environment_nodes
            .get()
            .saturating_sub(old_nodes)
            .saturating_add(node_count(&incoming));
        if nodes > etas_package_metadata::MAX_METADATA_GRAPH_NODES {
            return Err(invalid(
                "callable environment graph exceeds the analysis node budget",
            ));
        }
        if existing != Some(incoming.as_ref()) {
            self.loop_traces.input_changed();
            self.dependencies.wrote_frame(id);
            Arc::make_mut(&mut environments).insert(id, incoming);
            self.callable_environment_nodes.set(nodes);
            self.callable_summaries
                .borrow_mut()
                .invalidate(CacheClear::Environment);
        } else {
            self.dependencies.produces_input();
        }
        Ok(())
    }

    pub(crate) fn instantiate_callable_environment(
        &self,
        root: CallableEnvironmentId,
        application: HirExprId,
        bindings: &TraceArgumentBindings,
        state: &EffectState,
    ) -> Result<CallableEnvironmentId, EffectSpecializationError> {
        let (types, rows) = self.checked_call_generic_values(application, state)?;
        let parameters = self
            .types
            .facts
            .checked_method_calls
            .get(&application)
            .into_iter()
            .flat_map(|fact| fact.owner_bindings.iter().copied())
            .collect();
        self.instantiate_callable_environment_with_values(
            root,
            self.callable_environment_site(application)?,
            bindings,
            state,
            super::callable_generics::ScopedGenericArguments {
                types: &types,
                parameters: Some(&parameters),
                rows: &rows,
            },
        )
    }

    pub(super) fn instantiate_callable_environment_with_values(
        &self,
        root: CallableEnvironmentId,
        application: CodeFingerprint,
        bindings: &TraceArgumentBindings,
        state: &EffectState,
        arguments: super::callable_generics::ScopedGenericArguments<'_>,
    ) -> Result<CallableEnvironmentId, EffectSpecializationError> {
        self.instantiate_callable_environment_mapped(root, bindings, state, arguments, |id| {
            CallableEnvironmentId {
                generic_context: None,
                instance: id.instance,
                scope: None,
                origin: id.origin,
                application,
            }
        })
    }

    pub(super) fn instantiate_returned_callable_environment(
        &self,
        root: CallableEnvironmentId,
        application: CodeFingerprint,
        bindings: &TraceArgumentBindings,
        state: &EffectState,
        arguments: super::callable_generics::ScopedGenericArguments<'_>,
    ) -> Result<CallableEnvironmentId, EffectSpecializationError> {
        self.instantiate_callable_environment_mapped(root, bindings, state, arguments, |id| {
            CallableEnvironmentId {
                generic_context: None,
                instance: Some(id.lexical_instance()),
                scope: None,
                // Retain the first lexical creation/application coordinate.
                // Repeated returns rebind the frame instead of hashing a chain.
                origin: id.origin,
                application,
            }
        })
    }

    /// Select checked zero-argument return positions without turning the
    /// captured callable into a symbolic parameter or executing its effects.
    pub(super) fn descriptor_projected_origins(
        &self,
        sources: &crate::facts::Origins,
        path: &[etas_code::descriptor::ValueProjectionStep],
        state: &EffectState,
    ) -> Option<crate::facts::Origins> {
        if let Some(inputs) = etas_code::descriptor::ValueProjectionStep::call_inputs(path).first()
        {
            let application = self.native_call_inputs(*inputs)?.call;
            return self.project_value_origins(sources, path, state, application);
        }
        if let Some(origins) = self.project_parameter_origins(sources.iter().copied(), path) {
            return Some(origins);
        }
        let [
            etas_code::descriptor::ValueProjectionStep::CallResult,
            rest @ ..,
        ] = path
        else {
            return None;
        };
        let mut result = crate::facts::Origins::default();
        for source in sources {
            let (unit, environment) = match source {
                LatentSource::Captured { unit, environment } => (*unit, Some(*environment)),
                LatentSource::Unit(unit) => (*unit, None),
                _ => return None,
            };
            if !self.invocation_params(unit, environment).ok()??.is_empty() {
                return None;
            }
            let crate::EffectUnit::AnonymousFlow { value, .. } = unit else {
                return None;
            };
            let span = self.hir.exprs.get(value)?.span(&self.hir.blocks);
            let summary = self
                .solve_callable_summary_in_mode(
                    *source,
                    span,
                    super::callable_summary::CallableSummaryMode::Descriptor,
                )
                .ok()?;
            let exits = summary.exits.as_ref()?;
            let selected = super::return_projection::returned_positions(
                exits
                    .value_projections
                    .iter()
                    .map(|(path, sources)| (path.as_slice(), sources)),
                rest,
            );
            let selected = if selected.is_empty() {
                vec![(exits.callable_return_sources()?, rest.to_vec())]
            } else {
                let mut positions = Vec::new();
                for (sources, suffix) in selected {
                    let crate::ProjectedReturnSources::Known(sources) = sources else {
                        return None;
                    };
                    positions.push((sources.clone(), suffix));
                }
                positions
            };
            let snapshot = environment
                .map(|id| self.shared_callable_environment(id))
                .transpose()
                .ok()?;
            for (returned, suffix) in selected {
                let mut origins = crate::facts::Origins::default();
                for returned in returned {
                    use crate::CallableReturnSource as R;
                    match returned {
                        R::Captured { unit, environment } => {
                            origins.insert(LatentSource::Captured { unit, environment });
                        }
                        R::AnonymousFlow(unit) => {
                            origins.insert(match environment {
                                Some(environment) => LatentSource::Captured { unit, environment },
                                None => LatentSource::Unit(unit),
                            });
                        }
                        R::SourceItem(item) => {
                            origins.insert(LatentSource::Unit(crate::EffectUnit::Item(item)));
                        }
                        R::FrozenContract {
                            unit,
                            reference,
                            environment,
                        } => {
                            origins.insert(LatentSource::FrozenContract {
                                unit,
                                reference,
                                environment,
                            });
                        }
                        R::Metadata(source) => {
                            origins.insert(LatentSource::Metadata(source));
                        }
                        R::MetadataObject(source) => {
                            origins.insert(LatentSource::MetadataObject(source));
                        }
                        R::Existential { pack, environment } => {
                            origins.insert(LatentSource::Existential { pack, environment });
                        }
                        R::ExternalFrozen { reflection } => {
                            origins.insert(LatentSource::ExternalFrozen { reflection });
                        }
                        R::ExternalReference { value, frozen } => {
                            origins.insert(LatentSource::ExternalReference { value, frozen });
                        }
                        R::Parameter(symbol) => {
                            origins.extend(
                                snapshot
                                    .as_ref()?
                                    .parameters
                                    .get(&ParameterCallTarget::Native(symbol))?
                                    .iter()
                                    .copied(),
                            );
                        }
                        R::MethodResultProjection(id) => {
                            origins.insert(LatentSource::MethodResultProjection(id));
                        }
                        R::Projection(id) => {
                            if let Some(bound) = snapshot.as_ref().and_then(|snapshot| {
                                snapshot
                                    .parameters
                                    .get(&ParameterCallTarget::Projection(id))
                            }) {
                                origins.extend(bound.iter().copied());
                            } else {
                                let projection = self.parameter_projection(id)?;
                                let roots = snapshot
                                    .as_ref()?
                                    .parameters
                                    .get(&ParameterCallTarget::Native(projection.parameter))?;
                                origins.extend(self.descriptor_projected_origins(
                                    roots,
                                    &projection.path,
                                    state,
                                )?);
                            }
                        }
                        R::Reference(_) => return None,
                    }
                }
                result.extend(self.descriptor_projected_origins(&origins, &suffix, state)?);
            }
        }
        Some(result)
    }

    fn instantiate_callable_environment_mapped(
        &self,
        root: CallableEnvironmentId,
        bindings: &TraceArgumentBindings,
        state: &EffectState,
        arguments: super::callable_generics::ScopedGenericArguments<'_>,
        mapped: impl Fn(CallableEnvironmentId) -> CallableEnvironmentId + Copy,
    ) -> Result<CallableEnvironmentId, EffectSpecializationError> {
        let owner = state
            .owner
            .ok_or_else(|| invalid("capture instantiation has no checked owner"))?;
        // Scope is a separate coordinate: restoring a frame repeatedly does
        // not manufacture a history of hashed application sites.
        let scope = self.callable_environment_scope(owner)?;
        // Resolve each checked frame's complete generic context before naming
        // its edges. Different instantiations never occupy one identity slot.
        let mut pending = vec![root];
        let mut originals = BTreeMap::new();
        let mut identities = BTreeMap::new();
        let mut generic_contexts = BTreeMap::new();
        while let Some(source) = pending.pop() {
            if originals.contains_key(&source) {
                continue;
            }
            let original = self.callable_environment(source)?;
            for origin in original.parameters.values().flatten() {
                let child = match origin {
                    LatentSource::Metadata(source) => source.environment,
                    LatentSource::MethodResultProjection(id) => self.method_result_environment(*id),
                    LatentSource::MetadataObject(source) => source.environment,
                    LatentSource::Existential { environment, .. }
                    | LatentSource::Captured { environment, .. }
                    | LatentSource::SpecMethod { environment, .. }
                    | LatentSource::MetadataSpecMethod { environment, .. } => Some(*environment),
                    LatentSource::FrozenContract { environment, .. }
                    | LatentSource::Reference { environment, .. }
                    | LatentSource::StdReference { environment, .. } => *environment,
                    _ => None,
                };
                pending.extend(child);
            }
            let generics =
                self.substitute_generic_values(original.generics.clone(), arguments, state.owner)?;
            let mut id = mapped(source);
            if id.instance.is_none() && source.scope != Some(scope) {
                id.instance = Some(source.lexical_instance());
            }
            id.scope = Some(scope);
            id.generic_context = CallableEnvironment::generic_identity(&generics);
            identities.insert(source, id);
            generic_contexts.insert(source, generics);
            originals.insert(source, original);
        }
        let mapped = |id| identities[&id];
        for (id, original) in originals {
            let mut parameters = crate::facts::OriginBindings::default();
            for (parameter, sources) in original.parameters {
                // Preserve the actual argument's payload positions before its
                // root origins are joined, including fields hidden by a generic.
                for source in &sources {
                    let source_target = match source {
                        LatentSource::Parameter { symbol, .. } => {
                            ParameterCallTarget::Native(*symbol)
                        }
                        LatentSource::Projection(id) => ParameterCallTarget::Projection(*id),
                        _ => continue,
                    };
                    for path in self.bound_input_paths(&[*source].into(), bindings)? {
                        let selected = self
                            .intern_external_parameter_projection(source_target, path.clone())
                            .ok_or_else(|| {
                                invalid("captured input projection has no checked identity")
                            })?;
                        if let Some(binding) = self.trace_argument(
                            selected,
                            "captured input payload",
                            bindings,
                            state,
                        )? {
                            let origins = self.trace_argument_origins(&binding, state)?;
                            let selected = self
                                .intern_external_parameter_projection(parameter, path)
                                .ok_or_else(|| {
                                    invalid("captured payload projection has no checked identity")
                                })?;
                            parameters.get_or_insert(selected).extend(origins);
                        }
                    }
                }
                let mut resolved = crate::facts::Origins::default();
                for source in sources {
                    match source {
                        LatentSource::MethodResultProjection(id) => {
                            resolved.insert(
                                self.remap_method_result_projection(id, mapped).ok_or_else(
                                    || invalid("method result capture has no checked environment"),
                                )?,
                            );
                        }
                        LatentSource::Projection(id) => {
                            let target = ParameterCallTarget::Projection(id);
                            let root = self
                                .parameter_projection_target(target)
                                .map(|(root, _)| root);
                            if bindings.contains_key(&target)
                                || root.is_some_and(|root| bindings.contains_key(&root))
                            {
                                if let Some(binding) = self.trace_argument(
                                    target,
                                    "captured value projection",
                                    bindings,
                                    state,
                                )? {
                                    let origins = match &binding {
                                        super::specialize::TraceArgumentBinding::ProjectedOrigins { sources, path } =>
                                            self.descriptor_projected_origins(sources, path, state).ok_or_else(|| {
                                                self.callable_summaries.borrow().interruption.clone()
                                                    .map(EffectSpecializationError::Interrupted)
                                                    .unwrap_or_else(|| {
                                                        let projections = sources.iter().filter_map(|source| match source {
                                                            LatentSource::Projection(id) => self.parameter_projection(*id).map(|projection| projection.path),
                                                            _ => None,
                                                        }).collect::<Vec<_>>();
                                                        invalid(&format!("captured return projection {path:?} of {sources:?} (paths {projections:?}) has no checked callable origins"))
                                                    })
                                            })?,
                                        _ => self.trace_argument_origins(&binding, state)?,
                                    };
                                    resolved.extend(origins);
                                } else {
                                    resolved.insert(source);
                                }
                            } else {
                                resolved.insert(source);
                            }
                        }

                        LatentSource::MetadataObject(mut object) => {
                            object.environment = object.environment.map(mapped);
                            resolved.insert(LatentSource::MetadataObject(object));
                        }
                        LatentSource::Existential { pack, environment } => {
                            resolved.insert(LatentSource::Existential {
                                pack,
                                environment: mapped(environment),
                            });
                        }
                        LatentSource::FrozenContract {
                            unit,
                            reference,
                            environment,
                        } => {
                            resolved.insert(LatentSource::FrozenContract {
                                unit,
                                reference,
                                environment: environment.map(mapped),
                            });
                        }
                        LatentSource::Parameter { symbol, .. }
                            if bindings.contains_key(&ParameterCallTarget::Native(symbol)) =>
                        {
                            resolved.extend(self.trace_argument_origins(
                                &bindings[&ParameterCallTarget::Native(symbol)],
                                state,
                            )?);
                        }
                        LatentSource::Metadata(mut source) => {
                            if let Some(parent) = source.environment {
                                source.environment = Some(mapped(parent));
                            }
                            resolved.insert(LatentSource::Metadata(source));
                        }
                        LatentSource::Captured { unit, environment } => {
                            resolved.insert(LatentSource::Captured {
                                unit,
                                environment: mapped(environment),
                            });
                        }
                        LatentSource::SpecMethod { call, environment } => {
                            resolved.insert(LatentSource::SpecMethod {
                                call,
                                environment: mapped(environment),
                            });
                        }
                        LatentSource::MetadataSpecMethod {
                            invocation,
                            environment,
                        } => {
                            resolved.insert(LatentSource::MetadataSpecMethod {
                                invocation,
                                environment: mapped(environment),
                            });
                        }
                        LatentSource::Reference {
                            unit,
                            value,
                            environment,
                        } => {
                            resolved.insert(LatentSource::Reference {
                                unit,
                                value,
                                environment: environment.map(mapped),
                            });
                        }
                        LatentSource::StdReference { value, environment } => {
                            resolved.insert(LatentSource::StdReference {
                                value,
                                environment: environment.map(mapped),
                            });
                        }
                        other => {
                            resolved.insert(other);
                        }
                    }
                }
                parameters.insert(parameter, resolved);
            }
            self.record_callable_environment(
                mapped(id),
                CallableEnvironment {
                    invocation_origin: original.invocation_origin,
                    invocation_inputs: Default::default(),
                    owner,
                    parameters,
                    generics: generic_contexts
                        .remove(&id)
                        .expect("prepared capture generics"),
                },
            )?;
        }
        Ok(mapped(root))
    }
}

#[cfg(test)]
mod tests;
