use std::borrow::Cow;

use etas_utils::{ConvergenceStatus, FixpointEngine, GraphView, IterationLimit};

use super::*;
use crate::infer::semantics::{
    engine::EffectSemantics,
    specialize::{ParameterCallSubstitution, substitute_parameter_calls},
};

impl EffectSemantics<'_> {
    pub(crate) fn solve_callable_summary(
        &self,
        source: LatentSource,
        span: Span,
    ) -> Result<EffectSummary, EffectSpecializationError> {
        self.solve_callable_summary_in_mode(source, span, CallableSummaryMode::Invocation)
    }

    pub(in crate::infer::semantics) fn solve_callable_summary_in_mode(
        &self,
        source: LatentSource,
        span: Span,
        mode: CallableSummaryMode,
    ) -> Result<EffectSummary, EffectSpecializationError> {
        self.callable_summary_checkpoint()?;
        let root = CallableSummaryKey::in_mode(source, span, mode);
        {
            let mut cache = self.callable_summaries.borrow_mut();
            cache.metrics.query(source, mode);
            if let Some(summary) = cache.summaries.get(&root).cloned() {
                cache.metrics.hits += 1;
                return Ok(summary);
            }
        }
        let mut plans = BTreeMap::new();
        let mut dependencies = BTreeMap::new();
        let mut pending = vec![root];
        let mut edges = 0usize;
        while let Some(key) = pending.pop() {
            self.callable_summary_checkpoint()?;
            if plans.contains_key(&key) {
                continue;
            }
            if plans.len() + self.callable_summaries.borrow().summaries.len()
                >= etas_package_metadata::MAX_METADATA_GRAPH_NODES
            {
                return Err(invalid(
                    "callable summary graph exceeds the analysis node budget",
                ));
            }
            let plan = if let Some(summary) = self.callable_summaries.borrow().summaries.get(&key) {
                CallableSummaryPlan::Leaf(summary.clone())
            } else {
                self.prepare_callable_summary(key)
                    .map_err(|error| context(error, "preparing checked callable summary"))?
            };
            let outgoing = plan
                .dependencies(mode)
                .map_err(|error| context(error, "resolving checked callable dependencies"))?;
            // A dependency-free root is already a singleton acyclic SCC.
            // Apply all normal checks and publication rules without allocating
            // three graph maps and running Tarjan for an isolated callable.
            if key == root && outgoing.is_empty() {
                self.callable_summary_checkpoint()?;
                let summary = self.apply_acyclic_callable_summary(plan, &BTreeMap::new(), mode)?;
                self.callable_summaries
                    .borrow_mut()
                    .summaries
                    .insert(root, summary.clone());
                return Ok(summary);
            }
            edges = edges.saturating_add(outgoing.len());
            if edges > etas_package_metadata::MAX_METADATA_GRAPH_NODES {
                return Err(invalid(
                    "callable summary graph exceeds the analysis edge budget",
                ));
            }
            pending.extend(outgoing.iter().copied());
            dependencies.insert(key, outgoing);
            plans.insert(key, plan);
        }
        let graph = CallableSummaryGraph {
            plans: &plans,
            dependencies: &dependencies,
        };
        let mut summaries = BTreeMap::new();
        // Shared Tarjan emits outgoing dependency components before their users.
        // Acyclic calls therefore never observe a provisional epsilon trace.
        for mut component in etas_utils::strongly_connected_components(&graph) {
            self.callable_summary_checkpoint()?;
            component.nodes.sort();
            let cyclic = component.nodes.len() > 1
                || component.nodes.iter().any(|key| {
                    dependencies
                        .get(key)
                        .is_some_and(|dependencies| dependencies.contains(key))
                });
            if !cyclic {
                for key in component.nodes {
                    let plan = plans
                        .remove(&key)
                        .ok_or_else(|| invalid("callable component has no checked plan"))?;
                    let summary = self.apply_acyclic_callable_summary(plan, &summaries, mode)?;
                    summaries.insert(key, summary);
                }
                continue;
            }
            // Recursive callable keys contain the caller span.
            self.source_snapshots.mark_opaque_equation();
            let members = component.nodes.iter().copied().collect::<BTreeSet<_>>();
            // Only back edges inside this SCC can put a caller back on the
            // worklist. Avoid a second copy of the entire dependency graph.
            let mut dependents = BTreeMap::<CallableSummaryKey, Vec<CallableSummaryKey>>::new();
            let mut trace_equations = crate::infer::recursive_trace::TraceEquations::default();
            for &key in &members {
                summaries.insert(key, EffectSummary::local());
                for dependency in &dependencies[&key] {
                    if members.contains(dependency) {
                        dependents.entry(*dependency).or_default().push(key);
                    }
                }
            }
            let limit = IterationLimit::new(
                IterationLimit::DEFAULT
                    .max_iterations()
                    .saturating_mul(members.len()),
            );
            let solved = FixpointEngine::new(limit).try_solve_worklist(
                summaries,
                component.nodes,
                |key, summaries| {
                    self.callable_summary_checkpoint()?;
                    let plan = plans.get(key).ok_or_else(|| {
                        invalid("callable summary worklist lost its checked plan")
                    })?;
                    let previous = summaries.get(key).ok_or_else(|| {
                        invalid("callable summary worklist lost its solution slot")
                    })?;
                    let mut candidate = self.apply_callable_summary(plan, summaries, mode)?;
                    trace_equations.summarize_with_id(
                        crate::infer::recursive_trace::identity(key),
                        &mut candidate,
                    );
                    let mut joined = previous.clone();
                    joined.join_summary(&candidate);
                    joined.stabilize_for_fixpoint(Some(previous));
                    let changed = &joined != previous;
                    if changed {
                        summaries.insert(*key, joined);
                    }
                    Ok::<_, EffectSpecializationError>(changed)
                },
                |key, _| dependents.get(key).cloned().unwrap_or_default(),
            )?;
            if solved.status != ConvergenceStatus::Converged {
                return Err(invalid(
                    "captured callable summaries did not converge within the analysis iteration budget",
                ));
            }
            summaries = solved.value;
            for key in &members {
                if let Some(summary) = summaries.get_mut(key) {
                    trace_equations.close_summary(summary);
                }
            }
        }
        let summary = summaries
            .get(&root)
            .cloned()
            .ok_or_else(|| invalid("solved callable summary graph has no root"))?;
        self.callable_summaries
            .borrow_mut()
            .summaries
            .extend(summaries);
        Ok(summary)
    }

    fn apply_acyclic_callable_summary(
        &self,
        plan: CallableSummaryPlan,
        summaries: &BTreeMap<CallableSummaryKey, EffectSummary>,
        mode: CallableSummaryMode,
    ) -> Result<EffectSummary, EffectSpecializationError> {
        // Acyclic components are applied exactly once. Move their checked
        // summaries (including exits and projections) into the result.
        let summary = match plan {
            CallableSummaryPlan::Leaf(summary) => Ok(summary),
            CallableSummaryPlan::Captured(mut plan) => {
                let template = std::mem::take(&mut plan.template);
                self.instantiate_captured(&plan, template, summaries, mode)
            }
            dispatch => self.apply_callable_summary(&dispatch, summaries, mode),
        }
        .map_err(|error| context(error, "solving checked callable summary"))?;
        Ok(Self::finish_acyclic(summary))
    }

    fn finish_acyclic(mut summary: EffectSummary) -> EffectSummary {
        summary.stabilize_for_fixpoint(None);
        summary.action_trace = summary.action_trace.shared();
        if let Some(exits) = &mut summary.exits {
            for exit in &mut exits.exits {
                exit.trace = std::mem::take(&mut exit.trace).shared();
            }
            for exit in &mut exits.parameter_exits {
                exit.prefix = std::mem::take(&mut exit.prefix).shared();
            }
        }
        summary
    }

    fn callable_summary_checkpoint(&self) -> Result<(), EffectSpecializationError> {
        if let Some(control) = self.query_control
            && let Err(error) = control.checkpoint()
        {
            self.callable_summaries.borrow_mut().interruption = Some(error.clone());
            return Err(EffectSpecializationError::Interrupted(error));
        }
        Ok(())
    }

    fn apply_callable_summary(
        &self,
        plan: &CallableSummaryPlan,
        summaries: &BTreeMap<CallableSummaryKey, EffectSummary>,
        mode: CallableSummaryMode,
    ) -> Result<EffectSummary, EffectSpecializationError> {
        let plan = match plan {
            CallableSummaryPlan::Dispatch {
                implementations,
                managed,
            } => {
                let mut alternatives = implementations.iter().map(|key| {
                    let body = summaries
                        .get(key)
                        .cloned()
                        .ok_or_else(|| invalid("method implementation summary is missing"))?;
                    if *managed {
                        self.agent_request_summary(key.source, key.span(), body)
                    } else {
                        Ok(body)
                    }
                });
                let mut result = match alternatives.next() {
                    Some(summary) => summary?,
                    None => return Ok(EffectSummary::local()),
                };
                for alternative in alternatives {
                    result.join_branch(&alternative?);
                }
                return Ok(result);
            }
            CallableSummaryPlan::Captured(plan) => plan,
            CallableSummaryPlan::Leaf(summary) => return Ok(summary.clone()),
        };
        self.instantiate_captured(plan, plan.template.clone(), summaries, mode)
    }

    fn instantiate_captured(
        &self,
        plan: &CallableSummaryInstantiation,
        mut summary: EffectSummary,
        summaries: &BTreeMap<CallableSummaryKey, EffectSummary>,
        mode: CallableSummaryMode,
    ) -> Result<EffectSummary, EffectSpecializationError> {
        let instantiate_requests = |requests: &crate::RequestInstantiationSummary| -> Result<
            crate::RequestInstantiationSummary,
            EffectSpecializationError,
        > {
            Ok(match requests {
                crate::RequestInstantiationSummary::Unavailable => {
                    crate::RequestInstantiationSummary::Unavailable
                }
                crate::RequestInstantiationSummary::Available {
                    actions,
                    parameters,
                } => {
                    let mut requests = crate::RequestInstantiationSummary::Available {
                        actions: actions.clone(),
                        parameters: Default::default(),
                    };
                    for parameter in parameters {
                        if let Some(origins) = plan.bindings.get(&parameter.target) {
                            let mut captured =
                                joined_origins(origins, parameter.span, summaries, mode)?
                                    .handler_requests
                                    .clone();
                            captured.subtract_handled(
                                &crate::EffectCoverage {
                                    registry: self.registry,
                                    types: &self.types.store,
                                },
                                &crate::EffectRow::closed(parameter.excluded.clone()),
                            );
                            requests.union_assign(&captured);
                        } else if let crate::RequestInstantiationSummary::Available {
                            parameters,
                            ..
                        } = &mut requests
                        {
                            parameters.insert(parameter.clone());
                        }
                    }
                    requests
                }
            })
        };
        // A callback can introduce default behavior while its footprint is
        // merged below. That behavior must capture the instantiated requests,
        // rather than the template's implementation-local parameters.
        let template_requests = std::mem::take(&mut summary.handler_requests);
        summary.handler_requests = instantiate_requests(&template_requests)?;
        if let Some(behavior) = &mut summary.default_behavior
            && behavior.has_parameter_requests()
        {
            let behavior = std::sync::Arc::make_mut(behavior);
            behavior.direct.handler_requests =
                instantiate_requests(&behavior.direct.handler_requests)?;
            for footprint in behavior.guarded.values_mut() {
                footprint.handler_requests = instantiate_requests(&footprint.handler_requests)?;
            }
        }
        // The closure merges only footprints. The substituted trace below
        // supplies all ordering, including each captured callback's events.
        let trace = std::mem::take(&mut summary.action_trace);
        summary.action_trace =
            substitute_parameter_calls(&trace, |target, _, span| {
                let Some(origins) = plan.bindings.get(&target) else {
                    return Ok(ParameterCallSubstitution::Symbolic);
                };
                let captured = joined_origins(origins, span, summaries, mode)?;
                if self.spec_method_infers_effects(target) {
                    let mut captured = captured.into_owned();
                    self.apply_callback_handlers(&template_requests, target, span, &mut captured)?;
                    let trace = std::mem::take(&mut captured.action_trace);
                    summary.seq_assign(&captured);
                    Ok(ParameterCallSubstitution::Trace(trace))
                } else {
                    summary.merge_request_footprint_without_escaping_or_trace(&captured);
                    Ok(ParameterCallSubstitution::Trace(
                        captured.action_trace.clone(),
                    ))
                }
            })?;
        if let Some(exits) = &mut summary.exits {
            for exit in &mut exits.exits {
                exit.trace = substitute_parameter_calls(&exit.trace, |target, _, span| {
                    let Some(origins) = plan.bindings.get(&target) else {
                        return Ok(ParameterCallSubstitution::Symbolic);
                    };
                    let captured = joined_origins(origins, span, summaries, mode)?;
                    Ok(ParameterCallSubstitution::Trace(
                        captured.action_trace.clone(),
                    ))
                })?;
            }
            for exit in &mut exits.parameter_exits {
                exit.prefix = substitute_parameter_calls(&exit.prefix, |target, _, span| {
                    let Some(origins) = plan.bindings.get(&target) else {
                        return Ok(ParameterCallSubstitution::Symbolic);
                    };
                    let captured = joined_origins(origins, span, summaries, mode)?;
                    Ok(ParameterCallSubstitution::Trace(
                        captured.action_trace.clone(),
                    ))
                })?;
            }
        }
        self.solve_callback_completion_with(&mut summary, &plan.type_bindings, |target, span| {
            plan.bindings
                .get(&target)
                .map(|origins| joined_origins(origins, span, summaries, mode).map(Cow::into_owned))
                .transpose()
        })?;
        Ok(summary)
    }
}

fn context(error: EffectSpecializationError, operation: &str) -> EffectSpecializationError {
    match error {
        EffectSpecializationError::InvalidCallableReturnSources => {
            EffectSpecializationError::InvalidCallableEnvironment {
                reason: format!("{operation} requires complete callable return-source facts"),
            }
        }
        other => other,
    }
}

struct CallableSummaryGraph<'a> {
    plans: &'a BTreeMap<CallableSummaryKey, CallableSummaryPlan>,
    dependencies: &'a BTreeMap<CallableSummaryKey, BTreeSet<CallableSummaryKey>>,
}

impl GraphView for CallableSummaryGraph<'_> {
    type Node = CallableSummaryKey;
    fn nodes(&self) -> Vec<Self::Node> {
        self.plans.keys().copied().collect()
    }
    fn successors(&self, node: &Self::Node) -> Vec<Self::Node> {
        self.dependencies
            .get(node)
            .map_or_else(Vec::new, |dependencies| {
                dependencies.iter().copied().collect()
            })
    }
}

fn joined_origins<'a>(
    origins: &BTreeSet<LatentSource>,
    span: Span,
    summaries: &'a BTreeMap<CallableSummaryKey, EffectSummary>,
    mode: CallableSummaryMode,
) -> Result<Cow<'a, EffectSummary>, EffectSpecializationError> {
    if origins.is_empty() {
        // A checked empty structural payload (None, or an empty sequence) has
        // no callable to execute. Use an epsilon over-approximation for that
        // unreachable callback branch. Missing bindings and empty direct flow
        // arguments are still rejected when building the dependency graph.
        return Ok(Cow::Owned(EffectSummary::local()));
    }
    let mut combined = None::<Cow<'a, EffectSummary>>;
    for origin in origins {
        let summary = summaries
            .get(&CallableSummaryKey::in_mode(*origin, span, mode))
            .ok_or_else(|| invalid("captured callable dependency has no solution slot"))?;
        match &mut combined {
            Some(combined) => {
                combined.to_mut().join_summary(summary);
            }
            None => combined = Some(Cow::Borrowed(summary)),
        }
    }
    combined.ok_or_else(|| invalid("captured callable has an empty source set"))
}
