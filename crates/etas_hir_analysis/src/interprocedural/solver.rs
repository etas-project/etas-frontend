mod reachable;

use std::collections::{BTreeMap, BTreeSet};

use etas_utils::{ConvergenceStatus, FixpointEngine, FixpointStats, GraphView, topological_sort};

use crate::intraprocedural::{Control, HirAbstractInterpreter, HirAnalysisSemantics};

use super::{
    AnalysisPhase, AnalysisUnit, CallGraph, HirAnalysisBody, InterproceduralDiagnostic,
    InterproceduralSemantics, SummaryStore, UnitContext,
    adapter::{CallGraphCollectionAdapter, CallGraphDiscoveryState, SummaryApplicationAdapter},
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ComponentConvergence<U>
where
    U: AnalysisUnit,
{
    pub units: Vec<U>,
    pub status: ConvergenceStatus,
    pub stats: FixpointStats,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SummarySolverResult<U, S>
where
    U: AnalysisUnit,
{
    pub summaries: SummaryStore<U, S>,
    pub call_graph: CallGraph<U>,
    pub convergence: Vec<ComponentConvergence<U>>,
    pub diagnostics: Vec<InterproceduralDiagnostic<U>>,
}

/// A partial solution borrows the caller's discovery graph during solving.
/// It only publishes transfers and convergence records for selected components.
pub struct ComponentSolutions<U: AnalysisUnit, S> {
    pub summaries: SummaryStore<U, S>,
    pub convergence: Vec<ComponentConvergence<U>>,
    pub diagnostics: Vec<InterproceduralDiagnostic<U>>,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SummarySolver {
    engine: FixpointEngine,
}

impl SummarySolver {
    pub fn new(engine: FixpointEngine) -> Self {
        Self { engine }
    }

    pub fn solve<S>(
        &self,
        units: impl IntoIterator<Item = S::Unit>,
        semantics: &mut S,
    ) -> SummarySolverResult<S::Unit, S::Summary>
    where
        S: InterproceduralSemantics
            + HirAnalysisSemantics<Domain = <S as InterproceduralSemantics>::Domain>,
    {
        self.solve_with_checkpoint(units, semantics, &|| Ok::<(), std::convert::Infallible>(()))
            .unwrap_or_else(|never| match never {})
    }

    pub(super) fn solve_with_checkpoint<S, E>(
        &self,
        units: impl IntoIterator<Item = S::Unit>,
        semantics: &mut S,
        checkpoint: &impl Fn() -> Result<(), E>,
    ) -> Result<SummarySolverResult<S::Unit, S::Summary>, E>
    where
        S: InterproceduralSemantics
            + HirAnalysisSemantics<Domain = <S as InterproceduralSemantics>::Domain>,
    {
        self.solve_incremental(units, semantics, None, |_| true, checkpoint)
    }

    /// Reuse complete components outside the invalidated dependency closure.
    /// Invalidated units start at bottom because refining a provisional input can
    /// remove outcomes. Joining their old summaries would keep those outcomes.
    pub fn solve_incremental<S, E>(
        &self,
        units: impl IntoIterator<Item = S::Unit>,
        semantics: &mut S,
        previous: Option<SummarySolverResult<S::Unit, S::Summary>>,
        dirty: impl Fn(S::Unit) -> bool,
        checkpoint: &impl Fn() -> Result<(), E>,
    ) -> Result<SummarySolverResult<S::Unit, S::Summary>, E>
    where
        S: InterproceduralSemantics
            + HirAnalysisSemantics<Domain = <S as InterproceduralSemantics>::Domain>,
    {
        self.solve_partitioned(units, semantics, previous, dirty, checkpoint, |_, _, _| {
            Ok(Vec::new())
        })
    }

    /// Offer the canonical callee-first SCC partition after discovery.
    /// A scheduler may decline any component. It can release a caller only
    /// after solving its dependencies and publishing their verified facts.
    pub fn solve_partitioned<S, E>(
        &self,
        units: impl IntoIterator<Item = S::Unit>,
        semantics: &mut S,
        previous: Option<SummarySolverResult<S::Unit, S::Summary>>,
        dirty: impl Fn(S::Unit) -> bool,
        checkpoint: &impl Fn() -> Result<(), E>,
        schedule: impl FnOnce(
            &mut S,
            &CallGraph<S::Unit>,
            &[Vec<S::Unit>],
        ) -> Result<Vec<ComponentSolutions<S::Unit, S::Summary>>, E>,
    ) -> Result<SummarySolverResult<S::Unit, S::Summary>, E>
    where
        S: InterproceduralSemantics
            + HirAnalysisSemantics<Domain = <S as InterproceduralSemantics>::Domain>,
    {
        checkpoint()?;
        let mut units = units.into_iter().collect::<Vec<_>>();
        units.sort();
        units.dedup();

        // A sweep can refine values without invalidating any transfers. Its
        // discovery graph, SCC order and summaries are then already complete.
        let mut repartition = previous
            .as_ref()
            .is_none_or(|p| !p.diagnostics.is_empty() || !p.call_graph.same_units(&units));
        let rebuild_all = previous.as_ref().is_none_or(|p| !p.diagnostics.is_empty());
        let dirty = |unit| rebuild_all || dirty(unit);
        let mut diagnostics = Vec::new();
        let (mut call_graph, mut summaries, prior) = match previous {
            Some(previous)
                if !repartition
                    && !units
                        .iter()
                        .copied()
                        .any(|u| dirty(u) || semantics.refresh_edges(u)) =>
            {
                return Ok(previous);
            }
            Some(previous) => (
                previous.call_graph,
                previous.summaries,
                previous.convergence,
            ),
            None => (CallGraph::new(), SummaryStore::new(), Vec::new()),
        };
        self.update_call_graph(
            &units,
            &mut call_graph,
            semantics,
            &dirty,
            checkpoint,
            &mut repartition,
        )?;
        for unit in units.into_iter().filter(|unit| dirty(*unit)) {
            checkpoint()?;
            summaries.insert(unit, etas_utils::JoinSemiLattice::bottom());
        }

        // Reuse the canonical order until discovery changes the vertex or
        // edge set. A late-bound call can merge or split existing SCCs.
        let components = if repartition {
            match ordered_components(&call_graph) {
                Ok(components) => components,
                Err(()) => {
                    diagnostics.push(InterproceduralDiagnostic::InvalidCondensationGraph);
                    return Ok(SummarySolverResult {
                        summaries,
                        call_graph,
                        convergence: Vec::new(),
                        diagnostics,
                    });
                }
            }
        } else {
            prior
                .iter()
                .map(|component| component.units.clone())
                .collect()
        };
        let mut retained = prior
            .into_iter()
            .filter(|component| component.units.iter().all(|unit| !dirty(*unit)))
            .map(|component| (component.units[0], component))
            .collect::<BTreeMap<_, _>>();

        // The serial order remains canonical, including the convergence
        // report. Workers return disjoint sets, ordered by component ID below.
        for batch in schedule(semantics, &call_graph, &components)? {
            for (unit, summary) in batch.summaries.into_summaries() {
                summaries.insert(unit, summary);
            }
            for component in batch.convergence {
                retained.insert(component.units[0], component);
            }
        }
        let mut convergence = Vec::new();
        for component in components {
            checkpoint()?;
            if let Some(cached) = retained.remove(&component[0])
                && cached.units == component
            {
                convergence.push(cached);
                continue;
            }
            // An updated edge can merge or split SCCs. Restart every member
            // of a changed component so stale outcomes can disappear.
            for unit in component.iter().copied().filter(|unit| !dirty(*unit)) {
                summaries.insert(unit, etas_utils::JoinSemiLattice::bottom());
            }
            let (next, report) = self.solve_component(
                semantics,
                &call_graph,
                component,
                summaries,
                &mut diagnostics,
                checkpoint,
            )?;
            summaries = next;
            convergence.push(report);
        }

        checkpoint()?;
        Ok(SummarySolverResult {
            summaries,
            call_graph,
            convergence,
            diagnostics,
        })
    }

    /// Solve closed sink SCCs selected from the partition supplied to
    /// `solve_partitioned`. They have no dependencies outside each component.
    /// Discovery, ordering and the graph itself belong to the enclosing sweep.
    pub fn solve_independent<S, E>(
        &self,
        semantics: &mut S,
        graph: &CallGraph<S::Unit>,
        components: &[&[S::Unit]],
        checkpoint: &impl Fn() -> Result<(), E>,
    ) -> Result<ComponentSolutions<S::Unit, S::Summary>, E>
    where
        S: InterproceduralSemantics
            + HirAnalysisSemantics<Domain = <S as InterproceduralSemantics>::Domain>,
    {
        self.solve_ready(
            semantics,
            graph,
            components,
            SummaryStore::new(),
            checkpoint,
        )
    }

    /// Solve a batch after its predecessor SCCs have finished. The caller
    /// supplies only the imported summaries needed by this batch. They remain
    /// read-only and are not part of the returned solution.
    pub fn solve_ready<S, E>(
        &self,
        semantics: &mut S,
        graph: &CallGraph<S::Unit>,
        components: &[&[S::Unit]],
        mut summaries: SummaryStore<S::Unit, S::Summary>,
        checkpoint: &impl Fn() -> Result<(), E>,
    ) -> Result<ComponentSolutions<S::Unit, S::Summary>, E>
    where
        S: InterproceduralSemantics
            + HirAnalysisSemantics<Domain = <S as InterproceduralSemantics>::Domain>,
    {
        let imports = summaries.iter().map(|(&unit, _)| unit).collect::<Vec<_>>();
        let mut convergence = Vec::with_capacity(components.len());
        let mut diagnostics = Vec::new();
        for &component in components {
            checkpoint()?;
            for &unit in component {
                summaries.ensure_bottom(unit);
            }
            let (next, report) = self.solve_component(
                semantics,
                graph,
                component.to_vec(),
                summaries,
                &mut diagnostics,
                checkpoint,
            )?;
            summaries = next;
            convergence.push(report);
        }
        checkpoint()?;
        for unit in imports {
            summaries.remove(unit);
        }
        Ok(ComponentSolutions {
            summaries,
            convergence,
            diagnostics,
        })
    }

    fn solve_component<S, E>(
        &self,
        semantics: &mut S,
        call_graph: &CallGraph<S::Unit>,
        component: Vec<S::Unit>,
        summaries: SummaryStore<S::Unit, S::Summary>,
        diagnostics: &mut Vec<InterproceduralDiagnostic<S::Unit>>,
        checkpoint: &impl Fn() -> Result<(), E>,
    ) -> Result<
        (
            SummaryStore<S::Unit, S::Summary>,
            ComponentConvergence<S::Unit>,
        ),
        E,
    >
    where
        S: InterproceduralSemantics
            + HirAnalysisSemantics<Domain = <S as InterproceduralSemantics>::Domain>,
    {
        let cyclic = component.len() > 1 || call_graph.has_call(component[0], component[0]);
        semantics.begin_component(&component, cyclic);
        let result = self.engine.try_solve_worklist(
            summaries,
            component.clone(),
            |unit, summaries| {
                checkpoint()?;
                let changed =
                    self.transfer_unit(*unit, semantics, summaries, diagnostics, checkpoint)?;
                checkpoint()?;
                Ok(changed)
            },
            |unit, _summaries| {
                if !cyclic {
                    return Vec::new();
                }
                call_graph
                    .dependents(*unit)
                    .into_iter()
                    .filter(|dependent| component.binary_search(dependent).is_ok())
                    .collect()
            },
        )?;
        if result.status == ConvergenceStatus::IterationLimitReached {
            push_unique(
                diagnostics,
                InterproceduralDiagnostic::IterationLimitReached {
                    component: component.clone(),
                },
            );
        }
        let mut result = result;
        semantics.end_component(&component, &mut result.value);
        Ok((
            result.value,
            ComponentConvergence {
                units: component,
                status: result.status,
                stats: result.stats,
            },
        ))
    }

    fn update_call_graph<S, E>(
        &self,
        units: &[S::Unit],
        graph: &mut CallGraph<S::Unit>,
        semantics: &mut S,
        dirty: &impl Fn(S::Unit) -> bool,
        checkpoint: &impl Fn() -> Result<(), E>,
        repartition: &mut bool,
    ) -> Result<(), E>
    where
        S: InterproceduralSemantics
            + HirAnalysisSemantics<Domain = <S as InterproceduralSemantics>::Domain>,
    {
        for unit in units {
            checkpoint()?;
            graph.add_unit(*unit);
        }

        for unit in units {
            if !dirty(*unit) && !semantics.refresh_edges(*unit) {
                continue;
            }
            checkpoint()?;
            semantics.select_unit(*unit);
            let previous = graph.clear_dependencies(*unit);
            for dependency in semantics.unit_dependencies(*unit) {
                graph.add_call(*unit, dependency);
            }
            let body = semantics.body_of(*unit);
            if body.is_traversable() && semantics.needs_body_discovery(*unit) {
                let adapter = CallGraphCollectionAdapter::new(semantics, *unit, graph);
                let mut interpreter = HirAbstractInterpreter::new(adapter);
                traverse_body(&mut interpreter, body, CallGraphDiscoveryState, checkpoint)?;
                checkpoint()?;
            }
            if !*repartition && !graph.has_dependencies(*unit, &previous) {
                *repartition = true;
            }
        }

        Ok(())
    }

    fn transfer_unit<S, E>(
        &self,
        unit: S::Unit,
        semantics: &mut S,
        summaries: &mut SummaryStore<S::Unit, S::Summary>,
        diagnostics: &mut Vec<InterproceduralDiagnostic<S::Unit>>,
        checkpoint: &impl Fn() -> Result<(), E>,
    ) -> Result<bool, E>
    where
        S: InterproceduralSemantics
            + HirAnalysisSemantics<Domain = <S as InterproceduralSemantics>::Domain>,
    {
        semantics.select_unit(unit);
        let context = UnitContext::new(unit, AnalysisPhase::SolveSummaries);
        let body = semantics.body_of(unit);

        match body {
            HirAnalysisBody::External => {
                let summary = semantics.external_summary(context);
                let summary = semantics.stabilize_summary(context, summary, summaries.get(unit));
                return Ok(summaries.join_summary(unit, summary));
            }
            HirAnalysisBody::Missing => {
                push_unique(diagnostics, InterproceduralDiagnostic::MissingBody { unit });
                let summary = semantics.missing_summary(context);
                let summary = semantics.stabilize_summary(context, summary, summaries.get(unit));
                return Ok(summaries.join_summary(unit, summary));
            }
            HirAnalysisBody::Block(_)
            | HirAnalysisBody::Expr(_)
            | HirAnalysisBody::HandlerArm(_) => {}
        }

        let entry = semantics.begin_unit(context);
        let exit = {
            let adapter = SummaryApplicationAdapter::new(semantics, unit, summaries, diagnostics);
            let mut interpreter = HirAbstractInterpreter::new(adapter);
            traverse_body(&mut interpreter, body, entry, checkpoint)?
        };
        let summary = semantics.end_unit(context, exit);
        let summary = semantics.stabilize_summary(context, summary, summaries.get(unit));
        Ok(summaries.join_summary(unit, summary))
    }
}

impl HirAnalysisBody {
    fn is_traversable(self) -> bool {
        matches!(self, Self::Block(_) | Self::Expr(_) | Self::HandlerArm(_))
    }
}

fn traverse_body<S, E>(
    interpreter: &mut HirAbstractInterpreter<S>,
    body: HirAnalysisBody,
    state: S::Domain,
    checkpoint: &impl Fn() -> Result<(), E>,
) -> Result<Control<S::Domain>, E>
where
    S: HirAnalysisSemantics,
{
    match body {
        HirAnalysisBody::Block(block) => interpreter.try_block_control(block, state, checkpoint),
        HirAnalysisBody::Expr(expr) => interpreter.try_expr_control(expr, state, checkpoint),
        HirAnalysisBody::HandlerArm(handler) => {
            let body = interpreter
                .context()
                .handler_arm_body(handler)
                .expect("handler arm analysis body should exist in HIR tree");
            interpreter.try_block_control(body, state, checkpoint)
        }
        HirAnalysisBody::External | HirAnalysisBody::Missing => Ok(Control::normal(state)),
    }
}

#[derive(Clone, Debug)]
struct ComponentGraph {
    nodes: Vec<usize>,
    edges: BTreeMap<usize, BTreeSet<usize>>,
}

impl GraphView for ComponentGraph {
    type Node = usize;

    fn nodes(&self) -> Vec<Self::Node> {
        self.nodes.clone()
    }

    fn successors(&self, node: &Self::Node) -> Vec<Self::Node> {
        self.edges
            .get(node)
            .map(|successors| successors.iter().copied().collect())
            .unwrap_or_default()
    }
}

fn ordered_components<U>(graph: &CallGraph<U>) -> Result<Vec<Vec<U>>, ()>
where
    U: AnalysisUnit,
{
    let components = etas_utils::strongly_connected_components(graph)
        .into_iter()
        .map(|component| {
            let mut nodes = component.nodes;
            nodes.sort();
            nodes
        })
        .collect::<Vec<_>>();

    let mut component_by_node = BTreeMap::new();
    for (index, component) in components.iter().enumerate() {
        for node in component {
            component_by_node.insert(*node, index);
        }
    }

    let mut component_graph = ComponentGraph {
        nodes: (0..components.len()).collect(),
        edges: BTreeMap::new(),
    };

    for caller in graph.units() {
        let caller_component = component_by_node[&caller];
        for callee in graph.dependencies(caller) {
            let callee_component = component_by_node[&callee];
            if caller_component != callee_component {
                component_graph
                    .edges
                    .entry(caller_component)
                    .or_default()
                    .insert(callee_component);
            }
        }
    }

    let mut order = topological_sort(&component_graph).map_err(|_| ())?;
    order.reverse();
    Ok(order
        .into_iter()
        .map(|index| components[index].clone())
        .collect())
}

fn push_unique<T>(items: &mut Vec<T>, item: T)
where
    T: PartialEq,
{
    if !items.contains(&item) {
        items.push(item);
    }
}
