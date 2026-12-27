//! Demand-driven analysis of a closed subset of the program.
use super::*;

impl SummarySolver {
    /// Discover the transitive dependencies of the requested roots. A previous
    /// analysis may use a different abstract domain and call semantics. Reuse
    /// its partition only when every selected outgoing edge set agrees. This
    /// makes the selection a union of whole SCCs, closed under dependencies.
    pub fn solve_reachable<S, E>(
        &self,
        units: &[S::Unit],
        is_root: impl Fn(S::Unit) -> bool,
        semantics: &mut S,
        previous: Option<(&CallGraph<S::Unit>, &[Vec<S::Unit>])>,
        checkpoint: &impl Fn() -> Result<(), E>,
    ) -> Result<ComponentSolutions<S::Unit, S::Summary>, E>
    where
        S: InterproceduralSemantics
            + HirAnalysisSemantics<Domain = <S as InterproceduralSemantics>::Domain>,
    {
        checkpoint()?;
        let mut graph = CallGraph::new();
        let mut pending = units
            .iter()
            .copied()
            .filter(|&u| is_root(u))
            .collect::<BTreeSet<_>>();
        let mut selected = BTreeSet::new();
        let mut reusable = previous;
        while let Some(unit) = pending.pop_first() {
            selected.insert(unit);
            // A fresh graph never needs to compare with its own old edges.
            let mut repartition = true;
            self.update_call_graph(
                &[unit],
                &mut graph,
                semantics,
                &|_| true,
                checkpoint,
                &mut repartition,
            )?;
            reusable = reusable.filter(|(prior, _)| {
                prior
                    .iter_dependencies(unit)
                    .eq(graph.iter_dependencies(unit))
            });
            pending.extend(
                graph
                    .iter_dependencies(unit)
                    .filter(|u| !selected.contains(u)),
            );
        }

        if let Some((prior, components)) = reusable {
            let partition = components
                .iter()
                .filter(|component| selected.contains(&component[0]))
                .map(Vec::as_slice)
                .collect::<Vec<_>>();
            if partition.iter().map(|units| units.len()).sum::<usize>() == selected.len() {
                return self.solve_ready(
                    semantics,
                    prior,
                    &partition,
                    SummaryStore::new(),
                    checkpoint,
                );
            }
        }
        let Ok(components) = ordered_components(&graph) else {
            return Ok(ComponentSolutions {
                summaries: SummaryStore::new(),
                convergence: Vec::new(),
                diagnostics: vec![InterproceduralDiagnostic::InvalidCondensationGraph],
            });
        };
        let partition = components.iter().map(Vec::as_slice).collect::<Vec<_>>();
        self.solve_ready(
            semantics,
            &graph,
            &partition,
            SummaryStore::new(),
            checkpoint,
        )
    }
}
