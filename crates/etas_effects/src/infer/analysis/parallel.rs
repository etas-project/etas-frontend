//! Components become eligible when all imported summaries are immutable.
//! A failed isolation check never releases dependents: the ordinary ordered
//! sweep handles the rejected component and all remaining work.
use crate::infer::semantics::publication::PublishedSummary;
use etas_hir::{HirExpr, HirExprId, HirFlowBody, HirItem, HirItemId, HirRevision, HirStmt};
use etas_hir_analysis::interprocedural::{
    CallGraph, ComponentSolutions, SummarySolver, SummaryStore,
};
use etas_utils::{PipelineExecutionControl, PipelineInterruption};
use std::collections::{HashMap, HashSet};
use std::sync::Arc;
use std::time::Instant;

use super::EffectAnalysisInput;
use crate::EffectUnit;
use crate::infer::semantics::{
    engine::{EffectIndexes, EffectSemantics},
    type_queries::EffectTypeQueries,
};

#[derive(Clone, Default)]
struct Work {
    weight: usize,
    shared: bool,
    speculative: bool,
    needs_discovery: bool,
}

/// Count the primitive transfers, extra control-flow joins and call
/// substitutions while constructing the shared typed index.
pub(crate) struct WorkIndex {
    dense: Vec<Work>,
    sparse: HashMap<HirItemId, Work>,
}

fn path_definition<'a>(hir: &'a HirRevision, expr: &HirExpr) -> Option<&'a etas_hir::SymbolDef> {
    let HirExpr::Path(path) = expr else {
        return None;
    };
    let etas_hir::ResolveResult::Resolved(symbol) = path.resolution else {
        return None;
    };
    Some(&hir.symbols.get(symbol)?.def)
}

impl WorkIndex {
    pub(crate) fn new(hir: &HirRevision) -> Self {
        // Avoid a hash operation per expression in ordinary source HIR.
        // Linked images may keep an ID extent much larger than local code.
        let mut work = Self {
            dense: if hir.items.len() <= hir.index().expr_item.len() {
                vec![Work::default(); hir.items.len()]
            } else {
                Vec::new()
            },
            sparse: HashMap::new(),
        };
        for (id, stmt) in hir.stmts.iter() {
            if matches!(
                stmt,
                HirStmt::For { .. } | HirStmt::While { .. } | HirStmt::Retry { .. }
            ) && let Some(&item) = hir.index().stmt_item.get(&id)
            {
                work.entry(item).weight += 16;
            }
        }
        work
    }

    fn entry(&mut self, item: HirItemId) -> &mut Work {
        if let Some(work) = self.dense.get_mut(item.0 as usize) {
            work
        } else {
            self.sparse.entry(item).or_default()
        }
    }

    fn get(&self, item: HirItemId) -> Option<&Work> {
        self.dense
            .get(item.0 as usize)
            .or_else(|| self.sparse.get(&item))
            .filter(|work| work.weight != 0)
    }

    /// Bulk owner lookup avoids hashing every HIR ID during the index pass.
    /// For sparse linked images, use the existing compact HIR index directly.
    pub(crate) fn observer<'a>(
        &'a mut self,
        hir: &'a HirRevision,
        types: &'a etas_types::TypeOutput,
    ) -> impl FnMut(HirExprId, &HirExpr) + 'a {
        let owners = &hir.index().expr_item;
        let dense = (hir.exprs.len() <= 2 * owners.len()).then(|| {
            let mut slots = vec![None; hir.exprs.len()];
            for (id, &item) in owners.iter() {
                slots[id.0 as usize] = Some(item);
            }
            slots
        });
        move |id, expr| {
            let item = match &dense {
                Some(slots) => slots[id.0 as usize],
                None => owners.get(&id).copied(),
            };
            if let Some(item) = item {
                Self::observe(self.entry(item), hir, types, id, expr);
            }
        }
    }

    fn observe(
        work: &mut Work,
        hir: &HirRevision,
        types: &etas_types::TypeOutput,
        id: HirExprId,
        expr: &HirExpr,
    ) {
        work.weight += 1;
        if !work.needs_discovery {
            // The only path references admitted by the fast path are local
            // bindings. Callable names, constructors, closures and all other
            // nontrivial expressions still use ordinary call discovery.
            work.needs_discovery = match expr {
                HirExpr::Literal(_)
                | HirExpr::Binary { .. }
                | HirExpr::Unary { .. }
                | HirExpr::Block(_)
                | HirExpr::If { .. }
                | HirExpr::Match { .. } => false,
                HirExpr::Path(_) => !matches!(
                    path_definition(hir, expr),
                    Some(etas_hir::SymbolDef::Param { .. } | etas_hir::SymbolDef::Local { .. })
                ),
                _ => true,
            };
        }
        match expr {
            HirExpr::If { .. } => work.weight += 6,
            HirExpr::Match { arms, .. } => work.weight += 3 * arms.len(),
            HirExpr::Call { callee, .. }
                if types.facts.source_flow_calls.contains_key(&id)
                    || matches!(path_definition(hir,&hir.exprs[*callee]), Some(etas_hir::SymbolDef::Item {item}) if matches!(hir.items[*item], HirItem::Flow(_))) =>
            {
                work.weight += 12;
                if let Some(generic) = types.facts.generic_instantiations.get(&id) {
                    work.weight +=
                        4 * (generic.type_bindings.len() + generic.effect_row_bindings.len());
                }
            }
            // Checked calls often need just the immutable SDK descriptor
            // and solved predecessors. Account for the extra specialization
            // work, then verify the transfer before publishing it.
            HirExpr::Call { .. } | HirExpr::MethodCall { .. } => {
                work.weight += 64;
                work.speculative = true;
            }
            HirExpr::Perform { .. } | HirExpr::Infer { .. } => {
                work.weight += 16;
                work.speculative = true;
            }
            HirExpr::SpecMethodCall { .. }
            | HirExpr::Handle { .. }
            | HirExpr::Handler { .. }
            | HirExpr::Lambda { .. }
            | HirExpr::Reflect(_) => work.shared = true,
            _ => {}
        }
    }

    /// Account for implicit dependency sources on otherwise simple
    /// expressions (e.g. an existential coercion or method witness).
    pub(crate) fn index_implicit_calls(
        &mut self,
        hir: &HirRevision,
        types: &etas_types::TypeOutput,
    ) {
        let facts = &types.facts;
        for (expr, call) in &facts.checked_method_calls {
            if let Some(&owner) = hir.index().expr_item.get(expr) {
                let work = self.entry(owner);
                work.needs_discovery = true;
                // External dispatch may publish a metadata target and lexical
                // frame. Keep it on the ordered path from the outset.
                work.shared |= matches!(
                    call.target,
                    etas_types::method::MethodTarget::External { .. }
                        | etas_types::method::MethodTarget::BoundSpec { .. }
                );
            }
        }
        for expr in facts
            .declared_call_arguments
            .keys()
            .chain(facts.existential_packs.keys())
            .chain(facts.reflections.keys())
            .chain(facts.agent_inferences.keys())
            .chain(facts.generic_instantiations.keys())
            .chain(facts.std_intrinsic_calls.keys())
        {
            if let Some(&owner) = hir.index().expr_item.get(expr) {
                self.entry(owner).needs_discovery = true;
            }
        }
    }

    pub(crate) fn needs_discovery(&self, unit: EffectUnit) -> bool {
        match unit {
            EffectUnit::Item(item) => self.get(item).is_none_or(|work| work.needs_discovery),
            _ => true,
        }
    }

    /// Estimate live transfer storage in units of one fact per weighted
    /// operation. The same estimate is used on ordered retries and on
    /// independent waves. A strongly connected component is indivisible.
    pub(crate) fn component_bytes(&self, units: &[EffectUnit]) -> usize {
        units.iter().fold(0usize, |bytes, unit| {
            let weight = unit
                .owner()
                .and_then(|owner| self.get(owner))
                .map_or(1, |w| w.weight);
            bytes.saturating_add(weight.saturating_mul(size_of::<crate::EffectSummary>()))
        })
    }

    fn cost(
        &self,
        unit: EffectUnit,
        hir: &HirRevision,
        excluded: &HashSet<HirItemId>,
    ) -> Option<usize> {
        let EffectUnit::Item(item) = unit else {
            return None;
        };
        let HirItem::Flow(flow) = &hir.items[item] else {
            return None;
        };
        let work = self.get(item)?;
        (!work.shared
            && !excluded.contains(&item)
            && flow.type_params.is_empty()
            && matches!(flow.body, HirFlowBody::Block(_) | HirFlowBody::Expr { .. }))
        .then_some(work.weight)
    }
}

#[derive(Default)]
pub(super) struct Stats {
    pub candidates: usize,
    pub peak_wave_units: usize,
    pub peak_wave_imports: usize,
    pub shared_imports: usize,
    pub cost: usize,
    pub dependency: usize,
    pub semantics: usize,
    pub waves: usize,
    pub pending_after_narrow: usize,
    pub attempted: usize,
    pub rejected: usize,
    pub serial_ready: usize,
    pub serial_ns: u64,
}

type Batch = ComponentSolutions<EffectUnit, PublishedSummary>;

pub(super) fn solve<'a>(
    input: &EffectAnalysisInput<'a>,
    indexes: &EffectIndexes<'a>,
    semantics: &mut EffectSemantics<'_>,
    graph: &CallGraph<EffectUnit>,
    components: &[Vec<EffectUnit>],
    control: Option<&'a dyn PipelineExecutionControl>,
    stats: &mut Stats,
) -> Result<Vec<Batch>, PipelineInterruption> {
    let executor = etas_utils::CompilerExecutor::for_request(8);
    stats.candidates = components.len();
    if executor.jobs() < 2 || components.len() < 2 {
        stats.cost = components.len();
        return Ok(Vec::new());
    }
    if !input.frozen_calls.is_empty() {
        stats.semantics = components.len();
        return Ok(Vec::new());
    }
    let excluded: HashSet<_> = semantics
        .analysis_units
        .iter()
        .filter(|unit| !matches!(unit, EffectUnit::Item(_)))
        .filter_map(|unit| unit.owner())
        .collect();
    // The partition is in callee-first order. An SCC becomes ready one
    // level after its last prerequisite. Exclude static barriers here, then
    // recheck publication if an attempted transfer fails isolation.
    let mut component_of = HashMap::new();
    let mut levels = Vec::<Vec<(usize, usize)>>::new();
    let mut depths = vec![None; components.len()];
    let mut eligible = 0;
    let mut total_work = 0;
    for (index, component) in components.iter().enumerate() {
        if let Some(control) = control {
            control.checkpoint()?;
        }
        for &unit in component {
            component_of.insert(unit, index);
        }
        let Some(weight) = component
            .iter()
            .map(|&unit| indexes.work.cost(unit, input.hir, &excluded))
            .sum::<Option<usize>>()
        else {
            stats.semantics += 1;
            continue;
        };
        let depth = component
            .iter()
            .flat_map(|&unit| graph.iter_dependencies(unit))
            .map(|dependency| component_of[&dependency])
            .filter(|&source| source != index)
            .try_fold(0, |level, source| Some(level.max(depths[source]? + 1)));
        let Some(depth) = depth else {
            stats.dependency += 1;
            continue;
        };
        depths[index] = Some(depth);
        if levels.len() == depth {
            levels.push(Vec::new());
        }
        levels[depth].push((index, weight));
        total_work += weight;
        eligible += 1;
    }

    // Avoid creating isolated workers for a serial chain, a small request,
    // or the serial tail after the last potentially parallel level.
    const GRAIN: usize = 2304;
    // Pool setup and merging dominate a single wave of light functions.
    // Amortize that cost over the request, including later ready levels.
    const MIN_PARALLEL_WORK: usize = 6 * GRAIN;
    let Some(last_wide) = levels
        .iter()
        .rposition(|level| {
            level.len() >= 2 && level.iter().map(|(_, weight)| weight).sum::<usize>() >= 2 * GRAIN
        })
        .filter(|_| total_work >= MIN_PARALLEL_WORK)
    else {
        stats.cost += eligible;
        return Ok(Vec::new());
    };
    let mut grain = GRAIN;
    let mut solved = Vec::new();
    let mut saw_narrow = false;
    for (level, mut ready) in levels.into_iter().enumerate() {
        if stats.rejected > 0 {
            let before = ready.len();
            ready.retain(|&(id, _)| {
                components[id]
                    .iter()
                    .flat_map(|&unit| graph.iter_dependencies(unit))
                    .all(|unit| {
                        component_of[&unit] == id || semantics.published.contains_key(&unit)
                    })
            });
            stats.dependency += before - ready.len();
            eligible -= before - ready.len();
        }
        if ready.is_empty() {
            continue;
        }
        if level > last_wide {
            stats.cost += eligible;
            break;
        }
        eligible -= ready.len();
        // All siblings read the same completed predecessor level. Bound
        // transient fact tables before dispatch, then publish and release
        // the admitted prefix before scheduling the next one. There is no
        // wait while an outer query or an oversized component owns memory.
        let budget = executor.memory_budget();
        let mut remaining = ready.as_slice();
        while !remaining.is_empty() {
            let available = budget.available();
            let mut count = 0;
            let mut bytes = 0usize;
            for &(index, _) in remaining {
                let next = bytes.saturating_add(indexes.work.component_bytes(&components[index]));
                if next > available && count > 0 {
                    break;
                }
                count += 1;
                bytes = next;
            }
            // Another stage may reserve a page between the estimate and
            // the atomic claim. Only a single SCC may exceed the budget.
            let _reservation = if count == 1 {
                budget.reserve_batch_for(etas_utils::compiler_memory::Owner::Effects, bytes, 1)
            } else if let Some(lease) =
                budget.try_reserve_for(etas_utils::compiler_memory::Owner::Effects, bytes)
            {
                lease
            } else {
                count = 1;
                budget.reserve_batch_for(
                    etas_utils::compiler_memory::Owner::Effects,
                    indexes.work.component_bytes(&components[remaining[0].0]),
                    1,
                )
            };
            if count < remaining.len() {
                budget.record_reduced_batch();
            }
            let (ready, rest) = remaining.split_at(count);
            remaining = rest;
            let work: usize = ready.iter().map(|(_, weight)| *weight).sum();
            let jobs = executor.jobs().min(ready.len()).min(work / grain).max(1);
            let serial = jobs == 1;
            let started = Instant::now();
            if serial {
                if !saw_narrow {
                    stats.pending_after_narrow = eligible;
                    saw_narrow = true;
                }
            } else {
                if stats.waves == 0 {
                    // Initialize before dispatch: otherwise the first expression in
                    // each worker can contend on this shared OnceLock.
                    input.type_indexes.shapes(input.types);
                }
                stats.waves += 1;
            }
            stats.attempted += ready.len();
            // Keep similarly sized neighboring bodies together for HIR locality.
            // A source-order weighted partition also avoids sorting each wave.
            let mut chunks = vec![Vec::new(); jobs];
            let mut next = 0;
            let mut scheduled = 0;
            let total = ready.len();
            for (offset, (id, weight)) in ready.iter().copied().enumerate() {
                let component = components[id].as_slice();
                // Keep a speculative call separate so one rejected transfer
                // cannot invalidate an entire chunk of unrelated ready leaves.
                if !serial
                    && component.iter().any(|unit| {
                        unit.owner()
                            .and_then(|id| indexes.work.get(id))
                            .is_some_and(|work| work.speculative)
                    })
                {
                    chunks.push(vec![component]);
                } else {
                    if next + 1 < jobs
                        && !chunks[next].is_empty()
                        && (scheduled >= work * (next + 1) / jobs
                            || total - offset == jobs - next - 1)
                    {
                        next += 1;
                    }
                    chunks[next].push(component);
                }
                scheduled += weight;
            }
            chunks.retain(|chunk| !chunk.is_empty());
            let wave_units = chunks.iter().flatten().map(|c| c.len()).sum();
            stats.peak_wave_units = stats.peak_wave_units.max(wave_units);
            let profiling = semantics.callable_summaries.get_mut().metrics.enabled;
            let units = &semantics.analysis_units;
            let published = &semantics.published;
            let batches = executor.limited(jobs).try_map(chunks, control, |chunk| {
                let _fingerprints = crate::infer::domain::TraceFingerprintScope::enter();
                let checkpoint = || control.map_or(Ok(()), |control| control.checkpoint());
                let mut worker = EffectSemantics::from_input(
                    input.clone(),
                    indexes,
                    EffectTypeQueries::read_only().into(),
                    Default::default(),
                );
                worker.analysis_units = Arc::clone(units);
                worker.reserved_wave = true;
                worker.query_control = control;
                worker.callable_summaries.get_mut().metrics.enabled = profiling;
                let mut owners = HashSet::new();
                let mut imports = SummaryStore::new();
                let mut imported = HashSet::new();
                for &unit in chunk.iter().flat_map(|c| c.iter()) {
                    owners.extend(unit.owner());
                    for dependency in graph.iter_dependencies(unit) {
                        if let Some(summary) = published.get(&dependency)
                            && !imports.contains(dependency)
                        {
                            imports.insert(dependency, summary.clone());
                            imported.extend(dependency.owner());
                            worker.published.insert(dependency, summary.clone());
                        }
                    }
                }
                let shared_imports = worker.published.len();
                let started = Instant::now();
                let result = SummarySolver::default().solve_ready(
                    &mut worker,
                    graph,
                    &chunk,
                    imports,
                    &checkpoint,
                )?;
                let ns = started.elapsed().as_nanos();
                worker.select_reader(None);
                if let Some(error) = worker.callable_summaries.borrow_mut().interruption.take() {
                    return Err(error);
                }
                // Only summary reads may cross the batch boundary. Do not expose
                // imported summaries as newly computed body facts.
                worker
                    .published
                    .retain(|unit, _| !published.contains_key(unit));
                let valid = result.diagnostics.is_empty() && worker.independent(&owners, &imported);
                Ok((
                    ns,
                    shared_imports,
                    chunk.len(),
                    std::mem::take(&mut worker.callable_summaries.get_mut().metrics),
                    valid.then(|| (worker.take_transfers(), result)),
                ))
            })?;
            let nanos: u128 = batches.iter().map(|(ns, ..)| *ns).sum();
            if !serial && nanos > 0 {
                grain = (1_000_000 * work as u128 / nanos).clamp(512, 4608) as usize;
            }
            let wave_imports: usize = batches.iter().map(|(_, imports, ..)| *imports).sum();
            stats.peak_wave_imports = stats.peak_wave_imports.max(wave_imports);
            stats.shared_imports += wave_imports;
            for (_, _, count, metrics, batch) in batches {
                semantics
                    .callable_summaries
                    .get_mut()
                    .metrics
                    .merge(metrics);
                let Some((transfers, result)) = batch else {
                    stats.semantics += count;
                    stats.rejected += count;
                    continue;
                };
                if !semantics.merge_independent(transfers) {
                    stats.semantics += count;
                    stats.rejected += count;
                    continue;
                }
                if serial {
                    stats.serial_ready += count;
                    stats.cost += count;
                }
                solved.push(result);
            }
            if serial {
                stats.serial_ns += started.elapsed().as_nanos() as u64;
            }
        }
    }
    Ok(solved)
}
