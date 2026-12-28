//! Cross-revision equation inputs. A clean owner contributes its original
//! materialization inputs, never an executable plan. Solver-local environments
//! can only be replaced when they are closed over the selected component.
use super::EffectRoundSession;
use crate::{
    EffectAnalysisOutput, EffectPipelineError, EffectUnit,
    infer::analysis::{EffectAnalysisInput, run_effect_analysis},
};
use etas_hir::{HirExpr, HirItem, HirItemId};
use etas_hir_analysis::interprocedural::CallGraph;
use std::collections::BTreeSet;

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize, etas_core::RetainedSize)]
pub struct RevisionAnalysis {
    pub analysis: EffectAnalysisOutput,
    pub(super) suspension:
        Option<std::collections::BTreeMap<EffectUnit, crate::suspension::SuspensionSummary>>,
    barriers: BTreeSet<HirItemId>,
    opaque_equations: bool,
    equation_types: Vec<(etas_types::TypeId, u32)>,
    edges: Vec<(EffectUnit, EffectUnit)>,
}

type Suspension = std::collections::BTreeMap<EffectUnit, crate::suspension::SuspensionSummary>;

/// A disk writer borrows the newly solved inputs once, before materialization.
/// The validated suspension projection becomes available later in the round.
pub enum RevisionCapture {
    Native(Box<RevisionAnalysis>),
    Encoded(Vec<u8>, Option<Suspension>),
}

impl RevisionCapture {
    pub(super) fn set_suspension(&mut self, suspension: Suspension) {
        match self {
            Self::Native(revision) => revision.suspension = Some(suspension),
            Self::Encoded(_, slot) => *slot = Some(suspension),
        }
    }
}

type ResultGraph = (EffectAnalysisOutput, CallGraph<EffectUnit>);

impl RevisionAnalysis {
    fn capture(
        snapshots: &crate::infer::analysis::EffectSourceSnapshots,
        barriers: BTreeSet<HirItemId>,
        output: &mut EffectAnalysisOutput,
        graph: &CallGraph<EffectUnit>,
        encoder: Option<fn(&Self) -> Option<Vec<u8>>>,
    ) -> Option<RevisionCapture> {
        let edges = graph
            .units()
            .into_iter()
            .flat_map(|caller| {
                graph
                    .iter_dependencies(caller)
                    .map(move |callee| (caller, callee))
            })
            .collect();
        let graphs = std::mem::take(&mut output.inputs.external_descriptor_graphs);
        // Unit inputs already contain all final summaries on successful rounds.
        let summaries = output
            .summaries
            .iter()
            .all(|(u, v)| output.inputs.unit_effects.shared().get(u) == Some(v))
            .then(|| std::mem::take(&mut output.summaries));
        let analysis = if encoder.is_some() {
            std::mem::take(output)
        } else {
            output.clone()
        };
        let equation_types = snapshots
            .equation_types
            .lock()
            .unwrap()
            .iter()
            .map(|&id| (id, id.0))
            .collect();
        let revision = Self {
            analysis,
            suspension: None,
            edges,
            barriers,
            opaque_equations: snapshots.opaque_equations(),
            equation_types,
        };
        let saved = if let Some(encode) = encoder {
            let bytes = encode(&revision);
            *output = revision.analysis;
            bytes.map(|bytes| RevisionCapture::Encoded(bytes, None))
        } else {
            Some(RevisionCapture::Native(Box::new(revision)))
        };
        output.inputs.external_descriptor_graphs = graphs;
        if let Some(summaries) = summaries {
            output.summaries = summaries;
        }
        saved
    }

    pub fn restore_suspension(&mut self, suspension: Option<Suspension>) {
        self.suspension = suspension;
    }

    /// Frame identities for lexical calls are stable under relocation.
    /// Opaque invocation equations and projected call inputs may also
    /// contain local operands. They require a fresh fixed point.
    pub fn relocatable(&self, types_changed: bool) -> bool {
        let inputs = &self.analysis.inputs;
        // Loop headers in item bodies use only unit and block identity.
        // Callback cycles can incorporate call-site spans, and recursive
        // exit equations carry receiving-store type identifiers.
        !self.opaque_equations
            && (!types_changed || self.equation_types.iter().all(|(id, raw)| id.0 == *raw))
            && self
                .analysis
                .convergence
                .iter()
                .flat_map(|c| &c.units)
                .all(|u| matches!(u, EffectUnit::Item(_) | EffectUnit::HandlerArm { .. }))
            && inputs.captured_callables.is_empty()
            && inputs
                .parameter_projections
                .iter()
                .all(|(id, p)| p.call_inputs.is_empty() && p.identity().ok() == Some(*id))
            && inputs
                .external_parameter_projections
                .iter()
                .all(|(id, p)| p.identity().ok() == Some(*id))
            && inputs
                .method_evidence
                .iter()
                .all(|(id, p)| p.identity().ok() == Some(*id))
            && inputs.callable_environments.iter().all(|(id, env)| {
                env.invocation_origin.is_none()
                    && env.invocation_inputs.is_empty()
                    && id.instance.is_none()
                    && id.generic_context
                        == crate::facts::CallableEnvironment::generic_identity(&env.generics)
            })
    }

    /// The checked projection for a slot-equivalent revision is already
    /// known. Move the same node and unit summaries used by local repairs
    /// into the prepared output. Rebind item and symbol keys to this HIR.
    pub fn prepared(
        self,
        hir: &etas_hir::HirRevision,
        types: &etas_types::TypeOutput,
        reachable: Option<&BTreeSet<HirItemId>>,
    ) -> Result<crate::EffectOutput, EffectPipelineError> {
        let mut output = crate::facts::EffectFactProjector::from_analysis(self.analysis);
        output.facts.suspension = self.suspension.expect("verified item projection");
        crate::facts::EffectFactProjector::index_items(hir, types, output, reachable)
    }

    pub fn has_prepared_facts(&self) -> bool {
        self.suspension.is_some()
    }

    fn graph(&self, units: &[EffectUnit]) -> Option<CallGraph<EffectUnit>> {
        let mut graph = CallGraph::new();
        for &unit in units {
            self.analysis.inputs.unit_effects.get(&unit)?;
            graph.add_unit(unit);
        }
        for &(caller, callee) in &self.edges {
            graph.add_call(caller, callee);
        }
        (graph.units().len() == units.len()).then_some(graph)
    }
}

impl EffectRoundSession {
    pub fn prepare_revision(
        &mut self,
        save: bool,
        prior: Option<(RevisionAnalysis, BTreeSet<HirItemId>)>,
    ) {
        self.save_revision = save;
        self.prior = prior;
    }
    pub fn transferred(&self) -> &BTreeSet<HirItemId> {
        &self.transferred
    }
    pub fn take_revision(&mut self) -> Option<RevisionAnalysis> {
        match self.saved.take()? {
            RevisionCapture::Native(revision) => Some(*revision),
            RevisionCapture::Encoded(..) => None,
        }
    }
    pub fn set_revision_encoder(&mut self, encoder: fn(&RevisionAnalysis) -> Option<Vec<u8>>) {
        self.revision_encoder = Some(encoder);
    }
    pub fn take_capture(&mut self) -> Option<RevisionCapture> {
        self.saved.take()
    }
}

// The key preserves non-local equations (including call sites, captures and
// witnesses). A component can still publish a different escaping row. Solve
// the changed component first. Notify readers only after comparing the full
// published summary, including exits, support and ordered request traces.
fn repair<'a>(
    input: &EffectAnalysisInput<'a>,
    units: &[EffectUnit],
    control: Option<&'a dyn etas_utils::PipelineExecutionControl>,
    session: &mut EffectRoundSession,
    mut old: RevisionAnalysis,
    mut dirty: BTreeSet<HirItemId>,
) -> Result<Option<ResultGraph>, EffectPipelineError> {
    let Some(graph) = old.graph(units) else {
        return Ok(None);
    };
    let previous = &mut old.analysis;
    let index = input.hir.index();
    let mut selected = BTreeSet::new();
    if !dirty.is_empty() {
        // A slice admits direct calls, including recursion. Dynamic call
        // sites, callbacks and handler frames can read peers' body facts
        // independently of the call graph and require the shared solver.
        let unsupported = index
            .expr_item
            .iter()
            .filter_map(|(id, &owner)| {
                matches!(
                    input.hir.exprs[id],
                    HirExpr::Reflect(_)
                        | HirExpr::Lambda { .. }
                        | HirExpr::Handle { .. }
                        | HirExpr::Handler { .. }
                        | HirExpr::Infer { .. }
                        | HirExpr::SpecMethodCall { .. }
                )
                .then_some(owner)
            })
            .collect::<BTreeSet<_>>();
        let parameters = previous
            .inputs
            .inferred_parameter_effects
            .keys()
            .copied()
            .collect::<BTreeSet<_>>();
        let dynamic_frames = previous
            .inputs
            .callable_environments
            .values()
            .filter(|frame| {
                frame.invocation_origin.is_some()
                    || !frame.invocation_inputs.is_empty()
                    || frame.parameters.values().any(|origins| !origins.is_empty())
            })
            .map(|f| f.owner)
            .collect::<BTreeSet<_>>();
        let eligible = |unit: EffectUnit| {
            let EffectUnit::Item(owner) = unit else {
                return false;
            };
            !old.barriers.contains(&owner)
                && !dynamic_frames.contains(&owner)
                && !unsupported.contains(&owner)
                && matches!(&input.hir.items[owner],HirItem::Flow(f) if f.type_params.is_empty() && !f.params.iter().any(|p|input.hir.parameter_defaults.contains_key(p) || parameters.contains(p)))
        };
        let mut pending: Vec<_> = units
            .iter()
            .copied()
            .filter(|u| u.owner().is_some_and(|i| dirty.contains(&i)))
            .collect();
        if pending.is_empty() {
            return Ok(None);
        }
        // A changed recursive equation restarts its entire SCC. Other
        // callees supply immutable summaries. In a diamond a later wave
        // can only revisit a component if one of its inputs actually moved.
        let component = previous
            .convergence
            .iter()
            .enumerate()
            .flat_map(|(i, c)| c.units.iter().map(move |&u| (u, i)))
            .collect::<std::collections::BTreeMap<_, _>>();
        let mut work = 0;
        while !pending.is_empty() {
            let mut active = BTreeSet::new();
            for unit in pending.drain(..) {
                let Some(&i) = component.get(&unit) else {
                    return Ok(None);
                };
                active.extend(previous.convergence[i].units.iter().copied());
            }
            work += active.len();
            if work > units.len()
                || active.len() >= units.len()
                || !active.iter().all(|&u| eligible(u))
            {
                return Ok(None);
            }
            selected.extend(active.iter().copied());
            dirty = active.iter().filter_map(|u| u.owner()).collect();
            let local = |id: &etas_hir::HirExprId| {
                index.expr_item.get(id).is_some_and(|i| dirty.contains(i))
            };
            let inputs = &previous.inputs;
            if units
                .iter()
                .any(|u| u.owner().is_some_and(|i| dirty.contains(&i)) && !eligible(*u))
                || inputs
                    .dynamic_call_sources
                    .keys()
                    .chain(inputs.source_call_arguments.keys())
                    .any(local)
                || inputs
                    .latent_realizations
                    .iter()
                    .any(|(expr, uses)| local(expr) || uses.iter().any(local))
            {
                return Ok(None);
            }
            let slice = active.iter().copied().collect::<Vec<_>>();
            let mut imports = std::collections::BTreeMap::new();
            for dependency in slice
                .iter()
                .flat_map(|&u| graph.iter_dependencies(u))
                .filter(|u| !active.contains(u))
            {
                let Some(summary) = previous.inputs.unit_effects.get(&dependency) else {
                    return Ok(None);
                };
                imports.insert(dependency, summary.clone());
            }
            let boundaries = imports.keys().copied().collect::<BTreeSet<_>>();
            session.revision_imports = imports;
            let (mut part, edges) =
                match run_effect_analysis(input.clone(), &slice, control, Some(session), false) {
                    Ok(result) => result,
                    Err(EffectPipelineError::Interrupted(e)) => {
                        return Err(EffectPipelineError::Interrupted(e));
                    }
                    Err(_) => return Ok(None),
                };
            session.retry = None;
            if !dirty.is_disjoint(&session.revision_barriers)
                || !part.diagnostics.is_empty()
                || !part.inputs.latent_realizations.is_empty()
                || !part.inputs.inferred_parameter_effects.is_empty()
                || !part.inputs.captured_callables.is_empty()
                || !part.inputs.callable_environments.iter().eq(previous
                    .inputs
                    .callable_environments
                    .iter()
                    .filter(|(_, env)| dirty.contains(&env.owner)))
                || !part.inputs.dynamic_call_sources.is_empty()
                || part
                    .inputs
                    .iteration_call_sources
                    .iter()
                    .any(|(key, v)| previous.inputs.iteration_call_sources.get(key) != Some(v))
                || previous
                    .inputs
                    .iteration_call_sources
                    .keys()
                    .any(|key| local(key) && !part.inputs.iteration_call_sources.contains_key(key))
                || !part.inputs.source_call_arguments.is_empty()
                || !part.inputs.unresolved_parameter_calls.is_empty()
                || edges
                    .units()
                    .into_iter()
                    .any(|u| !active.contains(&u) && !boundaries.contains(&u))
                || boundaries
                    .iter()
                    .any(|u| part.inputs.unit_effects.get(u) != previous.inputs.unit_effects.get(u))
            {
                return Ok(None);
            }
            for &unit in &slice {
                if !edges
                    .iter_dependencies(unit)
                    .eq(graph.iter_dependencies(unit))
                {
                    return Ok(None);
                }
                if previous.inputs.unit_effects.get(&unit) != part.inputs.unit_effects.get(&unit) {
                    pending.extend(graph.iter_dependents(unit).filter(|u| !active.contains(u)));
                }
            }
            part.convergence
                .retain(|c| c.units.iter().all(|u| active.contains(u)));
            part.inputs.unit_effects.retain(|u, _| active.contains(u));
            part.summaries.retain(|u, _| active.contains(u));
            let current = &mut previous.inputs;
            let patch = part.inputs;
            // Owners may lose an expression, statement fact or action.
            // Remove the entire old local domain before publishing its delta.
            macro_rules! replace {($($field:ident),*)=>{$(
                current.$field.retain(|id,_|!local(id));
                current.$field.extend(patch.$field);
            )*};}
            replace!(
                handled_body_requests,
                native_call_targets,
                contract_method_calls,
                metadata_call_targets,
                generic_effect_rows,
                expr_effects,
                handler_values,
                handle_applications,
                performed_actions,
                try_captures,
                latent_effects,
                std_callable_values,
                std_action_calls
            );
            current
                .stmt_effects
                .retain(|id, _| !index.stmt_item.get(id).is_some_and(|i| dirty.contains(i)));
            current.stmt_effects.extend(patch.stmt_effects);
            current.unit_effects.extend(patch.unit_effects);
            current.method_evidence.extend(patch.method_evidence);
            current.metadata_callables.extend(patch.metadata_callables);
            current
                .callable_references
                .extend(patch.callable_references);
            current
                .metadata_callable_graphs
                .extend(patch.metadata_callable_graphs);
            current
                .external_parameter_projections
                .extend(patch.external_parameter_projections);
            current
                .parameter_projections
                .extend(patch.parameter_projections);
            previous.summaries.extend(part.summaries);
            for new in part.convergence {
                let Some(&i) = new.units.first().and_then(|u| component.get(u)) else {
                    return Ok(None);
                };
                if new.units != previous.convergence[i].units {
                    return Ok(None);
                }
                previous.convergence[i] = new;
            }
        }
        dirty = selected.iter().filter_map(|u| u.owner()).collect();
    }
    crate::facts::effect_facts::bind_descriptor_graphs(
        &mut previous.inputs.external_descriptor_graphs,
        input.external_summaries,
        control,
    )?;
    session.revision_barriers = old.barriers;
    session.current.revision_transferred_owners = dirty.len();
    session.transferred = dirty;
    session.current.revision_replayed_units = units.len() - selected.len();
    session.current.reused_components += previous
        .convergence
        .iter()
        .filter(|c| c.units.iter().all(|u| !selected.contains(u)))
        .count();
    Ok(Some((old.analysis, graph)))
}

pub(super) fn solve<'a>(
    input: EffectAnalysisInput<'a>,
    units: &[EffectUnit],
    control: Option<&'a dyn etas_utils::PipelineExecutionControl>,
    mut session: Option<&mut EffectRoundSession>,
    capture_summaries: bool,
) -> Result<ResultGraph, EffectPipelineError> {
    let snapshots = input.source_snapshots.clone();
    let mut result = None;
    if let Some(session) = session.as_deref_mut()
        && let Some((old, dirty)) = session.prior.take()
    {
        if old.opaque_equations {
            snapshots.mark_opaque_equation();
        }
        snapshots
            .equation_types
            .lock()
            .unwrap()
            .extend(old.equation_types.iter().map(|(id, _)| *id));
        session.checking_slice = true;
        result = repair(&input, units, control, session, old, dirty)?;
        session.checking_slice = false;
        session.retry = None;
    }
    let mut solved = match result {
        Some(r) => r,
        None => run_effect_analysis(
            input,
            units,
            control,
            session.as_deref_mut(),
            capture_summaries,
        )?,
    };
    if let Some(session) = session
        && std::mem::take(&mut session.save_revision)
        && solved.0.diagnostics.is_empty()
    {
        let started = std::time::Instant::now();
        session.saved = RevisionAnalysis::capture(
            &snapshots,
            std::mem::take(&mut session.revision_barriers),
            &mut solved.0,
            &solved.1,
            session.revision_encoder,
        );
        session.current.revision_save_ns += started.elapsed().as_nanos() as u64;
    }
    Ok(solved)
}
