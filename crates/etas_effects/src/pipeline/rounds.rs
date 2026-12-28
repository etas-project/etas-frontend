mod task_rows;

use std::time::Instant;

use etas_types::pipeline::finalize::task_rows::TaskRowChanges;

use super::{EffectPipelineArtifacts, EffectPipelinePassTiming};

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, etas_core::RetainedSize)]
pub enum RoundReason {
    MaterializeTypes,
    RefineTasks,
    #[default]
    Converged,
}

/// One owner scheduled for another transfer, grouped by the sweep that
/// rechecks it. Reads and causes refer to the preceding sweep.
#[derive(Clone, Debug, Default, etas_core::RetainedSize)]
pub struct OwnerInvalidation {
    pub owner: u32,
    pub sweep: usize,
    pub reads: std::collections::BTreeMap<&'static str, usize>,
    pub causes: std::collections::BTreeSet<&'static str>,
    pub summary_changed: bool,
    pub origins_changed: bool,
    pub topology_changed: bool,
}

#[derive(Clone, Debug, Default, etas_core::RetainedSize)]
pub struct EffectRound {
    pub number: usize,
    pub reason: RoundReason,
    pub elapsed_ns: u64,
    pub run_once_ns: u64,
    pub refine_ns: u64,
    pub types_before: usize,
    pub types_after: usize,
    pub changed_expressions: usize,
    pub changed_locals: usize,
    pub changed_bindings: usize,
    pub changed_signatures: usize,
    pub affected_units: usize,
    pub solved_components: usize,
    /// All reuses, including sweeps within this round.
    pub reused_components: usize,
    /// Previously verified components skipped in the first sweep of a retry.
    pub reused_from_previous_round: usize,
    pub parallel_components: usize,
    /// Largest SCC observed during a solve, in units.
    pub max_component_units: usize,
    /// Largest ready wave (all worker batches), in units.
    pub peak_wave_units: usize,
    /// Maximum number of immutable dependencies imported by one wave.
    pub peak_wave_imports: usize,
    /// Dependencies shared with worker batches across this round.
    pub shared_imports: usize,
    /// Additional summary bytes for held retry/capture outputs, excluding shared graphs.
    pub summary_duplicate_bytes: u64,
    pub changed_facts: usize,
    pub invalidated_owners: usize,
    pub invalidations: Vec<OwnerInvalidation>,
    pub parallel_candidates: usize,
    pub parallel_rejected_cost: usize,
    pub parallel_rejected_dependency: usize,
    pub parallel_rejected_semantics: usize,
    pub parallel_waves: usize,
    /// Eligible SCCs still waiting at the first serial ready batch.
    pub parallel_pending_after_narrow: usize,
    /// Isolated transfers attempted, including serial ready batches.
    pub parallel_attempted: usize,
    /// Attempted transfers rejected at validation or publication.
    pub parallel_rejected_isolation: usize,
    pub serial_ready_components: usize,
    pub trace_spec_units: usize,
    pub trace_spec_total_units: usize,
    pub revision_transferred_owners: usize,
    pub revision_replayed_units: usize,
    pub revision_equivalent_owners: usize,
    pub revision_shared_facts: usize,
    pub revision_checked_owners: usize,
    pub revision_reused_owners: usize,
    pub descriptor_graphs_validated: usize,
    pub callable_index_builds: usize,
    pub callable_queries: usize,
    pub callable_unique_targets: usize,
    pub callable_cache_hits: usize,
    pub callable_clears_unit: usize,
    pub callable_clears_loop: usize,
    pub callable_clears_component: usize,
    pub callable_clears_environment: usize,
    pub callable_clears_projection: usize,
    pub callable_clears_materialize: usize,
    pub callable_clears_sweep: usize,
    pub metadata_specializations: usize,
    pub metadata_repeat_specializations: usize,
    pub method_core_hits: usize,
    pub method_core_entries: usize,
    pub metadata_specialize_ns: u64,
    pub metadata_repeat_specialize_ns: u64,
    pub discovery_ns: u64,
    pub parallel_solve_ns: u64,
    pub serial_solve_ns: u64,
    pub delta_ns: u64,
    pub materialize_ns: u64,
    pub indexes_ns: u64,
    pub standard_methods_ns: u64,
    pub external_metadata_ns: u64,
    pub revision_match_ns: u64,
    pub revision_save_ns: u64,
    pub sweeps: usize,
    pub read_source_identity: bool,
    pub reused_provenance: bool,
}

/// State is bounded by one prepared pass invocation. A retry may replace
/// checked task facts, but HIR, declarations, imports and roots stay fixed.
#[derive(Default)]
pub struct EffectRoundSession {
    task_rows: task_rows::EarlyRefinement,
    pub(crate) profile_queries: bool,
    pub(super) prior: Option<(
        super::RevisionAnalysis,
        std::collections::BTreeSet<etas_hir::HirItemId>,
    )>,
    pub(super) saved: Option<super::RevisionCapture>,
    pub(super) revision_encoder: Option<fn(&super::RevisionAnalysis) -> Option<Vec<u8>>>,
    pub(crate) save_revision: bool,
    pub(crate) revision_barriers: std::collections::BTreeSet<etas_hir::HirItemId>,
    pub(crate) checking_slice: bool,
    pub(crate) revision_imports:
        std::collections::BTreeMap<crate::EffectUnit, crate::EffectSummary>,
    pub(super) transferred: std::collections::BTreeSet<etas_hir::HirItemId>,
    pub(crate) retry: Option<crate::infer::analysis::retry::Retry>,
    pub(crate) pass_timings: Vec<EffectPipelinePassTiming>,
    pub(crate) current: EffectRound,
    rounds: Vec<EffectRound>,
    first_pass: usize,
}

impl EffectRoundSession {
    /// Enable per-owner attribution and query cardinality only for profiling.
    pub fn set_query_profiling(&mut self, enabled: bool) {
        self.profile_queries = enabled;
    }

    pub fn metrics(&mut self) -> &mut EffectRound {
        &mut self.current
    }

    pub fn finish_round(
        &mut self,
        start: Instant,
        run_once_ns: u64,
        refine_ns: u64,
        types: (usize, usize),
        changes: Option<&TaskRowChanges>,
    ) {
        let round = &mut self.current;
        round.number = self.rounds.len() + 1;
        round.run_once_ns = run_once_ns;
        round.refine_ns = refine_ns;
        (round.types_before, round.types_after) = types;
        let reason = match changes {
            None => {
                round.reason = RoundReason::MaterializeTypes;
                "materialize_types"
            }
            Some(changes) if !changes.is_empty() => {
                round.reason = RoundReason::RefineTasks;
                round.changed_expressions = changes.expressions.len();
                round.changed_locals = changes.locals.len();
                round.changed_bindings = changes.bindings.len();
                round.changed_signatures = changes.signatures.len();
                "refine_tasks"
            }
            Some(_) => "converged",
        };
        if round.reason != RoundReason::Converged {
            if changes.is_some_and(|delta| delta.payload_abi_changed) {
                self.retry = None;
            }
            if let Some(retry) = &mut self.retry {
                round.affected_units = retry.invalidate(changes);
            }
        } else {
            self.retry = None;
            round.affected_units = 0;
        }
        round.elapsed_ns = start.elapsed().as_nanos() as u64;
        let stage_ns: u64 = self.pass_timings[self.first_pass..]
            .iter()
            .map(|stage| stage.duration_ns)
            .sum();
        // The driver lays out pass spans consecutively. Record the uncovered
        // work only, so the enclosing round never counts nested passes twice.
        if changes.is_some() {
            self.pass_timings.push(EffectPipelinePassTiming {
                pass: "effects.task_rows.refine".into(),
                duration_ns: refine_ns,
            });
        }
        self.pass_timings.push(EffectPipelinePassTiming {
            pass: format!("effects.round.{}.{reason}.overhead", round.number),
            duration_ns: round.elapsed_ns.saturating_sub(stage_ns + refine_ns),
        });
        self.first_pass = self.pass_timings.len();
        self.rounds.push(std::mem::take(round));
    }

    pub fn publish(self, artifacts: &mut EffectPipelineArtifacts) {
        artifacts.rounds = self.rounds;
        artifacts.pass_timings = self.pass_timings;
    }
}

/// Limit independent effect components for this check. Nested checks may
/// narrow the request quota and reuse the same pool.
pub fn with_effect_workers<R>(jobs: usize, check: impl FnOnce() -> R) -> R {
    etas_utils::CompilerExecutor::for_request(jobs).scope(check)
}
