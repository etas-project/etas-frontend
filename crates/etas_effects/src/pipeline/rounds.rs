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
    pub changed_facts: usize,
    pub invalidated_owners: usize,
    pub parallel_candidates: usize,
    pub parallel_rejected_cost: usize,
    pub parallel_rejected_dependency: usize,
    pub parallel_rejected_semantics: usize,
    pub parallel_waves: usize,
    pub trace_spec_units: usize,
    pub trace_spec_total_units: usize,
    pub revision_checked_owners: usize,
    pub revision_reused_owners: usize,
    pub descriptor_graphs_validated: usize,
    pub callable_index_builds: usize,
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
    pub(crate) retry: Option<crate::infer::analysis::retry::Retry>,
    pub(crate) pass_timings: Vec<EffectPipelinePassTiming>,
    pub(crate) current: EffectRound,
    rounds: Vec<EffectRound>,
    first_pass: usize,
}

impl EffectRoundSession {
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
