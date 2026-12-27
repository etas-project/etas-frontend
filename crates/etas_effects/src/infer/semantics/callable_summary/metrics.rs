//! Query counts span all transfer sweeps and final descriptor materialization.
//! The diagnostic span is intentionally absent from target cardinality.
use super::{CallableSummaryMode, LatentSource};
use crate::pipeline::EffectRound;
use std::collections::HashSet;

#[derive(Clone, Copy)]
pub(in crate::infer::semantics) enum CacheClear {
    Unit,
    Loop,
    Component,
    Environment,
    Projection,
    Materialize,
    Sweep,
}

#[derive(Default)]
pub(crate) struct Metrics {
    pub(crate) enabled: bool,
    queries: usize,
    pub(super) hits: usize,
    targets: HashSet<(LatentSource, CallableSummaryMode)>,
    clears: [usize; 7],
    metadata: HashSet<(crate::MetadataCallableSource, CallableSummaryMode)>,
    specializations: usize,
    repeated: usize,
    specialize_ns: u64,
    repeat_ns: u64,
    pub(in crate::infer::semantics) method_hits: usize,
}

impl Metrics {
    pub(super) fn query(&mut self, source: LatentSource, mode: CallableSummaryMode) {
        self.queries += 1;
        if self.enabled {
            self.targets.insert((source, mode));
        }
    }

    pub(super) fn clear(&mut self, reason: CacheClear) {
        self.clears[reason as usize] += 1;
    }

    pub(in crate::infer::semantics) fn specialize(
        &mut self,
        source: crate::MetadataCallableSource,
        mode: CallableSummaryMode,
        nanos: u64,
    ) {
        self.specializations += 1;
        self.specialize_ns += nanos;
        if self.enabled && !self.metadata.insert((source, mode)) {
            self.repeated += 1;
            self.repeat_ns += nanos;
        }
    }

    pub(crate) fn merge(&mut self, worker: Self) {
        self.queries += worker.queries;
        self.hits += worker.hits;
        self.targets.extend(worker.targets);
        for (total, incoming) in self.clears.iter_mut().zip(worker.clears) {
            *total += incoming;
        }
        self.metadata.extend(worker.metadata);
        self.specializations += worker.specializations;
        self.repeated += worker.repeated;
        self.specialize_ns += worker.specialize_ns;
        self.repeat_ns += worker.repeat_ns;
        self.method_hits += worker.method_hits;
    }

    pub(crate) fn publish(&self, round: &mut EffectRound) {
        round.callable_queries += self.queries;
        round.callable_cache_hits += self.hits;
        round.callable_unique_targets += self.targets.len();
        round.callable_clears_unit += self.clears[CacheClear::Unit as usize];
        round.callable_clears_loop += self.clears[CacheClear::Loop as usize];
        round.callable_clears_component += self.clears[CacheClear::Component as usize];
        round.callable_clears_environment += self.clears[CacheClear::Environment as usize];
        round.callable_clears_projection += self.clears[CacheClear::Projection as usize];
        round.callable_clears_materialize += self.clears[CacheClear::Materialize as usize];
        round.callable_clears_sweep += self.clears[CacheClear::Sweep as usize];
        round.metadata_specializations += self.specializations;
        round.metadata_repeat_specializations += self.repeated;
        round.metadata_specialize_ns += self.specialize_ns;
        round.metadata_repeat_specialize_ns += self.repeat_ns;
        round.method_core_hits += self.method_hits;
    }
}
