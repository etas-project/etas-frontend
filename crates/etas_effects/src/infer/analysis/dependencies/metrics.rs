use super::{EffectDelta, InputFact, RoundDependencies};
use crate::pipeline::{EffectRound, OwnerInvalidation};
use etas_hir::{HirItemId, HirRevision};
use std::collections::{BTreeSet, HashMap, HashSet};

pub(in crate::infer::analysis) type Causes = HashMap<HirItemId, BTreeSet<&'static str>>;

impl InputFact {
    pub(super) fn kind(&self) -> &'static str {
        match self {
            Self::Owner(_) => "summary",
            Self::BodyFacts(_) => "body",
            Self::Capture(_) => "capture",
            Self::Parameter(_) => "parameter",
            Self::Global(_) => "global",
            Self::GlobalProjections(_) => "global_projection",
            Self::Value(_) => "value",
            Self::ValueProjections(_) => "value_projection",
            Self::HeapArgument(_) => "heap_argument",
            Self::HeapState(_) => "heap_state",
            Self::Projection(_) => "projection",
            Self::ExternalProjection(_) => "external_projection",
            Self::MissingExternalProjection(_) => "missing_projection",
            Self::CallInput(_) => "call_input",
            Self::MethodEvidence => "method_evidence",
            Self::CallbackGraph(_) => "callback_graph",
        }
    }
}

impl RoundDependencies {
    pub(in crate::infer::analysis) fn record_invalidations(
        &self,
        round: &mut EffectRound,
        dirty: &HashSet<HirItemId>,
        mut causes: Causes,
        diagnostics: bool,
    ) {
        let reads = self.reads.borrow();
        let mut frames = HashMap::<HirItemId, usize>::new();
        for &owner in self
            .frame_readers
            .borrow()
            .values()
            .flat_map(super::Readers::iter)
        {
            *frames.entry(owner).or_default() += 1;
        }
        let start = round.invalidations.len();
        for owner in dirty {
            let mut row = OwnerInvalidation {
                owner: owner.0,
                sweep: round.sweeps + 1,
                causes: causes.remove(owner).unwrap_or_default(),
                ..Default::default()
            };
            if diagnostics {
                row.causes.insert("diagnostic");
            }
            if row.causes.is_empty() {
                row.causes.insert("peer");
            }
            for fact in reads.get(owner).into_iter().flatten() {
                *row.reads.entry(fact.kind()).or_default() += 1;
            }
            if let Some(&count) = frames.get(owner) {
                row.reads.insert("frame", count);
            }
            round.invalidations.push(row);
        }
        round.invalidations[start..].sort_unstable_by_key(|row| row.owner);
    }
}

impl EffectDelta {
    pub(in crate::infer::analysis) fn record_outcomes(
        &self,
        hir: &HirRevision,
        round: &mut EffectRound,
    ) {
        if round.invalidations.is_empty() {
            return;
        }
        let origins = self
            .facts
            .iter()
            .filter_map(|fact| match fact {
                InputFact::Value(expr) | InputFact::ValueProjections(expr) => {
                    hir.index().expr_item.get(expr)
                }
                _ => None,
            })
            .collect::<HashSet<_>>();
        for row in round
            .invalidations
            .iter_mut()
            .rev()
            .take_while(|row| row.sweep == round.sweeps)
        {
            let owner = HirItemId(row.owner);
            row.summary_changed = self.summaries.contains(&owner);
            row.origins_changed = origins.contains(&owner);
            row.topology_changed = self.topology.contains(&owner);
        }
    }
}
