//! An SCC publishes the same immutable value to the solver and to callable
//! queries. Later waves and serial retries transfer handles, not payloads.
use crate::{EffectSummary, EffectUnit};
use etas_hir::HirItemId;
use etas_utils::{JoinSemiLattice, PartialOrder};
use std::collections::{HashMap, HashSet};
use std::{ops::Deref, sync::Arc};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct PublishedSummary(pub(super) Arc<EffectSummary>);

impl PublishedSummary {
    pub(crate) fn edit(&mut self) -> &mut EffectSummary {
        Arc::make_mut(&mut self.0)
    }

    pub(crate) fn into_owned(self, bytes: Option<&mut u64>) -> EffectSummary {
        Arc::try_unwrap(self.0).unwrap_or_else(|shared| Self::copy_for_output(&shared, bytes))
    }

    pub(crate) fn copy_for_output(
        source: &EffectSummary,
        bytes: Option<&mut u64>,
    ) -> EffectSummary {
        let copy = source.clone();
        if let Some(total) = bytes {
            // The visitor deduplicates shared traces, rows and graph nodes.
            let mut both = etas_core::memory::MemoryVisitor::default();
            both.enqueue(source);
            both.enqueue(&copy);
            let extra = both
                .finish()
                .estimated_bytes()
                .saturating_sub(etas_core::memory::MemoryFootprint::of(source).estimated_bytes());
            *total += std::mem::size_of::<EffectSummary>() as u64 + extra;
        }
        copy
    }
}

impl From<EffectSummary> for PublishedSummary {
    fn from(summary: EffectSummary) -> Self {
        Self(Arc::new(summary))
    }
}

impl Deref for PublishedSummary {
    type Target = EffectSummary;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl PartialOrder for PublishedSummary {
    fn less_equal(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0) || self.0.less_equal(&other.0)
    }
}

impl JoinSemiLattice for PublishedSummary {
    fn bottom() -> Self {
        Self(EffectSummary::shared_default().clone())
    }

    fn join_assign(&mut self, other: &Self) -> bool {
        if Arc::ptr_eq(&self.0, &other.0) {
            return false;
        }
        if self.0.as_ref() == EffectSummary::shared_default().as_ref() {
            if self == other {
                return false;
            }
            *self = other.clone();
            return true;
        }
        self.edit().join_assign(other)
    }
}

/// Last sweep's snapshots are needed only until each replacement SCC
/// publishes its closed summaries. Only changed owners cross that boundary.
#[derive(Default)]
pub(crate) struct SummaryChanges {
    pub(crate) previous: HashMap<EffectUnit, PublishedSummary>,
    changed: HashSet<HirItemId>,
}

impl SummaryChanges {
    pub(super) fn published(&mut self, unit: EffectUnit, summary: &PublishedSummary) {
        if let Some(old) = self.previous.remove(&unit)
            && old != *summary
        {
            self.changed.extend(unit.owner());
        }
    }

    pub(crate) fn finish(
        mut self,
        current: &HashMap<EffectUnit, PublishedSummary>,
    ) -> HashSet<HirItemId> {
        // A removed unit has no replacement component. Its disappearance
        // is an observable change too.
        for (unit, old) in self.previous {
            if current.get(&unit) != Some(&old) {
                self.changed.extend(unit.owner());
            }
        }
        self.changed
    }
}
