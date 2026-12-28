//! Worker-local storage for immutable expression, statement, and unit facts.
//! Rows are sorted sets already. Canonicalize only the backing storage, leaving
//! each row's open variable and every trace/exit/authority field intact.
use std::collections::HashSet;
use std::sync::{Arc, Weak};

use super::{EffectSet, EffectSummary};

#[derive(Default)]
pub(crate) struct SummarySnapshots {
    sets: HashSet<EffectSet>,
    rows: super::revision_codec::shared::Tables,
    // A run of expressions often observes exactly the same cumulative state.
    // Never retain growing prefixes or hash an entire ordered trace per node.
    latest: Weak<EffectSummary>,
}

impl SummarySnapshots {
    pub(crate) fn canonicalize_rows(&mut self, summary: &mut EffectSummary) {
        if let crate::RequestInstantiationSummary::Available {
            actions,
            parameters,
        } = &mut summary.handler_requests
        {
            if !actions.is_empty() {
                self.rows.intern(actions);
            }
            if !parameters.is_empty() {
                self.rows.intern(parameters);
            }
        }
        if summary.default_behavior.is_some() {
            self.rows.intern(&mut summary.default_behavior);
        }
        let mut canonicalize = |set: &mut EffectSet| {
            if !set.is_empty() {
                if let Some(shared) = self.sets.get(set) {
                    set.clone_from(shared);
                } else {
                    self.sets.insert(set.clone());
                }
            }
        };
        canonicalize(&mut summary.escaping_effects.effects);
        canonicalize(&mut summary.requested_actions.effects);
        canonicalize(&mut summary.default_actions.effects);
        canonicalize(&mut summary.handled_actions.effects);
        if let Some(defaults) = &mut summary.default_handler_effects {
            canonicalize(&mut defaults.direct.effects);
            for contribution in &mut defaults.handlers {
                canonicalize(&mut contribution.produced.effects);
            }
        }
    }

    pub(crate) fn snapshot(&mut self, summary: &EffectSummary) -> Arc<EffectSummary> {
        if let Some(shared) = self.latest.upgrade()
            && shared.as_ref() == summary
        {
            return shared;
        }
        let mut value = summary.clone();
        self.canonicalize_rows(&mut value);
        let shared = Arc::new(value);
        self.latest = Arc::downgrade(&shared);
        shared
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Effect, EffectTagId, EffectVarId};

    #[test]
    fn snapshots_share_equal_rows_and_consecutive_nonpure_facts() {
        let mut pool = SummarySnapshots::default();
        let row = || EffectSet::one(Effect::Tag(EffectTagId(2)));
        let mut summary = EffectSummary::local();
        summary.escaping_effects.effects = row();
        let first = pool.snapshot(&summary);
        summary.escaping_effects.effects = row();
        assert!(Arc::ptr_eq(&first, &pool.snapshot(&summary)));

        summary.escaping_effects.open = Some(EffectVarId(7));
        let second = pool.snapshot(&summary);
        assert_eq!(second.as_ref(), &summary);
        assert!(std::ptr::eq(
            first.escaping_effects.effects.iter().next().unwrap(),
            second.escaping_effects.effects.iter().next().unwrap()
        ));
    }
}
