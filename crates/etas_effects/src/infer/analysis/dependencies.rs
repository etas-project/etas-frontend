//! Inputs actually consulted by each item's effect transfers. The scheduling
//! unit includes its handler arms, parameter defaults and anonymous flows,
//! which share expression facts and lexical captures.
mod metrics;
pub(super) use metrics::Causes;

use super::{EffectAnalysisInput, delta::EffectDelta};
use crate::{EffectUnit, facts::CallableEnvironmentId};
use etas_hir::{HirExprId, HirItemId, SymbolId};
use etas_hir_analysis::interprocedural::CallGraph;
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub(crate) enum InputFact {
    Owner(HirItemId),
    BodyFacts(HirItemId),
    Capture(EffectUnit),
    Parameter(SymbolId),
    Global(SymbolId),
    GlobalProjections(SymbolId),
    Value(HirExprId),
    ValueProjections(HirExprId),
    HeapArgument(SymbolId),
    HeapState(etas_types::TypeId),
    Projection(etas_code::CodeFingerprint),
    ExternalProjection(etas_code::CodeFingerprint),
    MissingExternalProjection(etas_code::CodeFingerprint),
    CallInput(u32),
    MethodEvidence,
}

/// A local origin usually has a single reader. Avoid allocating a separate
/// hash table for every expression on the serial merge path.
#[derive(Default)]
struct Readers {
    first: Option<HirItemId>,
    others: Option<Box<HashSet<HirItemId>>>,
}

impl Readers {
    fn insert(&mut self, item: HirItemId) -> bool {
        if self.first == Some(item) {
            return false;
        }
        if self.first.is_none() {
            self.first = Some(item);
            return true;
        }
        self.others.get_or_insert_default().insert(item)
    }

    fn remove(&mut self, item: &HirItemId) {
        if self.first.as_ref() == Some(item) {
            self.first = self
                .others
                .as_ref()
                .and_then(|set| set.iter().next().copied());
            if let Some(next) = self.first {
                self.others.as_mut().unwrap().remove(&next);
            }
        } else if let Some(others) = &mut self.others {
            others.remove(item);
        }
    }

    fn iter(&self) -> impl Iterator<Item = &HirItemId> {
        self.first
            .iter()
            .chain(self.others.iter().flat_map(|set| set.iter()))
    }
}

#[derive(Default)]
pub(crate) struct RoundDependencies {
    /// A fresh outer solve must reproduce contributions to shared input
    /// equations (including writers seen only in a provisional sweep).
    producers: RefCell<HashSet<HirItemId>>,
    current: Option<HirItemId>,
    nested: HashMap<HirItemId, HashSet<EffectUnit>>,
    /// Environments are published during a sweep. Only a reader which saw an
    /// earlier version needs another transfer when a writer refines the frame.
    frame_readers: RefCell<HashMap<CallableEnvironmentId, HashSet<HirItemId>>>,
    changed_frames: RefCell<HashSet<HirItemId>>,
    /// Reverse edges drive invalidation. The forward list only records
    /// unique edges so an owner can unlink its old reads on re-analysis.
    readers: RefCell<HashMap<InputFact, Readers>>,
    reads: RefCell<HashMap<HirItemId, Vec<InputFact>>>,
    recipes: RefCell<HashSet<u32>>,
    /// A diagnostic may be anchored in a callee even though it was emitted
    /// when applying that callee at this caller. Revisit its actual producer.
    revisit: RefCell<HashSet<(HirItemId, &'static str)>>,
    message_counts: (usize, usize, usize),
}

impl RoundDependencies {
    pub(crate) fn select_unit(&mut self, unit: EffectUnit) {
        if !matches!(unit, EffectUnit::Item(_))
            && let Some(owner) = unit.owner()
        {
            self.nested.entry(owner).or_default().insert(unit);
        }
    }

    pub(crate) fn read(&self, fact: InputFact) {
        if let Some(item) = self.current {
            self.record(item, fact);
        }
    }

    fn record(&self, item: HirItemId, fact: InputFact) {
        if matches!(fact, InputFact::Owner(owner) | InputFact::BodyFacts(owner) if owner == item) {
            return;
        }
        if self
            .readers
            .borrow_mut()
            .entry(fact)
            .or_default()
            .insert(item)
        {
            self.reads.borrow_mut().entry(item).or_default().push(fact);
            if let InputFact::CallInput(id) = fact {
                self.recipes.borrow_mut().insert(id);
            }
        }
    }

    pub(crate) fn independent(
        &self,
        hir: &etas_hir::HirRevision,
        owners: &HashSet<HirItemId>,
        imported: &HashSet<HirItemId>,
    ) -> bool {
        self.producers.borrow().is_empty()
            && self.frame_readers.borrow().is_empty()
            && self.revisit.borrow().is_empty()
            && self.readers.borrow().keys().all(|read| match read {
                InputFact::Owner(owner) => owners.contains(owner) || imported.contains(owner),
                InputFact::BodyFacts(owner) => owners.contains(owner),
                InputFact::Value(expr) | InputFact::ValueProjections(expr) => hir
                    .index()
                    .expr_item
                    .get(expr)
                    .is_some_and(|item| owners.contains(item)),
                InputFact::Parameter(symbol)
                | InputFact::Global(symbol)
                | InputFact::GlobalProjections(symbol) => {
                    match hir.symbols.get(*symbol).map(|s| &s.def) {
                        // Resolving a direct callable path probes globals
                        // before falling back to its immutable declaration.
                        Some(etas_hir::SymbolDef::Item { item })
                            if matches!(hir.items[*item], etas_hir::HirItem::Flow(_)) =>
                        {
                            owners.contains(item) || imported.contains(item)
                        }
                        Some(etas_hir::SymbolDef::Param { owner, .. }) => owners.contains(owner),
                        Some(etas_hir::SymbolDef::Local { binding, .. }) => hir
                            .index()
                            .stmt_item
                            .get(binding)
                            .is_some_and(|item| owners.contains(item)),
                        _ => false,
                    }
                }
                InputFact::HeapArgument(_) => true,
                _ => false,
            })
    }

    pub(crate) fn merge_reads(&mut self, worker: Self) {
        let incoming = worker.readers.into_inner();
        let readers = self.readers.get_mut();
        if readers.is_empty() {
            *readers = incoming;
        } else {
            readers.reserve(incoming.len());
            for (fact, owners) in incoming {
                readers
                    .entry(fact)
                    .and_modify(|existing| {
                        for &owner in owners.iter() {
                            existing.insert(owner);
                        }
                    })
                    .or_insert(owners);
            }
        }
        for (owner, mut facts) in worker.reads.into_inner() {
            let reads = self.reads.get_mut().entry(owner).or_default();
            if reads.is_empty() {
                *reads = facts;
            } else {
                // Discovery may already have recorded a subset of the reads.
                facts.retain(|fact| !reads.contains(fact));
                reads.extend(facts);
            }
        }
        self.recipes.get_mut().extend(worker.recipes.into_inner());
    }

    pub(crate) fn produces_input(&self) {
        if let Some(owner) = self.current {
            self.producers.borrow_mut().insert(owner);
        }
    }

    pub(crate) fn read_frame(&self, id: CallableEnvironmentId) {
        if let Some(owner) = self.current {
            self.frame_readers
                .borrow_mut()
                .entry(id)
                .or_default()
                .insert(owner);
        }
    }

    pub(crate) fn wrote_frame(&self, id: CallableEnvironmentId) {
        self.produces_input();
        if let Some(readers) = self.frame_readers.borrow_mut().remove(&id) {
            self.changed_frames.borrow_mut().extend(readers);
        }
        self.read_frame(id);
    }

    pub(crate) fn reader(&self) -> Option<HirItemId> {
        self.current
    }

    pub(crate) fn revisit_current(&self, reason: &'static str) {
        if let Some(item) = self.current {
            self.revisit.borrow_mut().insert((item, reason));
        }
    }

    pub(crate) fn select(&mut self, item: Option<HirItemId>, counts: (usize, usize, usize)) {
        if counts != self.message_counts {
            if counts.0 != self.message_counts.0 || counts.1 != self.message_counts.1 {
                self.revisit_current("diagnostic");
            }
            if counts.2 != self.message_counts.2 {
                self.revisit_current("requested_type");
            }
            self.message_counts = counts;
        }
        self.current = item;
    }

    pub(super) fn invalidated(
        &self,
        mut delta: EffectDelta,
        new: &EffectAnalysisInput<'_>,
        graph: &CallGraph<EffectUnit>,
        previous_dirty: &HashSet<HirItemId>,
        components: &[etas_hir_analysis::interprocedural::ComponentConvergence<EffectUnit>],
        mut causes: Option<&mut Causes>,
    ) -> (HashSet<HirItemId>, bool) {
        let readers = self.readers.borrow();
        let readers_of = |fact| {
            readers
                .get(&fact)
                .into_iter()
                .flat_map(Readers::iter)
                .copied()
        };
        let mut dirty = HashSet::new();
        let mut invalidate = |owner, reason| {
            dirty.insert(owner);
            if let Some(log) = causes.as_deref_mut() {
                log.entry(owner).or_default().insert(reason);
            }
        };
        for &(owner, reason) in self.revisit.borrow().iter() {
            invalidate(owner, reason);
        }
        for &owner in self.changed_frames.borrow().iter() {
            invalidate(owner, "frame");
        }
        for &fact in &delta.facts {
            for owner in readers_of(fact) {
                invalidate(owner, fact.kind());
            }
            if let InputFact::Capture(unit) = fact
                && let Some(captures) = new.captured_values.get(&unit)
            {
                if let Some(owner) = unit.owner() {
                    invalidate(owner, "capture");
                }
                // Only a newly captured callable can change the graph.
                if captures.values.values().flatten().any(|source| {
                    source
                        .captured_call_target()
                        .is_some_and(|target| !graph.has_call(unit, target))
                }) {
                    delta.topology.extend(unit.owner());
                }
            }
        }
        // A sweep-local recipe ID is reusable only if a retained projection
        // restores the recipe on the next sweep.
        if !self.recipes.borrow().is_empty() {
            let retained = new
                .parameter_projections
                .values()
                .flat_map(|p| p.call_inputs.keys().copied())
                .collect::<HashSet<_>>();
            for &id in self.recipes.borrow().difference(&retained) {
                for owner in readers_of(InputFact::CallInput(id)) {
                    invalidate(owner, "recipe");
                }
            }
        }
        let mut pending_summaries = false;
        if !delta.summaries.is_empty() || !delta.topology.is_empty() {
            let callers = |item| {
                std::iter::once(EffectUnit::Item(item))
                    .chain(self.nested.get(&item).into_iter().flatten().copied())
                    .flat_map(|unit| graph.iter_dependents(unit))
                    .filter_map(EffectUnit::owner)
                    .chain(readers_of(InputFact::Owner(item)))
            };
            for owner in delta.summaries {
                for caller in callers(owner) {
                    if !previous_dirty.contains(&caller) {
                        pending_summaries = true;
                        invalidate(caller, "summary");
                    }
                }
            }
            // Newly discovered dispatch edges may merge formerly disjoint SCCs.
            let mut pending: Vec<_> = delta.topology.iter().copied().collect();
            while let Some(item) = pending.pop() {
                for caller in callers(item).chain(readers_of(InputFact::BodyFacts(item))) {
                    if delta.topology.insert(caller) {
                        pending.push(caller);
                    }
                }
            }
            for owner in delta.topology {
                invalidate(owner, "topology");
            }
        }
        if !dirty.is_empty() {
            self.close_dependencies(&mut dirty, components, HashMap::new());
        }
        (dirty, pending_summaries)
    }

    pub(crate) fn add_shared_inputs(&self, dirty: &mut HashSet<HirItemId>) {
        dirty.extend(self.producers.borrow().iter().copied());
        dirty.extend(self.frame_readers.borrow().values().flatten().copied());
    }

    pub(crate) fn include_peers(
        &self,
        hir: &etas_hir::HirRevision,
        dirty: &mut HashSet<HirItemId>,
        components: &[etas_hir_analysis::interprocedural::ComponentConvergence<EffectUnit>],
    ) {
        let mut peers = HashMap::<HirItemId, Vec<HirItemId>>::new();
        for (&item, reads) in self.reads.borrow().iter() {
            for read in reads {
                match read {
                    // Retained value origins are keyed by producing expression.
                    // Removing an old origin must also invalidate its consumers,
                    // even if the new transfer produces no value at this site.
                    InputFact::Value(expr) | InputFact::ValueProjections(expr) => {
                        if let Some(&owner) = hir.index().expr_item.get(expr) {
                            if owner != item {
                                peers.entry(owner).or_default().push(item);
                            }
                        } else {
                            dirty.insert(item);
                        }
                    }
                    _ => {}
                }
            }
        }
        self.close_dependencies(dirty, components, peers);
    }

    fn close_dependencies(
        &self,
        dirty: &mut HashSet<HirItemId>,
        components: &[etas_hir_analysis::interprocedural::ComponentConvergence<EffectUnit>],
        mut peers: HashMap<HirItemId, Vec<HirItemId>>,
    ) {
        // Lexically grouped units can belong to several recursive components.
        for component in components.iter().filter(|c| c.units.len() > 1) {
            let owners: Vec<_> = component.units.iter().filter_map(|u| u.owner()).collect();
            if let Some(first) = owners.first() {
                for owner in &owners[1..] {
                    peers.entry(*first).or_default().push(*owner);
                    peers.entry(*owner).or_default().push(*first);
                }
            }
        }
        let mut pending: Vec<_> = dirty.iter().copied().collect();
        let reads = self.reads.borrow();
        let readers = self.readers.borrow();
        while let Some(owner) = pending.pop() {
            // Body facts are visible within a sweep. Both their producers
            // and consumers have to restart when either side is invalidated.
            let sources = reads.get(&owner).into_iter().flatten().filter_map(|fact| {
                if let InputFact::BodyFacts(source) = fact {
                    Some(source)
                } else {
                    None
                }
            });
            let consumers = readers
                .get(&InputFact::BodyFacts(owner))
                .into_iter()
                .flat_map(Readers::iter);
            for &peer in peers
                .get(&owner)
                .into_iter()
                .flatten()
                .chain(sources)
                .chain(consumers)
            {
                if dirty.insert(peer) {
                    pending.push(peer);
                }
            }
        }
    }

    pub(crate) fn retain(&mut self, dirty: &HashSet<HirItemId>) {
        for item in dirty {
            for fact in self.reads.get_mut().remove(item).into_iter().flatten() {
                let readers = self.readers.get_mut();
                let owners = readers.get_mut(&fact).unwrap();
                owners.remove(item);
                if owners.first.is_none() {
                    readers.remove(&fact);
                    if let InputFact::CallInput(id) = fact {
                        self.recipes.get_mut().remove(&id);
                    }
                }
            }
        }
        self.frame_readers.get_mut().retain(|_, readers| {
            readers.retain(|owner| !dirty.contains(owner));
            !readers.is_empty()
        });
        self.changed_frames.get_mut().clear();
        self.revisit.get_mut().clear();
        self.message_counts = (0, 0, 0);
        self.current = None;
    }
}

impl RoundDependencies {
    /// Cross-revision slices replay direct summary edges, but never mutable
    /// equations or a dependency on another owner's intermediate body facts.
    pub(crate) fn revision_barriers(
        &self,
        input: &EffectAnalysisInput<'_>,
        graph: &CallGraph<EffectUnit>,
    ) -> std::collections::BTreeSet<HirItemId> {
        let hir = input.hir;
        let mut shared = HashSet::new();
        // Lexical frames with no value inputs can be re-generated by
        // a slice. The publisher requires exact equality of every such
        // frame, including the complete set for the affected owners.
        for (&reader, reads) in self.reads.borrow().iter() {
            for read in reads {
                // Slices import unit summaries only. A callable stored in a
                // top-level binding, or reached through shared state, also
                // needs the converged value equations. Ignore empty argument
                // probes made by ordinary calls without shared fields.
                let external_value = match *read {
                    InputFact::Global(symbol) | InputFact::GlobalProjections(symbol) => {
                        let source = hir.canonical_source_symbol(symbol).unwrap_or(symbol);
                        matches!(
                            hir.symbols.get(source).map(|s| &s.def),
                            Some(etas_hir::SymbolDef::TopLevelLet { .. })
                        ) || input.global_values.symbols.contains_key(&symbol)
                            || input
                                .global_values
                                .symbol_projections
                                .range((symbol, Vec::new())..)
                                .next()
                                .is_some_and(|((id, _), _)| *id == symbol)
                    }
                    InputFact::Parameter(symbol) => input.parameter_effects.contains_key(&symbol),
                    InputFact::HeapState(_) => true,
                    InputFact::HeapArgument(symbol) => {
                        input.call_results.heap_arguments.contains_key(&symbol)
                    }
                    _ => false,
                };
                if external_value {
                    shared.insert(reader);
                    continue;
                }
                let peer = match *read {
                    InputFact::BodyFacts(owner) => Some(owner),
                    InputFact::Capture(unit) => unit.owner(),
                    InputFact::Value(expr) | InputFact::ValueProjections(expr) => {
                        hir.index().expr_item.get(&expr).copied()
                    }
                    InputFact::Owner(owner)
                        if !graph.has_call(EffectUnit::Item(reader), EffectUnit::Item(owner)) =>
                    {
                        Some(owner)
                    }
                    _ => None,
                };
                if let Some(owner) = peer
                    && owner != reader
                {
                    shared.extend([owner, reader]);
                }
            }
        }
        shared.into_iter().collect()
    }
}
