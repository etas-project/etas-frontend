//! Inputs actually consulted by each item's effect transfers. The scheduling
//! unit includes its handler arms, parameter defaults and anonymous flows,
//! which share expression facts and lexical captures.
mod metrics;
pub(super) use metrics::Causes;

use super::{EffectAnalysisInput, delta::EffectDelta};
use crate::{EffectUnit, facts::CallableEnvironmentId};
use etas_hir::{HirExprId, HirItemId, SymbolId};
use etas_hir_analysis::interprocedural::CallGraph;
use rustc_hash::FxHashMap;
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

// Owner and expression edges dominate the two directions of this graph.
// Keep the less frequent descriptor identities out of every scalar edge.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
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
    Projection(std::sync::Arc<etas_code::CodeFingerprint>),
    ExternalProjection(std::sync::Arc<etas_code::CodeFingerprint>),
    MissingExternalProjection(std::sync::Arc<etas_code::CodeFingerprint>),
    CallInput(u32),
    MethodEvidence,
    CallbackGraph(std::sync::Arc<etas_code::CodeFingerprint>),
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
    frame_readers: RefCell<FxHashMap<CallableEnvironmentId, Readers>>,
    changed_frames: RefCell<HashSet<HirItemId>>,
    /// Reverse edges drive invalidation. The forward list only records
    /// unique edges so an owner can unlink its old reads on re-analysis.
    readers: RefCell<FxHashMap<InputFact, Readers>>,
    reads: RefCell<FxHashMap<HirItemId, Vec<InputFact>>>,
    changed_recipes: RefCell<HashSet<HirItemId>>,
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
            .entry(fact.clone())
            .or_default()
            .insert(item)
        {
            self.reads.borrow_mut().entry(item).or_default().push(fact);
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
                // Resolving a path probes globals even for imports, enum
                // constructors and declarations. Only a top-level binding
                // can publish to the global value map within this sweep.
                // Cross-owner summary and body reads are checked above.
                InputFact::Global(symbol) | InputFact::GlobalProjections(symbol) => hir
                    .symbols
                    .get(*symbol)
                    .is_some_and(|s| !matches!(s.def, etas_hir::SymbolDef::TopLevelLet { .. })),
                // Callback parameter effects are immutable until publication.
                InputFact::Parameter(_) => true,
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
        self.changed_recipes
            .get_mut()
            .extend(worker.changed_recipes.into_inner());
    }

    pub(crate) fn produces_input(&self) {
        if let Some(owner) = self.current {
            self.producers.borrow_mut().insert(owner);
        }
    }

    pub(crate) fn has_recipe_reader(&self, id: u32) -> bool {
        self.readers
            .borrow()
            .contains_key(&InputFact::CallInput(id))
    }

    pub(crate) fn pending_recipes(&self) -> bool {
        !self.changed_recipes.borrow().is_empty()
    }

    pub(crate) fn wrote_recipe(&self, id: u32) {
        if let Some(owners) = self.readers.borrow().get(&InputFact::CallInput(id)) {
            // The active invocation is computing the equation (it reads
            // its own placeholder during binding). Only a different reader
            // may have committed a transfer against the old arguments.
            self.changed_recipes.borrow_mut().extend(
                owners
                    .iter()
                    .copied()
                    .filter(|item| Some(*item) != self.current),
            );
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
            self.changed_frames
                .borrow_mut()
                .extend(readers.iter().copied());
        }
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
    ) -> (HashSet<HirItemId>, bool, HashSet<HirItemId>) {
        let readers = self.readers.borrow();
        let readers_of = |fact: &InputFact| {
            readers
                .get(fact)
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
        for fact in &delta.facts {
            for owner in readers_of(fact) {
                invalidate(owner, fact.kind());
            }
            if let InputFact::Capture(unit) = *fact
                && let Some(captures) = new.captured_values.get(&unit)
            {
                if let Some(owner) = unit.owner() {
                    invalidate(owner, "capture");
                }
                // Only a newly captured callable can change the graph.
                for source in captures.values.values().flatten() {
                    if let Some(target) = source.captured_call_target()
                        && !graph.has_call(unit, target)
                    {
                        delta.endpoints.insert(target);
                        delta.topology.extend(unit.owner());
                    }
                }
            }
        }
        // A retained application has a stable slot for this solve. Invalidate
        // observers of writes made after their reads, not all application sites.
        for &owner in self.changed_recipes.borrow().iter() {
            invalidate(owner, "recipe");
        }
        let mut relink = HashSet::new();
        let mut pending_summaries = false;
        if !delta.summaries.is_empty() || !delta.topology.is_empty() {
            let callers = |item| {
                std::iter::once(EffectUnit::Item(item))
                    .chain(self.nested.get(&item).into_iter().flatten().copied())
                    .flat_map(|unit| graph.iter_dependents(unit))
                    .filter_map(EffectUnit::owner)
                    .chain(readers_of(&InputFact::Owner(item)))
            };
            for owner in delta.summaries {
                for caller in callers(owner) {
                    if !previous_dirty.contains(&caller) {
                        pending_summaries = true;
                        invalidate(caller, "summary");
                    }
                }
            }
            // A new edge u -> v can only close a cycle through old paths
            // from a new destination back to a changed caller. Intersect
            // both cones across the whole batch (cycles can use multiple
            // new edges). Other callers need only summary notifications.
            // A typed reset has no endpoints: take the full reverse closure.
            let mut downstream = HashSet::new();
            let mut stack: Vec<_> = delta.endpoints.iter().copied().collect();
            let mut seen = HashSet::new();
            while let Some(unit) = stack.pop() {
                if seen.insert(unit) {
                    downstream.extend(unit.owner());
                    stack.extend(graph.iter_dependencies(unit));
                }
            }
            let mut pending: Vec<_> = delta.topology.iter().copied().collect();
            while let Some(item) = pending.pop() {
                for caller in std::iter::once(EffectUnit::Item(item))
                    .chain(self.nested.get(&item).into_iter().flatten().copied())
                    .flat_map(|unit| graph.iter_dependents(unit))
                    .filter_map(EffectUnit::owner)
                {
                    if (delta.endpoints.is_empty() || downstream.contains(&caller))
                        && delta.topology.insert(caller)
                    {
                        pending.push(caller);
                    }
                }
            }
            // Dispatch discovered while instantiating another body only
            // contributes edges here. Recollect the lexical body's calls,
            // but recompute its transfer only for true input changes or
            // a possible change in recursive component membership.
            for component in components {
                if component.units.len() > 1 {
                    for unit in &component.units {
                        if let Some(owner) = unit.owner() {
                            delta.remote_edges.remove(&owner);
                        }
                    }
                }
            }
            for owner in delta.topology {
                if delta.remote_edges.contains(&owner) && !downstream.contains(&owner) {
                    relink.insert(owner);
                } else {
                    invalidate(owner, "topology");
                }
            }
        }
        if !dirty.is_empty() {
            self.close_dependencies(&mut dirty, components, HashMap::new());
        }
        (dirty, pending_summaries, relink)
    }

    pub(crate) fn add_shared_inputs(&self, dirty: &mut HashSet<HirItemId>) {
        // Typed retries restart the mutable graph and application equations.
        for (input, readers) in self.readers.borrow().iter() {
            if matches!(input, InputFact::CallInput(_) | InputFact::CallbackGraph(_)) {
                dirty.extend(readers.iter().copied());
            }
        }
        dirty.extend(self.producers.borrow().iter().copied());
        dirty.extend(
            self.frame_readers
                .borrow()
                .values()
                .flat_map(Readers::iter)
                .copied(),
        );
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
                }
            }
        }
        self.frame_readers.get_mut().retain(|_, readers| {
            if let Some(others) = &mut readers.others {
                others.retain(|owner| !dirty.contains(owner));
            }
            if let Some(first) = readers.first
                && dirty.contains(&first)
            {
                readers.remove(&first);
            }
            readers.first.is_some()
        });
        self.changed_frames.get_mut().clear();
        self.changed_recipes.get_mut().clear();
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
