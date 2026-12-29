use std::collections::{BTreeMap, BTreeSet, HashSet};

use etas_core::Span;
use etas_utils::{JoinSemiLattice, PartialOrder};

use crate::{Effect, EffectRow, EffectSet, RequirementSet};

mod snapshots;
pub(crate) use snapshots::SummarySnapshots;
pub mod revision_codec;
pub mod trace_codec;

#[derive(
    Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub struct EffectSummary {
    #[serde(default, with = "revision_codec::shared")]
    pub default_behavior: Option<std::sync::Arc<super::DefaultBehavior>>,
    pub handler_requests: super::RequestInstantiationSummary,
    #[serde(default)]
    pub default_handler_effects: Option<super::DefaultHandlerEffects>,
    #[serde(default, with = "revision_codec")]
    pub exits: Option<super::CallableExitSummary>,
    pub escaping_effects: EffectRow,
    pub requested_actions: EffectRow,
    pub default_actions: EffectRow,
    pub handled_actions: EffectRow,
    pub action_trace: ActionTraceDomain,
    pub residual_checks: ResidualCheckSet,
    pub trace_spec_obligations: RequirementSet,
    pub requirements: RequirementSet,
    pub determinism: Determinism,
    /// Determinism contributed by this body apart from unresolved callable parameters.
    /// None means the independent contribution is not available from checked facts.
    #[serde(default)]
    pub independent_determinism: Option<Determinism>,
    pub support: InterpreterSupport,
}

impl Default for EffectSummary {
    fn default() -> Self {
        Self {
            default_behavior: None,
            handler_requests: Default::default(),
            default_handler_effects: None,
            exits: None,
            escaping_effects: Default::default(),
            requested_actions: Default::default(),
            default_actions: Default::default(),
            handled_actions: Default::default(),
            action_trace: Default::default(),
            residual_checks: Default::default(),
            trace_spec_obligations: Default::default(),
            requirements: Default::default(),
            determinism: Default::default(),
            independent_determinism: Some(Determinism::default()),
            support: Default::default(),
        }
    }
}

impl EffectSummary {
    /// Pure expression and statement facts have identical immutable contents.
    pub(crate) fn shared_default() -> &'static std::sync::Arc<Self> {
        static PURE: std::sync::LazyLock<std::sync::Arc<EffectSummary>> =
            std::sync::LazyLock::new(Default::default);
        &PURE
    }

    pub fn record_managed_agent_boundary(&mut self, action: Effect, span: Span) {
        self.with_direct_behavior(|summary| {
            summary.record_managed_agent_boundary(action.clone(), span)
        });
        let row = EffectRow::closed(EffectSet::one(action.clone()));
        self.requested_actions.union_assign(&row);
        self.default_actions.union_assign(&row);
        self.record_action_trace_event(action, span, ActionEventSource::AgentCall);
        self.require_runtime(RuntimeRequirementReason::TaskScheduler);
        self.determinism.join_assign(&Determinism::NonDeterministic);
        if let Some(independent) = &mut self.independent_determinism {
            independent.join_assign(&Determinism::NonDeterministic);
        }
    }
    pub fn required_authority(&self) -> EffectRow {
        EffectRow::closed(
            self.requirements
                .iter()
                .filter_map(|requirement| match requirement {
                    crate::RequirementFact::HostAuthority(action) => Some(action.clone()),
                    _ => None,
                })
                .collect(),
        )
    }

    pub fn local() -> Self {
        Self::default()
    }

    pub fn require_runtime(&mut self, reason: RuntimeRequirementReason) {
        self.with_direct_behavior(|summary| summary.require_runtime(reason.clone()));
        let determinism = if matches!(reason, RuntimeRequirementReason::Agentic) {
            Determinism::NonDeterministic
        } else {
            Determinism::RuntimeMediated
        };
        self.determinism.join_assign(&determinism);
        if let Some(independent) = &mut self.independent_determinism {
            independent.join_assign(&determinism);
        }
        self.support.join_assign(&InterpreterSupport::from(reason));
    }

    pub fn record_escaping_effect(&mut self, effect: Effect) {
        let row = EffectRow::closed(EffectSet::one(effect));
        self.record_escaping_effect_row(row);
    }

    pub fn record_escaping_effect_row(&mut self, row: EffectRow) {
        self.with_direct_behavior(|summary| summary.record_escaping_effect_row(row.clone()));
        if let Some(effects) = &mut self.default_handler_effects {
            effects.direct.union_assign(&row);
            self.refresh_escaping_effects();
        } else {
            self.escaping_effects.union_assign(&row);
        }
    }

    pub fn record_requested_action(&mut self, action: Effect) {
        self.with_direct_behavior(|summary| summary.record_requested_action(action.clone()));
        if !action.is_action() {
            return;
        }
        self.handler_requests.record_untyped(action.clone());
        let row = EffectRow::closed(EffectSet::one(action));
        self.requested_actions.union_assign(&row);
    }

    pub fn record_default_handled_action(&mut self, action: Effect) {
        self.with_direct_behavior(|summary| summary.record_default_handled_action(action.clone()));
        if !action.is_action() {
            return;
        }
        let row = EffectRow::closed(EffectSet::one(action));
        self.default_actions.union_assign(&row);
    }

    pub fn record_handled_action_row(&mut self, row: EffectRow) {
        self.with_direct_behavior(|summary| summary.record_handled_action_row(row.clone()));
        self.handled_actions.union_assign(&row);
    }

    pub fn record_action_trace_event(
        &mut self,
        action: Effect,
        span: Span,
        source: ActionEventSource,
    ) {
        if !action.is_action() {
            return;
        }
        self.action_trace
            .seq_assign(ActionTraceDomain::Event(ActionEvent {
                action,
                span,
                source,
            }));
    }

    pub fn seq_assign(&mut self, other: &Self) -> bool {
        let mut changed = self.join_default_behavior(other);
        changed |= self.join_escaping_effects(other);
        changed |= self.handler_requests.union_assign(&other.handler_requests);
        changed |= self
            .requested_actions
            .union_assign(&other.requested_actions);
        changed |= self.default_actions.union_assign(&other.default_actions);
        changed |= self.handled_actions.union_assign(&other.handled_actions);
        changed |= self.action_trace.seq_assign(other.action_trace.clone());
        changed |= self.residual_checks.union_assign(&other.residual_checks);
        changed |= self
            .trace_spec_obligations
            .union_assign(&other.trace_spec_obligations);
        changed |= self.requirements.union_assign(&other.requirements);
        changed |= self.determinism.join_assign(&other.determinism);
        changed |= join_independent_determinism(
            &mut self.independent_determinism,
            other.independent_determinism,
        );
        changed |= self.support.join_assign(&other.support);
        changed
    }

    pub fn join_branch(&mut self, other: &Self) -> bool {
        // Choice is idempotent. Sequential composition must retain repeated events.
        if self == other {
            return false;
        }
        let behavior_changed = self.join_default_behavior(other);
        let exits_changed = match (&mut self.exits, &other.exits) {
            (Some(current), Some(other)) => current.join_assign(other),
            (None, Some(other)) => {
                self.exits = Some(other.clone());
                true
            }
            _ => false,
        };
        let mut changed = behavior_changed;
        changed |= self.join_escaping_effects(other);
        changed |= self.handler_requests.union_assign(&other.handler_requests);
        changed |= exits_changed;
        changed |= self
            .requested_actions
            .union_assign(&other.requested_actions);
        changed |= self.default_actions.union_assign(&other.default_actions);
        changed |= self.handled_actions.union_assign(&other.handled_actions);
        changed |= self.action_trace.choice_assign(other.action_trace.clone());
        changed |= self.residual_checks.union_assign(&other.residual_checks);
        changed |= self
            .trace_spec_obligations
            .union_assign(&other.trace_spec_obligations);
        changed |= self.requirements.union_assign(&other.requirements);
        changed |= self.determinism.join_assign(&other.determinism);
        changed |= join_independent_determinism(
            &mut self.independent_determinism,
            other.independent_determinism,
        );
        changed |= self.support.join_assign(&other.support);
        changed
    }

    pub fn repeated(mut self) -> Self {
        self.action_trace = self.action_trace.repeat();
        self
    }

    pub fn stabilize_for_fixpoint(&mut self, _current: Option<&Self>) {
        // Loop and recursion equations already stabilize all traces, including exit prefixes.
    }

    pub fn join_summary(&mut self, other: &Self) -> bool {
        let bottom = Self::shared_default().as_ref();
        if other == bottom {
            return false;
        }
        if self == bottom {
            *self = other.clone();
            return true;
        }
        self.join_branch(other)
    }

    pub fn merge_request_footprint_without_escaping_or_trace(&mut self, other: &Self) -> bool {
        let mut default_changed = self.merge_default_footprint(other);
        // Escaping effects and trace placement belong to the enclosing checked
        // transfer. Do not reintroduce effects removed by its local handlers.
        if let Some(defaults) = &other.default_handler_effects {
            for handler in &defaults.handlers {
                default_changed |= self.default_handler_effects.is_none();
                let effects = self.default_handler_effects.get_or_insert_with(|| {
                    super::DefaultHandlerEffects {
                        direct: self.escaping_effects.clone(),
                        handlers: vec![],
                    }
                });
                default_changed |=
                    effects.union_handler(handler.action.clone(), &EffectRow::empty());
            }
        }
        let mut changed = self
            .requested_actions
            .union_assign(&other.requested_actions);
        changed |= self.handler_requests.union_assign(&other.handler_requests);
        changed |= default_changed;
        changed |= self.default_actions.union_assign(&other.default_actions);
        changed |= self.handled_actions.union_assign(&other.handled_actions);
        changed |= self.residual_checks.union_assign(&other.residual_checks);
        changed |= self
            .trace_spec_obligations
            .union_assign(&other.trace_spec_obligations);
        changed |= self.requirements.union_assign(&other.requirements);
        changed |= self.determinism.join_assign(&other.determinism);
        changed |= join_independent_determinism(
            &mut self.independent_determinism,
            other.independent_determinism,
        );
        changed |= self.support.join_assign(&other.support);
        changed
    }
}

pub(super) fn join_independent_determinism(
    left: &mut Option<Determinism>,
    right: Option<Determinism>,
) -> bool {
    match (left.as_mut(), right) {
        (Some(left), Some(right)) => left.join_assign(&right),
        (Some(_), None) => {
            *left = None;
            true
        }
        (None, _) => false,
    }
}

#[derive(
    Clone,
    Debug,
    Default,
    PartialEq,
    Eq,
    Hash,
    serde::Serialize,
    serde::Deserialize,
    etas_core::RetainedSize,
)]
pub enum ActionTraceDomain {
    #[default]
    Empty,
    Event(ActionEvent),
    DefaultHandler {
        guards: EffectSet,
        body: Box<ActionTraceDomain>,
    },
    ParameterCall {
        /// Keep the full lexical identity out of unrelated event variants.
        target: std::sync::Arc<ParameterCallTarget>,
        parameter: String,
        #[serde(deserialize_with = "etas_hir::deserialize_revision_span")]
        span: Span,
    },
    /// Branches whose actions may overlap in one structured task scope.
    Parallel(Vec<ActionTraceDomain>),
    /// Behavior attributed to a child at the source `std.task.start` site.
    TaskStart {
        task_site: etas_hir::HirExprId,
        body: Box<ActionTraceDomain>,
    },
    /// A dependency edge introduced by awaiting a structured task handle.
    TaskAwait {
        task_site: etas_hir::HirExprId,
    },
    Seq(Vec<ActionTraceDomain>),
    Choice(Vec<ActionTraceDomain>),
    Repeat(Box<ActionTraceDomain>),
    /// An immutable subgraph shared by callable summary instances.
    /// Portable projections traverse it transparently.
    Shared(#[serde(with = "trace_codec")] std::sync::Arc<SharedActionTrace>),
    /// Least fixed point of an ordered trace equation. A missing body refers
    /// to the enclosing equation with this identity; it is never epsilon.
    Recursive {
        id: etas_code::CodeFingerprint,
        body: Option<Box<ActionTraceDomain>>,
    },
    UnknownOrder(EffectSet),
    Widened {
        actions: EffectSet,
        parameter_calls: Vec<ParameterCallRef>,
    },
}

#[derive(
    Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub struct ParameterCallRef {
    pub target: ParameterCallTarget,
    pub parameter: String,
    #[serde(deserialize_with = "etas_hir::deserialize_revision_span")]
    pub span: Span,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize, etas_core::RetainedSize)]
pub struct SharedActionTrace {
    pub body: ActionTraceDomain,
    pub fingerprint: etas_code::CodeFingerprint,
    pub free_references: Vec<etas_code::CodeFingerprint>,
    pub actions: EffectSet,
    /// Derived indexes on successive trace prefixes share their immutable
    /// calls. The wire format still stores each reference by value.
    pub parameter_calls: Vec<std::sync::Arc<ParameterCallRef>>,
    pub unordered: bool,
}

impl SharedActionTrace {
    fn from_body(body: ActionTraceDomain, fingerprint: etas_code::CodeFingerprint) -> Self {
        Self {
            fingerprint,
            free_references: body.free_references(),
            actions: body.action_set(),
            parameter_calls: body.shared_parameter_calls(),
            unordered: body.has_unordered_approximation(),
            body,
        }
    }

    fn same_cached_data(&self, other: &Self) -> bool {
        self.fingerprint == other.fingerprint
            && self.free_references == other.free_references
            && self.actions == other.actions
            && self.parameter_calls == other.parameter_calls
            && self.unordered == other.unordered
    }
}

impl PartialEq for SharedActionTrace {
    fn eq(&self, other: &Self) -> bool {
        if !self.same_cached_data(other) {
            return false;
        }
        // Equal snapshots from successive solver rounds need not share Arc
        // addresses. Compare each pair of graph nodes once, including bodies.
        use ActionTraceDomain as T;
        let mut pending = vec![(&self.body, &other.body)];
        let mut compared = HashSet::new();
        while let Some((left, right)) = pending.pop() {
            match (left, right) {
                (T::Shared(left), T::Shared(right)) => {
                    if std::sync::Arc::ptr_eq(left, right) {
                        continue;
                    }
                    if !left.same_cached_data(right) {
                        return false;
                    }
                    let pair = (
                        std::sync::Arc::as_ptr(left) as usize,
                        std::sync::Arc::as_ptr(right) as usize,
                    );
                    if compared.insert(pair) {
                        pending.push((&left.body, &right.body));
                    }
                }
                (T::Empty, T::Empty) => {}
                (T::Event(left), T::Event(right)) if left == right => {}
                (
                    T::DefaultHandler {
                        guards: left,
                        body: a,
                    },
                    T::DefaultHandler {
                        guards: right,
                        body: b,
                    },
                ) if left == right => pending.push((a, b)),
                (
                    T::ParameterCall {
                        target: a,
                        parameter: b,
                        span: c,
                    },
                    T::ParameterCall {
                        target: x,
                        parameter: y,
                        span: z,
                    },
                ) if (a, b, c) == (x, y, z) => {}
                (T::Seq(left), T::Seq(right))
                | (T::Choice(left), T::Choice(right))
                | (T::Parallel(left), T::Parallel(right))
                    if left.len() == right.len() =>
                {
                    pending.extend(left.iter().zip(right))
                }
                (
                    T::TaskStart {
                        task_site: left,
                        body: a,
                    },
                    T::TaskStart {
                        task_site: right,
                        body: b,
                    },
                ) if left == right => pending.push((a, b)),
                (T::TaskAwait { task_site: left }, T::TaskAwait { task_site: right })
                    if left == right => {}
                (T::Repeat(left), T::Repeat(right)) => pending.push((left, right)),
                (T::Recursive { id: left, body: a }, T::Recursive { id: right, body: b })
                    if left == right =>
                {
                    match (a, b) {
                        (None, None) => {}
                        (Some(a), Some(b)) => pending.push((a, b)),
                        _ => return false,
                    }
                }
                (T::UnknownOrder(left), T::UnknownOrder(right)) if left == right => {}
                (
                    T::Widened {
                        actions: a,
                        parameter_calls: b,
                    },
                    T::Widened {
                        actions: x,
                        parameter_calls: y,
                    },
                ) if (a, b) == (x, y) => {}
                _ => return false,
            }
        }
        true
    }
}

impl Eq for SharedActionTrace {}

impl std::hash::Hash for SharedActionTrace {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        std::hash::Hash::hash(&self.fingerprint, state);
    }
}

impl Drop for SharedActionTrace {
    fn drop(&mut self) {
        // Closed callable summaries can share a chain of thousands of traces.
        // Release the last owners iteratively instead of recursing through Arc.
        let mut pending = vec![std::mem::take(&mut self.body)];
        while let Some(trace) = pending.pop() {
            match trace {
                ActionTraceDomain::Shared(shared) => {
                    if let Some(mut shared) = std::sync::Arc::into_inner(shared) {
                        pending.push(std::mem::take(&mut shared.body));
                    }
                }
                ActionTraceDomain::Seq(parts)
                | ActionTraceDomain::Choice(parts)
                | ActionTraceDomain::Parallel(parts) => pending.extend(parts),
                ActionTraceDomain::Repeat(body)
                | ActionTraceDomain::Recursive {
                    body: Some(body), ..
                }
                | ActionTraceDomain::DefaultHandler { body, .. }
                | ActionTraceDomain::TaskStart { body, .. } => pending.push(*body),
                _ => {}
            }
        }
    }
}

type TraceJoins =
    std::collections::HashMap<Box<[etas_code::CodeFingerprint]>, etas_code::CodeFingerprint>;

/// Cache fixed-width nodes and short joins. Use the ordered child identities
/// directly, without retaining a full trace enum per child.
#[derive(Default)]
struct TraceFingerprints {
    fixed_nodes: std::collections::HashMap<ActionTraceDomain, etas_code::CodeFingerprint>,
    sequences: TraceJoins,
    choices: TraceJoins,
    parallels: TraceJoins,
    buffer: Vec<u8>,
    shared:
        std::collections::HashMap<etas_code::CodeFingerprint, std::sync::Weak<SharedActionTrace>>,
    sweep_at: usize,
}

impl TraceFingerprints {
    fn joins(&mut self, trace: &ActionTraceDomain, count: usize) -> Option<&mut TraceJoins> {
        // Long joins can be growing prefixes. Retaining all of them across
        // fixpoint sweeps would use quadratic space.
        if count > 16 {
            return None;
        }
        match trace {
            ActionTraceDomain::Seq(_) => Some(&mut self.sequences),
            ActionTraceDomain::Choice(_) => Some(&mut self.choices),
            ActionTraceDomain::Parallel(_) => Some(&mut self.parallels),
            _ => None,
        }
    }
}

// Lattice joins and trace specialization both compute the same pure Merkle keys.
// Give all of them one cache for the duration of this synchronous solver call.
thread_local! {
    static TRACE_FINGERPRINTS: std::cell::RefCell<Option<TraceFingerprints>> = const { std::cell::RefCell::new(None) };
}

pub(crate) struct TraceFingerprintScope(Option<TraceFingerprints>);

impl TraceFingerprintScope {
    pub(crate) fn enter() -> Self {
        Self(TRACE_FINGERPRINTS.replace(Some(TraceFingerprints::default())))
    }
}

impl Drop for TraceFingerprintScope {
    fn drop(&mut self) {
        TRACE_FINGERPRINTS.set(self.0.take());
    }
}

type ParameterCallIndex = BTreeMap<(ParameterCallTarget, u32, u32, u32), ParameterCallRef>;
type WidenedTraceGroups = BTreeMap<EffectSet, (EffectSet, ParameterCallIndex)>;

#[derive(
    Clone,
    Copy,
    Debug,
    PartialEq,
    Eq,
    PartialOrd,
    Ord,
    Hash,
    serde::Serialize,
    serde::Deserialize,
    etas_core::RetainedSize,
)]
pub enum ParameterCallTarget {
    Projection(etas_code::CodeFingerprint),
    ExternalProjection(etas_code::CodeFingerprint),
    Native(etas_hir::SymbolId),
    AgentTools(etas_types::TypeId),
    SpecMethod {
        call: etas_hir::HirExprId,
        environment: crate::facts::CallableEnvironmentId,
    },
    MetadataSpecMethod {
        invocation: etas_code::CodeFingerprint,
        environment: Option<crate::facts::CallableEnvironmentId>,
    },
    Interface(u32),
    Graph {
        graph: etas_code::CodeFingerprint,
        parameter: etas_package_metadata::CallableValueParameter,
    },
}

impl ActionTraceDomain {
    pub(crate) fn free_references(&self) -> Vec<etas_code::CodeFingerprint> {
        match self {
            Self::Seq(_)
            | Self::Choice(_)
            | Self::Parallel(_)
            | Self::Repeat(_)
            | Self::DefaultHandler { .. }
            | Self::TaskStart { .. }
            | Self::Recursive { body: Some(_), .. } => {}
            Self::Recursive { id, body: None } => return vec![*id],
            Self::Shared(shared) => return shared.free_references.clone(),
            _ => return Vec::new(),
        }
        enum Work<'a> {
            Visit(&'a ActionTraceDomain),
            Leave(etas_code::CodeFingerprint, bool),
        }
        let mut work = vec![Work::Visit(self)];
        let mut bound = BTreeSet::new();
        let mut free = BTreeSet::new();
        while let Some(next) = work.pop() {
            match next {
                Work::Leave(id, fresh) => {
                    if fresh {
                        bound.remove(&id);
                    }
                }
                Work::Visit(Self::Recursive { id, body: None }) => {
                    if !bound.contains(id) {
                        free.insert(*id);
                    }
                }
                Work::Visit(Self::Recursive {
                    id,
                    body: Some(body),
                }) => {
                    let fresh = bound.insert(*id);
                    work.push(Work::Leave(*id, fresh));
                    work.push(Work::Visit(body));
                }
                Work::Visit(Self::Shared(shared)) => {
                    free.extend(
                        shared
                            .free_references
                            .iter()
                            .filter(|id| !bound.contains(id)),
                    );
                }
                Work::Visit(Self::Seq(parts) | Self::Choice(parts) | Self::Parallel(parts)) => {
                    work.extend(parts.iter().rev().map(Work::Visit))
                }
                Work::Visit(
                    Self::Repeat(body)
                    | Self::DefaultHandler { body, .. }
                    | Self::TaskStart { body, .. },
                ) => work.push(Work::Visit(body)),
                _ => {}
            }
        }
        free.into_iter().collect()
    }

    pub(crate) fn has_free_reference(
        &self,
        matches: impl FnMut(&etas_code::CodeFingerprint) -> bool,
    ) -> bool {
        self.free_references().iter().any(matches)
    }

    pub(crate) fn structural_identity(&self) -> etas_code::CodeFingerprint {
        if let Self::Shared(shared) = self {
            return shared.fingerprint;
        }
        TRACE_FINGERPRINTS.with_borrow_mut(|cache| self.structural_identity_with(cache.as_mut()))
    }

    fn structural_identity_with(
        &self,
        mut cache: Option<&mut TraceFingerprints>,
    ) -> etas_code::CodeFingerprint {
        use etas_code::CodeFingerprint;

        let mut buffer = Vec::new();
        let mut fingerprint = |node: &Self, cache: Option<&mut TraceFingerprints>| {
            let fixed = !matches!(node, Self::Seq(_) | Self::Choice(_) | Self::Parallel(_));
            if fixed && let Some(id) = cache.as_ref().and_then(|cache| cache.fixed_nodes.get(node))
            {
                return *id;
            }
            let mut cache = cache;
            let bytes = cache
                .as_mut()
                .map_or(&mut buffer, |cache| &mut cache.buffer);
            bytes.clear();
            serde_json::to_writer(&mut *bytes, node).expect("checked trace node serializes");
            let id = CodeFingerprint::of_bytes("etas.effects.trace-structure.v1", bytes);
            if fixed && let Some(cache) = cache {
                cache.fixed_nodes.insert(node.clone(), id);
            }
            id
        };

        // Leaf comparisons are frequent when factoring a common branch prefix.
        if matches!(
            self,
            Self::Empty
                | Self::Event(_)
                | Self::ParameterCall { .. }
                | Self::TaskAwait { .. }
                | Self::UnknownOrder(_)
                | Self::Widened { .. }
                | Self::Recursive { body: None, .. }
        ) {
            return fingerprint(self, cache);
        }

        enum Work<'a> {
            Visit(&'a ActionTraceDomain),
            Build(&'a ActionTraceDomain, usize),
        }
        let mut work = vec![Work::Visit(self)];
        let mut keys = Vec::new();
        while let Some(next) = work.pop() {
            match next {
                Work::Visit(Self::Shared(shared)) => keys.push(shared.fingerprint),
                Work::Visit(trace) => match trace {
                    Self::Seq(parts) | Self::Choice(parts) | Self::Parallel(parts) => {
                        work.push(Work::Build(trace, parts.len()));
                        work.extend(parts.iter().rev().map(Work::Visit));
                    }
                    Self::Repeat(body)
                    | Self::Recursive {
                        body: Some(body), ..
                    }
                    | Self::DefaultHandler { body, .. }
                    | Self::TaskStart { body, .. } => {
                        work.push(Work::Build(trace, 1));
                        work.push(Work::Visit(body));
                    }
                    leaf => keys.push(fingerprint(leaf, cache.as_deref_mut())),
                },
                Work::Build(trace, count) => {
                    let start = keys.len() - count;
                    let children = &keys[start..];
                    let cached = cache
                        .as_deref_mut()
                        .and_then(|cache| cache.joins(trace, count))
                        .and_then(|table| table.get(children).copied());
                    let id = cached.unwrap_or_else(|| {
                        let mut ids = children.iter();
                        let node = trace.map_children(|_| Self::Recursive {
                            id: *ids.next().unwrap(),
                            body: None,
                        });
                        let id = fingerprint(&node, cache.as_deref_mut());
                        if let Some(table) = cache
                            .as_deref_mut()
                            .and_then(|cache| cache.joins(trace, count))
                        {
                            table.insert(children.into(), id);
                        }
                        id
                    });
                    keys.truncate(start);
                    keys.push(id);
                }
            }
        }
        keys.pop().unwrap()
    }

    /// Inspect a node without copying its immutable shared storage.
    pub fn structure(&self) -> &Self {
        let mut trace = self;
        while let Self::Shared(shared) = trace {
            trace = &shared.body;
        }
        trace
    }

    pub(crate) fn shared(self) -> Self {
        if matches!(
            self,
            Self::Empty
                | Self::Shared(_)
                | Self::Event(_)
                | Self::ParameterCall { .. }
                | Self::TaskAwait { .. }
                | Self::UnknownOrder(_)
                | Self::Widened { .. }
                | Self::Recursive { body: None, .. }
        ) {
            return self;
        }
        let fingerprint = self.structural_identity();
        TRACE_FINGERPRINTS.with_borrow_mut(|cache| {
            if let Some(existing) = cache
                .as_ref()
                .and_then(|cache| cache.shared.get(&fingerprint))
                .and_then(std::sync::Weak::upgrade)
                && existing.body == self
            {
                return Self::Shared(existing);
            }
            let node = std::sync::Arc::new(SharedActionTrace::from_body(self, fingerprint));
            if let Some(cache) = cache {
                // Reclaim expired prefixes after enough insertions to amortize the scan.
                if cache.shared.len() >= cache.sweep_at {
                    cache.shared.retain(|_, entry| entry.strong_count() > 0);
                    cache.sweep_at = 2 * (cache.shared.len() + 1);
                }
                cache
                    .shared
                    .insert(fingerprint, std::sync::Arc::downgrade(&node));
            }
            Self::Shared(node)
        })
    }

    pub(crate) fn has_unordered_approximation(&self) -> bool {
        let mut pending = vec![self];
        while let Some(trace) = pending.pop() {
            match trace {
                Self::UnknownOrder(_) | Self::Widened { .. } => return true,
                Self::Shared(body) => {
                    if body.unordered {
                        return true;
                    }
                }
                Self::Seq(parts) | Self::Choice(parts) | Self::Parallel(parts) => {
                    pending.extend(parts)
                }
                Self::Recursive {
                    body: Some(inner), ..
                }
                | Self::Repeat(inner)
                | Self::TaskStart { body: inner, .. }
                | Self::DefaultHandler { body: inner, .. } => pending.push(inner),
                Self::Recursive { body: None, .. }
                | Self::Empty
                | Self::Event(_)
                | Self::ParameterCall { .. }
                | Self::TaskAwait { .. } => {}
            }
        }
        false
    }

    pub fn has_parameter_calls(&self) -> bool {
        let mut pending = vec![self];
        while let Some(trace) = pending.pop() {
            match trace {
                Self::ParameterCall { .. } => return true,
                Self::Shared(body) => {
                    if !body.parameter_calls.is_empty() {
                        return true;
                    }
                }
                Self::Widened {
                    parameter_calls, ..
                } if !parameter_calls.is_empty() => return true,
                Self::Seq(parts) | Self::Choice(parts) | Self::Parallel(parts) => {
                    pending.extend(parts)
                }
                Self::Recursive {
                    body: Some(inner), ..
                }
                | Self::Repeat(inner)
                | Self::TaskStart { body: inner, .. }
                | Self::DefaultHandler { body: inner, .. } => pending.push(inner),
                Self::Recursive { body: None, .. }
                | Self::Empty
                | Self::Event(_)
                | Self::TaskAwait { .. }
                | Self::UnknownOrder(_)
                | Self::Widened { .. } => {}
            }
        }
        false
    }

    pub fn seq_assign(&mut self, other: Self) -> bool {
        if other == Self::Empty
            || matches!((&*self, &other), (Self::Seq(_), Self::Seq(parts)) if parts.is_empty())
        {
            return false;
        }
        *self = std::mem::take(self).seq(other);
        true
    }

    pub fn choice_assign(&mut self, other: Self) -> bool {
        if *self == other {
            return false;
        }
        let previous = self.structural_identity();
        *self = std::mem::take(self).choice(other);
        self.structural_identity() != previous
    }

    pub fn repeat(self) -> Self {
        match self {
            Self::Empty => Self::Empty,
            Self::Repeat(inner) => Self::Repeat(inner),
            Self::Choice(parts) => {
                let mut parts = parts
                    .into_iter()
                    .filter(|part| part != &Self::Empty)
                    .collect::<Vec<_>>();
                match parts.len() {
                    0 => Self::Empty,
                    1 => parts.pop().unwrap().repeat(),
                    _ => Self::Repeat(Box::new(Self::Choice(parts))),
                }
            }
            other => Self::Repeat(Box::new(other)),
        }
    }

    pub fn stabilize_for_fixpoint(self, _current: Option<&Self>) -> Self {
        // Structured loops and recursive equations provide convergence without
        // discarding order. Imported explicit unordered traces remain explicit.
        self
    }

    pub fn action_set(&self) -> EffectSet {
        let mut actions = EffectSet::default();
        self.collect_actions(&mut actions);
        actions
    }

    pub fn parameter_calls(&self) -> Vec<ParameterCallRef> {
        let mut calls = BTreeMap::new();
        self.collect_parameter_calls(&mut calls);
        calls.into_values().collect()
    }

    fn collect_actions(&self, actions: &mut EffectSet) {
        let mut pending = vec![self];
        while let Some(trace) = pending.pop() {
            match trace {
                Self::Shared(body) => {
                    actions.union_assign(&body.actions);
                }
                Self::UnknownOrder(set) | Self::Widened { actions: set, .. } => {
                    actions.union_assign(set);
                }
                Self::Event(event) => {
                    actions.insert(event.action.clone());
                }
                Self::Seq(parts) | Self::Choice(parts) | Self::Parallel(parts) => {
                    pending.extend(parts)
                }
                Self::Recursive {
                    body: Some(inner), ..
                }
                | Self::Repeat(inner)
                | Self::TaskStart { body: inner, .. }
                | Self::DefaultHandler { body: inner, .. } => pending.push(inner),
                Self::Recursive { body: None, .. }
                | Self::Empty
                | Self::ParameterCall { .. }
                | Self::TaskAwait { .. } => {}
            }
        }
    }

    pub(crate) fn collect_parameter_calls(&self, calls: &mut ParameterCallIndex) {
        self.visit_parameter_calls(|target, parameter, span, _| {
            calls.insert(
                (*target, span.source.0, span.range.start.0, span.range.end.0),
                ParameterCallRef {
                    target: *target,
                    parameter: parameter.to_owned(),
                    span,
                },
            );
        });
    }

    fn shared_parameter_calls(&self) -> Vec<std::sync::Arc<ParameterCallRef>> {
        // Keys borrow the target (which includes a full lexical identity).
        // Keep the same order and last-site semantics as the owned query.
        let mut calls = BTreeMap::new();
        self.visit_parameter_calls(|target, parameter, span, shared| {
            calls.insert(
                (target, span.source.0, span.range.start.0, span.range.end.0),
                shared.cloned().unwrap_or_else(|| {
                    std::sync::Arc::new(ParameterCallRef {
                        target: *target,
                        parameter: parameter.to_owned(),
                        span,
                    })
                }),
            );
        });
        calls.into_values().collect()
    }

    fn visit_parameter_calls<'a>(
        &'a self,
        mut visit: impl FnMut(
            &'a ParameterCallTarget,
            &str,
            Span,
            Option<&std::sync::Arc<ParameterCallRef>>,
        ),
    ) {
        let mut pending = vec![self];
        while let Some(trace) = pending.pop() {
            match trace {
                Self::Shared(body) => {
                    for call in &body.parameter_calls {
                        visit(&call.target, &call.parameter, call.span, Some(call));
                    }
                }
                Self::ParameterCall {
                    target,
                    parameter,
                    span,
                } => visit(target, parameter, *span, None),
                Self::Widened {
                    parameter_calls, ..
                } => {
                    for call in parameter_calls {
                        visit(&call.target, &call.parameter, call.span, None);
                    }
                }
                Self::Seq(parts) | Self::Choice(parts) | Self::Parallel(parts) => {
                    pending.extend(parts)
                }
                Self::Recursive {
                    body: Some(inner), ..
                }
                | Self::Repeat(inner)
                | Self::TaskStart { body: inner, .. }
                | Self::DefaultHandler { body: inner, .. } => pending.push(inner),
                Self::Recursive { body: None, .. }
                | Self::Empty
                | Self::Event(_)
                | Self::TaskAwait { .. }
                | Self::UnknownOrder(_) => {}
            }
        }
    }

    fn collect_widened(self, groups: &mut WidenedTraceGroups) {
        let mut pending = vec![(self, EffectSet::new())];
        while let Some((trace, guards)) = pending.pop() {
            if let Self::DefaultHandler {
                guards: extra,
                body,
            } = trace
            {
                let mut guards = guards;
                guards.union_assign(&extra);
                pending.push((*body, guards));
                continue;
            }
            let (actions, calls) = groups.entry(guards.clone()).or_default();
            match trace {
                Self::Shared(body) => pending.push((body.body.clone(), guards)),
                Self::ParameterCall {
                    target,
                    parameter,
                    span,
                } => {
                    calls.insert(
                        (*target, span.source.0, span.range.start.0, span.range.end.0),
                        ParameterCallRef {
                            target: *target,
                            parameter,
                            span,
                        },
                    );
                }
                Self::Widened {
                    actions: set,
                    parameter_calls,
                } => {
                    actions.union_assign(&set);
                    for call in parameter_calls {
                        calls.insert(
                            (
                                call.target,
                                call.span.source.0,
                                call.span.range.start.0,
                                call.span.range.end.0,
                            ),
                            call,
                        );
                    }
                }
                Self::Seq(parts) | Self::Choice(parts) | Self::Parallel(parts) => {
                    pending.extend(parts.into_iter().rev().map(|part| (part, guards.clone())));
                }
                Self::Recursive {
                    body: Some(inner), ..
                }
                | Self::Repeat(inner)
                | Self::TaskStart { body: inner, .. } => pending.push((*inner, guards)),
                Self::Event(event) => {
                    actions.insert(event.action);
                }
                Self::UnknownOrder(set) => {
                    actions.union_assign(&set);
                }
                Self::Recursive { body: None, .. } | Self::Empty | Self::TaskAwait { .. } => {}
                Self::DefaultHandler { .. } => unreachable!("default guard handled above"),
            }
        }
    }

    fn into_widened(self) -> Self {
        let mut groups = BTreeMap::new();
        self.collect_widened(&mut groups);
        let mut parts = Vec::new();
        for (guards, (actions, calls)) in groups {
            if actions.is_empty() && calls.is_empty() {
                continue;
            }
            let body = Self::Widened {
                actions,
                parameter_calls: calls.into_values().collect(),
            };
            parts.push(if guards.is_empty() {
                body
            } else {
                Self::DefaultHandler {
                    guards,
                    body: Box::new(body),
                }
            });
        }
        match parts.len() {
            0 => Self::Empty,
            1 => parts.pop().unwrap_or_default(),
            _ => Self::Repeat(Box::new(Self::Choice(parts))),
        }
    }

    pub(crate) fn widened(self) -> Self {
        self.into_widened()
    }

    fn seq(self, other: Self) -> Self {
        // An unordered summary describes only its own segment. Concatenating
        // it must retain the known order of the surrounding segments.
        match (self, other) {
            (Self::Empty, right) => right,
            (left, Self::Empty) => left,
            (Self::Seq(mut left), Self::Seq(right)) => {
                left.extend(right);
                Self::Seq(left)
            }
            (Self::Seq(mut left), right) => {
                left.push(right.shared());
                Self::Seq(left)
            }
            (left, Self::Seq(mut right)) => {
                let mut items = vec![left.shared()];
                items.append(&mut right);
                Self::Seq(items)
            }
            (left, right) => Self::Seq(vec![left.shared(), right.shared()]),
        }
    }

    pub(crate) fn from_alternatives(parts: Vec<Self>) -> Self {
        if let Some(first) = parts.first()
            && parts.iter().skip(1).all(|part| part == first)
        {
            return parts.into_iter().next().unwrap();
        }
        let mut pending = parts;
        let mut alternatives = Vec::new();
        while let Some(part) = pending.pop() {
            match part {
                Self::Choice(parts) => pending.extend(parts),
                Self::Shared(shared) if matches!(shared.body, Self::Choice(_)) => {
                    let Self::Choice(parts) = &shared.body else {
                        unreachable!()
                    };
                    pending.extend(parts.iter().cloned());
                }
                part => alternatives.push(part.shared()),
            }
        }
        alternatives.sort_by_cached_key(Self::structural_identity);
        alternatives.dedup();
        if alternatives.len() > 1 {
            fn sequence(trace: &ActionTraceDomain) -> &[ActionTraceDomain] {
                match trace.structure() {
                    ActionTraceDomain::Seq(parts) => parts.as_slice(),
                    ActionTraceDomain::Empty => &[],
                    other => std::slice::from_ref(other),
                }
            }
            let first = sequence(&alternatives[0]);
            let prefix = alternatives
                .iter()
                .skip(1)
                .fold(first.len(), |length, part| {
                    first[..length]
                        .iter()
                        .zip(sequence(part))
                        .take_while(|(left, right)| {
                            left.structural_identity() == right.structural_identity()
                        })
                        .count()
                });
            if prefix > 0 {
                // XY | XZ = X(Y | Z). In particular, retain one loop-header
                // reference instead of copying it through every branch path.
                let mut result = Self::Seq(first[..prefix].to_vec());
                let suffixes = alternatives
                    .iter()
                    .map(|part| match &sequence(part)[prefix..] {
                        [] => Self::Empty,
                        [one] => one.clone(),
                        parts => Self::Seq(parts.to_vec()),
                    })
                    .collect();
                result.seq_assign(Self::from_alternatives(suffixes));
                return result;
            }
        }
        match alternatives.len() {
            0 => Self::Empty,
            1 => alternatives.pop().unwrap(),
            _ => Self::Choice(alternatives),
        }
    }

    fn choice(self, other: Self) -> Self {
        Self::from_alternatives(vec![self, other])
    }
}

#[derive(
    Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub struct ActionEvent {
    pub action: Effect,
    #[serde(deserialize_with = "etas_hir::deserialize_revision_span")]
    pub span: Span,
    pub source: ActionEventSource,
}

#[derive(
    Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub enum ActionEventSource {
    Perform,
    StdIntrinsic,
    AgentCall,
    ExternalMetadata,
    Transfer,
    Unknown,
}

const RESIDUAL_CHECK_SCHEMA_VERSION: u32 = 1;
const MAX_RESIDUAL_CHECK_REFERENCES: usize = 4096;
const MAX_RESIDUAL_TOTAL_SUBSTITUTIONS: usize = 65_536;

#[derive(Clone, Debug, Default, PartialEq, Eq, etas_core::RetainedSize)]
pub struct ResidualCheckSet {
    checks: crate::SharedSet<etas_code::residual::identity::ResidualObligationRef>,
}

impl ResidualCheckSet {
    pub fn is_empty(&self) -> bool {
        self.checks.is_empty()
    }

    pub fn insert(&mut self, check: etas_code::residual::identity::ResidualObligationRef) -> bool {
        self.checks.insert(check)
    }

    pub fn iter(
        &self,
    ) -> impl Iterator<Item = &etas_code::residual::identity::ResidualObligationRef> {
        self.checks.iter()
    }

    pub fn union_assign(&mut self, other: &Self) -> bool {
        self.checks.union_assign(&other.checks)
    }
}

impl serde::Serialize for ResidualCheckSet {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::{Error, SerializeStruct};
        if self.checks.len() > MAX_RESIDUAL_CHECK_REFERENCES {
            return Err(S::Error::custom("residual reference limit exceeded"));
        }
        let mut substitutions = 0usize;
        for check in &self.checks {
            substitutions = substitutions
                .checked_add(check.substitutions().len())
                .ok_or_else(|| S::Error::custom("residual substitution limit exceeded"))?;
            if substitutions > MAX_RESIDUAL_TOTAL_SUBSTITUTIONS {
                return Err(S::Error::custom("residual substitution limit exceeded"));
            }
        }
        let mut record = serializer.serialize_struct("ResidualCheckSet", 2)?;
        record.serialize_field("schema_version", &RESIDUAL_CHECK_SCHEMA_VERSION)?;
        record.serialize_field("checks", &self.checks)?;
        record.end()
    }
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct WireResidualCheckSet {
    schema_version: u32,
    #[serde(deserialize_with = "deserialize_residual_checks")]
    checks: BTreeSet<etas_code::residual::identity::ResidualObligationRef>,
}

impl<'de> serde::Deserialize<'de> for ResidualCheckSet {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        use serde::de::Error;
        let wire = <WireResidualCheckSet as serde::Deserialize>::deserialize(deserializer)?;
        if wire.schema_version != RESIDUAL_CHECK_SCHEMA_VERSION {
            return Err(D::Error::custom("unsupported residual reference schema"));
        }
        Ok(Self {
            checks: wire.checks.into_iter().collect(),
        })
    }
}

fn deserialize_residual_checks<'de, D>(
    deserializer: D,
) -> Result<BTreeSet<etas_code::residual::identity::ResidualObligationRef>, D::Error>
where
    D: serde::Deserializer<'de>,
{
    struct Visitor;
    impl<'de> serde::de::Visitor<'de> for Visitor {
        type Value = BTreeSet<etas_code::residual::identity::ResidualObligationRef>;
        fn expecting(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            formatter.write_str("a bounded sequence of distinct residual references")
        }
        fn visit_seq<A: serde::de::SeqAccess<'de>>(
            self,
            mut access: A,
        ) -> Result<Self::Value, A::Error> {
            use serde::de::Error;
            if access
                .size_hint()
                .is_some_and(|size| size > MAX_RESIDUAL_CHECK_REFERENCES)
            {
                return Err(A::Error::custom("residual reference limit exceeded"));
            }
            let mut checks = BTreeSet::new();
            let mut substitutions = 0usize;
            while let Some(check) =
                access.next_element::<etas_code::residual::identity::ResidualObligationRef>()?
            {
                if checks.len() >= MAX_RESIDUAL_CHECK_REFERENCES {
                    return Err(A::Error::custom("residual reference limit exceeded"));
                }
                substitutions = substitutions
                    .checked_add(check.substitutions().len())
                    .ok_or_else(|| A::Error::custom("residual substitution limit exceeded"))?;
                if substitutions > MAX_RESIDUAL_TOTAL_SUBSTITUTIONS {
                    return Err(A::Error::custom("residual substitution limit exceeded"));
                }
                if !checks.insert(check) {
                    return Err(A::Error::custom("duplicate residual reference"));
                }
            }
            Ok(checks)
        }
    }
    deserializer.deserialize_seq(Visitor)
}

impl PartialOrder for EffectSummary {
    fn less_equal(&self, other: &Self) -> bool {
        self.default_behavior.as_ref().is_none_or(|behavior| {
            other
                .default_behavior
                .as_ref()
                .is_some_and(|other| behavior.less_equal(other))
        }) && (self.exits.is_none() || self.exits == other.exits)
            && self.handler_requests.less_equal(&other.handler_requests)
            && row_less_equal(&self.escaping_effects, &other.escaping_effects)
            && row_less_equal(
                self.direct_escaping_effects(),
                other.direct_escaping_effects(),
            )
            && self.default_handler_effects.as_ref().is_none_or(|effects| {
                effects.handlers.iter().all(|handler| {
                    other.default_handler_effects.as_ref().is_some_and(|other| {
                        other.handlers.iter().any(|candidate| {
                            candidate.action == handler.action
                                && row_less_equal(&handler.produced, &candidate.produced)
                        })
                    })
                })
            })
            && row_less_equal(&self.requested_actions, &other.requested_actions)
            && row_less_equal(&self.default_actions, &other.default_actions)
            && row_less_equal(&self.handled_actions, &other.handled_actions)
            && self.action_trace.less_equal(&other.action_trace)
            && self.residual_checks.less_equal(&other.residual_checks)
            && requirement_set_less_equal(
                &self.trace_spec_obligations,
                &other.trace_spec_obligations,
            )
            && requirement_set_less_equal(&self.requirements, &other.requirements)
            && self.determinism <= other.determinism
            && match (self.independent_determinism, other.independent_determinism) {
                (Some(left), Some(right)) => left <= right,
                (_, None) => true,
                (None, Some(_)) => false,
            }
            && self.support.less_equal(&other.support)
    }
}

fn row_less_equal(left: &EffectRow, right: &EffectRow) -> bool {
    left.effects.is_subset(&right.effects)
        && match (left.open, right.open) {
            (None, Some(_)) => true,
            (None, None) => true,
            (Some(left), Some(right)) => left == right,
            (Some(_), None) => false,
        }
}

fn requirement_set_less_equal(left: &RequirementSet, right: &RequirementSet) -> bool {
    left.iter().all(|fact| right.contains(fact))
}

impl ActionTraceDomain {
    fn less_equal(&self, other: &Self) -> bool {
        self == other || matches!(self, Self::Empty)
    }
}

impl ResidualCheckSet {
    fn less_equal(&self, other: &Self) -> bool {
        self.checks.is_subset(&other.checks)
    }
}

impl JoinSemiLattice for EffectSummary {
    fn bottom() -> Self {
        Self::default()
    }

    fn join_assign(&mut self, other: &Self) -> bool {
        self.join_summary(other)
    }
}

#[derive(
    Clone,
    Copy,
    Debug,
    Default,
    PartialEq,
    Eq,
    PartialOrd,
    Ord,
    serde::Serialize,
    serde::Deserialize,
    etas_core::RetainedSize,
)]
pub enum Determinism {
    #[default]
    Deterministic,
    RuntimeMediated,
    NonDeterministic,
}

impl Determinism {
    pub fn join_assign(&mut self, other: &Self) -> bool {
        let joined = (*self).max(*other);
        let changed = joined != *self;
        *self = joined;
        changed
    }
}

#[derive(
    Clone,
    Debug,
    Default,
    PartialEq,
    Eq,
    serde::Serialize,
    serde::Deserialize,
    etas_core::RetainedSize,
)]
pub enum InterpreterSupport {
    #[default]
    LocalOnly,
    RequiresHost(HostRequirementSet),
    RequiresInterpreterOrchestration(InterpreterOrchestrationRequirementSet),
    Rejected(FrontendRejectionReason),
}

impl From<RuntimeRequirementReason> for InterpreterSupport {
    fn from(reason: RuntimeRequirementReason) -> Self {
        match reason {
            RuntimeRequirementReason::Agentic => {
                Self::RequiresHost(HostRequirementSet::one(HostRequirementKind::Agentic))
            }
            RuntimeRequirementReason::ToolCall => {
                Self::RequiresHost(HostRequirementSet::one(HostRequirementKind::ToolCall))
            }
            RuntimeRequirementReason::HostAuthority => {
                Self::RequiresHost(HostRequirementSet::one(HostRequirementKind::HostAuthority))
            }
            RuntimeRequirementReason::DurableMemory => {
                Self::RequiresHost(HostRequirementSet::one(HostRequirementKind::DurableMemory))
            }
            RuntimeRequirementReason::Approval => {
                Self::RequiresHost(HostRequirementSet::one(HostRequirementKind::Approval))
            }
            RuntimeRequirementReason::Checkpoint => Self::RequiresInterpreterOrchestration(
                InterpreterOrchestrationRequirementSet::feature(InterpreterFeatureKind::Checkpoint),
            ),
            RuntimeRequirementReason::Time => {
                Self::RequiresHost(HostRequirementSet::one(HostRequirementKind::Time))
            }
            RuntimeRequirementReason::Network => {
                Self::RequiresHost(HostRequirementSet::one(HostRequirementKind::Network))
            }
            RuntimeRequirementReason::Tcp => {
                Self::RequiresHost(HostRequirementSet::one(HostRequirementKind::Tcp))
            }
            RuntimeRequirementReason::Stream => {
                Self::RequiresHost(HostRequirementSet::one(HostRequirementKind::Stream))
            }
            RuntimeRequirementReason::Tls => {
                Self::RequiresHost(HostRequirementSet::one(HostRequirementKind::Tls))
            }
            RuntimeRequirementReason::Browser => {
                Self::RequiresHost(HostRequirementSet::one(HostRequirementKind::Browser))
            }
            RuntimeRequirementReason::Console => {
                Self::RequiresHost(HostRequirementSet::one(HostRequirementKind::Console))
            }
            RuntimeRequirementReason::FileIO => {
                Self::RequiresHost(HostRequirementSet::one(HostRequirementKind::FileIO))
            }
            RuntimeRequirementReason::Command => {
                Self::RequiresHost(HostRequirementSet::one(HostRequirementKind::Command))
            }
            RuntimeRequirementReason::SecretAccess => {
                Self::RequiresHost(HostRequirementSet::one(HostRequirementKind::SecretAccess))
            }
            RuntimeRequirementReason::Compiler => {
                Self::RequiresHost(HostRequirementSet::one(HostRequirementKind::Compiler))
            }
            RuntimeRequirementReason::Clipboard => {
                Self::RequiresHost(HostRequirementSet::one(HostRequirementKind::Clipboard))
            }
            RuntimeRequirementReason::Ui => {
                Self::RequiresHost(HostRequirementSet::one(HostRequirementKind::Ui))
            }
            RuntimeRequirementReason::Notification => {
                Self::RequiresHost(HostRequirementSet::one(HostRequirementKind::Notification))
            }
            RuntimeRequirementReason::RuntimeHandler => Self::RequiresInterpreterOrchestration(
                InterpreterOrchestrationRequirementSet::feature(
                    InterpreterFeatureKind::EffectHandler,
                ),
            ),
            RuntimeRequirementReason::TaskScheduler => Self::RequiresInterpreterOrchestration(
                InterpreterOrchestrationRequirementSet::feature(
                    InterpreterFeatureKind::TaskScheduler,
                ),
            ),
        }
    }
}

impl RuntimeRequirementReason {
    pub fn host_requirement_kind(&self) -> Option<HostRequirementKind> {
        match self {
            Self::Agentic => Some(HostRequirementKind::Agentic),
            Self::ToolCall => Some(HostRequirementKind::ToolCall),
            Self::HostAuthority => Some(HostRequirementKind::HostAuthority),
            Self::DurableMemory => Some(HostRequirementKind::DurableMemory),
            Self::Approval => Some(HostRequirementKind::Approval),
            Self::Time => Some(HostRequirementKind::Time),
            Self::Network => Some(HostRequirementKind::Network),
            Self::Tcp => Some(HostRequirementKind::Tcp),
            Self::Stream => Some(HostRequirementKind::Stream),
            Self::Tls => Some(HostRequirementKind::Tls),
            Self::Browser => Some(HostRequirementKind::Browser),
            Self::Console => Some(HostRequirementKind::Console),
            Self::FileIO => Some(HostRequirementKind::FileIO),
            Self::Command => Some(HostRequirementKind::Command),
            Self::SecretAccess => Some(HostRequirementKind::SecretAccess),
            Self::Compiler => Some(HostRequirementKind::Compiler),
            Self::Clipboard => Some(HostRequirementKind::Clipboard),
            Self::Ui => Some(HostRequirementKind::Ui),
            Self::Notification => Some(HostRequirementKind::Notification),
            Self::Checkpoint | Self::RuntimeHandler | Self::TaskScheduler => None,
        }
    }
}

impl InterpreterSupport {
    pub(crate) fn less_equal(&self, other: &Self) -> bool {
        match (self, other) {
            (left, right) if left == right => true,
            (Self::LocalOnly, _) => true,
            (_, Self::Rejected(_)) => true,
            (Self::Rejected(_), _) => false,
            (Self::RequiresHost(left), Self::RequiresHost(right)) => {
                left.kinds.is_subset(&right.kinds)
            }
            (Self::RequiresHost(left), Self::RequiresInterpreterOrchestration(right)) => {
                left.kinds.is_subset(&right.host.kinds)
            }
            (
                Self::RequiresInterpreterOrchestration(left),
                Self::RequiresInterpreterOrchestration(right),
            ) => {
                left.host.kinds.is_subset(&right.host.kinds)
                    && left.features.kinds.is_subset(&right.features.kinds)
            }
            (Self::RequiresInterpreterOrchestration(_), Self::RequiresHost(_)) => false,
            (Self::RequiresHost(_), Self::LocalOnly)
            | (Self::RequiresInterpreterOrchestration(_), Self::LocalOnly) => false,
        }
    }

    pub fn without_host_requirements(&self, removed: &[HostRequirementKind]) -> Self {
        match self {
            Self::RequiresHost(host) => {
                let mut host = host.clone();
                for kind in removed {
                    host.kinds.remove(kind);
                }
                if host.kinds.is_empty() {
                    Self::LocalOnly
                } else {
                    Self::RequiresHost(host)
                }
            }
            Self::RequiresInterpreterOrchestration(requirements) => {
                let mut requirements = requirements.clone();
                for kind in removed {
                    requirements.host.kinds.remove(kind);
                }
                if requirements.host.kinds.is_empty() && requirements.features.kinds.is_empty() {
                    Self::LocalOnly
                } else {
                    Self::RequiresInterpreterOrchestration(requirements)
                }
            }
            Self::LocalOnly | Self::Rejected(_) => self.clone(),
        }
    }

    pub fn join_assign(&mut self, other: &Self) -> bool {
        let joined = match (&*self, other) {
            (Self::Rejected(reason), _) | (_, Self::Rejected(reason)) => {
                Self::Rejected(reason.clone())
            }
            (
                Self::RequiresInterpreterOrchestration(left),
                Self::RequiresInterpreterOrchestration(right),
            ) => Self::RequiresInterpreterOrchestration(left.joined(right)),
            (Self::RequiresInterpreterOrchestration(requirements), Self::RequiresHost(host))
            | (Self::RequiresHost(host), Self::RequiresInterpreterOrchestration(requirements)) => {
                Self::RequiresInterpreterOrchestration(requirements.with_host(host))
            }
            (Self::RequiresInterpreterOrchestration(requirements), Self::LocalOnly)
            | (Self::LocalOnly, Self::RequiresInterpreterOrchestration(requirements)) => {
                Self::RequiresInterpreterOrchestration(requirements.clone())
            }
            (Self::RequiresHost(left), Self::RequiresHost(right)) => {
                Self::RequiresHost(left.joined(right))
            }
            (Self::RequiresHost(host), Self::LocalOnly)
            | (Self::LocalOnly, Self::RequiresHost(host)) => Self::RequiresHost(host.clone()),
            (Self::LocalOnly, Self::LocalOnly) => Self::LocalOnly,
        };
        let changed = joined != *self;
        *self = joined;
        changed
    }
}

#[derive(
    Clone,
    Debug,
    Default,
    PartialEq,
    Eq,
    serde::Serialize,
    serde::Deserialize,
    etas_core::RetainedSize,
)]
pub struct HostRequirementSet {
    pub kinds: BTreeSet<HostRequirementKind>,
}

impl HostRequirementSet {
    pub fn one(kind: HostRequirementKind) -> Self {
        Self {
            kinds: BTreeSet::from([kind]),
        }
    }

    pub fn joined(&self, other: &Self) -> Self {
        let mut kinds = self.kinds.clone();
        kinds.extend(other.kinds.iter().cloned());
        Self { kinds }
    }
}

#[derive(
    Clone,
    Debug,
    Default,
    PartialEq,
    Eq,
    serde::Serialize,
    serde::Deserialize,
    etas_core::RetainedSize,
)]
pub struct InterpreterFeatureSet {
    pub kinds: BTreeSet<InterpreterFeatureKind>,
}

impl InterpreterFeatureSet {
    pub fn one(kind: InterpreterFeatureKind) -> Self {
        Self {
            kinds: BTreeSet::from([kind]),
        }
    }

    pub fn joined(&self, other: &Self) -> Self {
        let mut kinds = self.kinds.clone();
        kinds.extend(other.kinds.iter().cloned());
        Self { kinds }
    }
}

#[derive(
    Clone,
    Debug,
    Default,
    PartialEq,
    Eq,
    serde::Serialize,
    serde::Deserialize,
    etas_core::RetainedSize,
)]
pub struct InterpreterOrchestrationRequirementSet {
    pub host: HostRequirementSet,
    pub features: InterpreterFeatureSet,
}

impl InterpreterOrchestrationRequirementSet {
    pub fn feature(kind: InterpreterFeatureKind) -> Self {
        Self {
            host: HostRequirementSet::default(),
            features: InterpreterFeatureSet::one(kind),
        }
    }

    pub fn with_host(&self, host: &HostRequirementSet) -> Self {
        Self {
            host: self.host.joined(host),
            features: self.features.clone(),
        }
    }

    pub fn joined(&self, other: &Self) -> Self {
        Self {
            host: self.host.joined(&other.host),
            features: self.features.joined(&other.features),
        }
    }
}

#[derive(
    Clone,
    Copy,
    Debug,
    PartialEq,
    Eq,
    PartialOrd,
    Ord,
    serde::Serialize,
    serde::Deserialize,
    etas_core::RetainedSize,
)]
pub enum HostRequirementKind {
    Agentic,
    ToolCall,
    HostAuthority,
    DurableMemory,
    Approval,
    Checkpoint,
    Time,
    Network,
    Tcp,
    Stream,
    Tls,
    Browser,
    Console,
    FileIO,
    Command,
    SecretAccess,
    Compiler,
    Clipboard,
    Ui,
    Notification,
}

#[derive(
    Clone,
    Copy,
    Debug,
    PartialEq,
    Eq,
    PartialOrd,
    Ord,
    serde::Serialize,
    serde::Deserialize,
    etas_core::RetainedSize,
)]
pub enum InterpreterFeatureKind {
    EffectHandler,
    Resume,
    Retry,
    Checkpoint,
    WorkflowOrchestration,
    TaskScheduler,
}

#[derive(
    Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub enum RuntimeRequirementReason {
    Agentic,
    ToolCall,
    HostAuthority,
    DurableMemory,
    Approval,
    Checkpoint,
    Time,
    Network,
    Tcp,
    Stream,
    Tls,
    Browser,
    Console,
    FileIO,
    Command,
    SecretAccess,
    Compiler,
    RuntimeHandler,
    TaskScheduler,
    Clipboard,
    Ui,
    Notification,
}

#[derive(
    Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub enum FrontendRejectionReason {
    UnresolvedEffect,
    UnsupportedHandler,
    EscapedEffect,
    MissingRequirement,
}

#[cfg(test)]
mod tests {
    use etas_core::{SourceId, Span, TextSize};

    use super::ActionTraceDomain;

    #[test]
    fn independently_built_shared_traces_compare_as_graphs() {
        fn graph() -> ActionTraceDomain {
            let mut trace = ActionTraceDomain::TaskAwait {
                task_site: etas_hir::HirExprId(1),
            };
            for _ in 0..24 {
                trace = ActionTraceDomain::Parallel(vec![trace.clone(), trace]).shared();
            }
            trace
        }
        use std::hash::{Hash, Hasher};
        let left = graph();
        let right = graph();
        assert!(left == right);
        let fingerprint = |trace: &ActionTraceDomain| {
            let mut hasher = std::collections::hash_map::DefaultHasher::new();
            trace.hash(&mut hasher);
            hasher.finish()
        };
        assert_eq!(fingerprint(&left), fingerprint(&right));
    }

    #[test]
    fn residual_references_roundtrip_and_reject_legacy_or_duplicate_data() {
        use etas_code::{
            CodeFingerprint,
            residual::identity::{
                GenericArgumentIdentity, GenericParameterId, ObligationId, ResidualObligationRef,
            },
        };
        use std::collections::{BTreeMap, BTreeSet};
        let fp = |byte| CodeFingerprint::from_bytes([byte; 32]);
        let reference = ResidualObligationRef::new(
            ObligationId::from_canonical_fingerprint(fp(1)),
            BTreeMap::from([(
                GenericParameterId::from_canonical_fingerprint(fp(2)),
                GenericArgumentIdentity::Type(fp(3)),
            )]),
        )
        .unwrap();
        let mut checks = super::ResidualCheckSet::default();
        assert!(checks.insert(reference));
        let encoded = bincode::serde::encode_to_vec(&checks, bincode::config::standard()).unwrap();
        let (decoded, consumed): (super::ResidualCheckSet, usize) =
            bincode::serde::decode_from_slice(&encoded, bincode::config::standard()).unwrap();
        assert_eq!(consumed, encoded.len());
        assert_eq!(decoded, checks);
        let json = serde_json::to_value(&checks).unwrap();
        let decoded_json: super::ResidualCheckSet = serde_json::from_value(json.clone()).unwrap();
        assert_eq!(decoded_json, checks);
        let mut duplicated_substitution = json;
        let substitutions = duplicated_substitution["checks"][0]["substitutions"]
            .as_array_mut()
            .unwrap();
        substitutions.push(substitutions[0].clone());
        assert!(
            serde_json::from_value::<super::ResidualCheckSet>(duplicated_substitution).is_err()
        );
        let old =
            bincode::serde::encode_to_vec(BTreeSet::<String>::new(), bincode::config::standard())
                .unwrap();
        assert!(
            bincode::serde::decode_from_slice::<super::ResidualCheckSet, _>(
                &old,
                bincode::config::standard()
            )
            .is_err()
        );
        assert!(
            serde_json::from_value::<super::ResidualCheckSet>(
                serde_json::json!({"schema_version": 0, "checks": []})
            )
            .is_err()
        );
        assert!(
            serde_json::from_value::<super::ResidualCheckSet>(
                serde_json::json!({"checks": ["legacy"]})
            )
            .is_err()
        );

        let empty_ref = ResidualObligationRef::new(
            ObligationId::from_canonical_fingerprint(fp(4)),
            BTreeMap::new(),
        )
        .unwrap();
        let duplicate = serde_json::to_value(empty_ref).unwrap();
        assert!(
            serde_json::from_value::<super::ResidualCheckSet>(
                serde_json::json!({"schema_version": 1, "checks": [duplicate.clone(), duplicate]})
            )
            .is_err()
        );

        #[derive(serde::Serialize)]
        struct WireReference {
            obligation: ObligationId,
            substitutions: Vec<(GenericParameterId, GenericArgumentIdentity)>,
        }
        let pair = (
            GenericParameterId::from_canonical_fingerprint(fp(6)),
            GenericArgumentIdentity::Type(fp(7)),
        );
        let wire = WireReference {
            obligation: ObligationId::from_canonical_fingerprint(fp(5)),
            substitutions: vec![pair, pair],
        };
        let bytes = bincode::serde::encode_to_vec(wire, bincode::config::standard()).unwrap();
        assert!(
            bincode::serde::decode_from_slice::<ResidualObligationRef, _>(
                &bytes,
                bincode::config::standard()
            )
            .is_err()
        );
    }

    #[test]
    fn oversized_residual_reference_sets_cannot_be_encoded() {
        use etas_code::{
            CodeFingerprint,
            residual::identity::{ObligationId, ResidualObligationRef},
        };
        let mut checks = super::ResidualCheckSet::default();
        for index in 0..=super::MAX_RESIDUAL_CHECK_REFERENCES {
            let mut bytes = [0u8; 32];
            bytes[..8].copy_from_slice(&(index as u64).to_le_bytes());
            checks.insert(
                ResidualObligationRef::new(
                    ObligationId::from_canonical_fingerprint(CodeFingerprint::from_bytes(bytes)),
                    Default::default(),
                )
                .unwrap(),
            );
        }
        assert!(bincode::serde::encode_to_vec(&checks, bincode::config::standard()).is_err());
    }

    #[test]
    fn residual_reference_substitution_budget_is_aggregate_and_symmetric() {
        use etas_code::{
            CodeFingerprint,
            residual::identity::{
                GenericArgumentIdentity, GenericParameterId, MAX_RESIDUAL_REFERENCE_SUBSTITUTIONS,
                ObligationId, ResidualObligationRef,
            },
        };
        use std::collections::BTreeMap;
        let fingerprint = |index: usize| {
            let mut bytes = [0u8; 32];
            bytes[..8].copy_from_slice(&(index as u64).to_le_bytes());
            CodeFingerprint::from_bytes(bytes)
        };
        let substitutions = (0..MAX_RESIDUAL_REFERENCE_SUBSTITUTIONS)
            .map(|index| {
                (
                    GenericParameterId::from_canonical_fingerprint(fingerprint(index)),
                    GenericArgumentIdentity::Type(fingerprint(index)),
                )
            })
            .collect::<BTreeMap<_, _>>();
        let at_limit =
            super::MAX_RESIDUAL_TOTAL_SUBSTITUTIONS / MAX_RESIDUAL_REFERENCE_SUBSTITUTIONS;
        let mut checks = super::ResidualCheckSet::default();
        for index in 0..at_limit {
            checks.insert(
                ResidualObligationRef::new(
                    ObligationId::from_canonical_fingerprint(fingerprint(index)),
                    substitutions.clone(),
                )
                .unwrap(),
            );
        }
        let encoded = bincode::serde::encode_to_vec(&checks, bincode::config::standard()).unwrap();
        let (decoded, consumed): (super::ResidualCheckSet, usize) =
            bincode::serde::decode_from_slice(&encoded, bincode::config::standard()).unwrap();
        assert_eq!(consumed, encoded.len());
        assert_eq!(decoded, checks);
        checks.insert(
            ResidualObligationRef::new(
                ObligationId::from_canonical_fingerprint(fingerprint(at_limit)),
                substitutions,
            )
            .unwrap(),
        );
        assert!(bincode::serde::encode_to_vec(&checks, bincode::config::standard()).is_err());
        #[derive(serde::Serialize)]
        struct Wire<'a> {
            schema_version: u32,
            checks: Vec<&'a ResidualObligationRef>,
        }
        let wire = Wire {
            schema_version: super::RESIDUAL_CHECK_SCHEMA_VERSION,
            checks: checks.iter().collect(),
        };
        let encoded = bincode::serde::encode_to_vec(wire, bincode::config::standard()).unwrap();
        assert!(
            bincode::serde::decode_from_slice::<super::ResidualCheckSet, _>(
                &encoded,
                bincode::config::standard()
            )
            .is_err()
        );
    }

    #[test]
    fn widening_keeps_distinct_parameter_identities_with_the_same_name_and_span() {
        let call = |symbol| ActionTraceDomain::ParameterCall {
            target: super::ParameterCallTarget::Native(etas_hir::SymbolId(symbol)).into(),
            parameter: "f".into(),
            span: Span::empty(SourceId(7), TextSize(11)),
        };
        let trace = ActionTraceDomain::Seq(vec![call(1), call(2), call(1)]).widened();
        let ActionTraceDomain::Widened {
            parameter_calls, ..
        } = trace
        else {
            panic!("widened parameter trace expected");
        };
        assert_eq!(parameter_calls.len(), 2);
        assert_ne!(parameter_calls[0].target, parameter_calls[1].target);
    }

    #[test]
    fn fixpoint_stabilization_keeps_regular_parameter_calls_ordered() {
        let trace = ActionTraceDomain::Repeat(Box::new(ActionTraceDomain::ParameterCall {
            target: super::ParameterCallTarget::Native(etas_hir::SymbolId(3)).into(),
            parameter: "f".into(),
            span: Span::empty(SourceId(7), TextSize(11)),
        }));
        let previous = ActionTraceDomain::Repeat(Box::new(ActionTraceDomain::Empty));
        assert_eq!(trace.clone().stabilize_for_fixpoint(Some(&previous)), trace);
        assert_eq!(trace.parameter_calls()[0].parameter, "f");
    }

    #[test]
    fn one_hundred_operations_keep_their_sequence_positions() {
        let parts = (0..100)
            .map(|position| ActionTraceDomain::ParameterCall {
                target: super::ParameterCallTarget::Native(etas_hir::SymbolId(position)).into(),
                parameter: format!("operation_{position}"),
                span: Span::empty(SourceId(7), TextSize(position)),
            })
            .collect::<Vec<_>>();
        let mut trace = ActionTraceDomain::Empty;
        for part in &parts {
            trace.seq_assign(part.clone());
        }
        assert_eq!(
            trace.stabilize_for_fixpoint(None),
            ActionTraceDomain::Seq(parts)
        );
    }
}
