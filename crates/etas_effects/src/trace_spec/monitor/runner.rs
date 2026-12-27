use super::graph::{Node, NodeId, TraceGraph};
use std::collections::{BTreeMap, BTreeSet};

use etas_code::residual::monitor::{
    PriorEvidenceLabel, PriorEvidenceState, compile_prior_evidence,
};
use etas_utils::automaton::{ProductAutomaton, ProductState, ProductStepLimits, SymbolicAutomaton};

use crate::{ActionEvent, ActionTraceDomain, EffectRegistry, EffectSet};

use crate::trace_spec::model::TraceSpecPattern;

use super::matcher::{TraceObservation, TraceSpecMatcher};

#[derive(Clone, Copy, Debug, PartialEq, Eq, etas_core::RetainedSize)]
pub enum TemporalMonitorResult {
    Satisfied,
    Violation,
    /// Relevant ordering is known, but an action request cannot prove
    /// the outcome, correlation or provenance of the required evidence.
    NeedsOutcomeEvidence,
    Unknown,
}

pub fn require_before(
    trace: &ActionTraceDomain,
    guard: &TraceSpecPattern,
    target: &TraceSpecPattern,
    registry: &EffectRegistry,
    types: &etas_types::TypeOutput,
) -> TemporalMonitorResult {
    super::TemporalMonitorCache::new(registry, types).require_before(trace, guard, target)
}

#[derive(Default)]
pub(super) struct TransitionCache {
    rows: BTreeMap<(NodeId, AbstractState), TraceRun>,
    dependents: BTreeMap<(NodeId, AbstractState), BTreeSet<(NodeId, AbstractState)>>,
    pending: BTreeSet<(NodeId, AbstractState)>,
    current: Option<(NodeId, AbstractState)>,
}

pub(super) fn require_before_graph(
    graph: &TraceGraph,
    root: NodeId,
    guard: &TraceSpecPattern,
    target: &TraceSpecPattern,
    registry: &EffectRegistry,
    types: &etas_types::TypeOutput,
    transitions: &mut TransitionCache,
) -> TemporalMonitorResult {
    let monitor = SingleComponentMonitor::new(compile_prior_evidence(guard, target), guard, target);
    let result = monitor.run_graph(
        graph,
        root,
        registry,
        types,
        transitions,
        |state| matches!(state, PriorEvidenceState::Rejected),
        |actions| {
            actions.iter().any(|action| {
                target.may_match_effect(action, registry, types)
                    || guard.may_match_effect(action, registry, types)
            })
        },
    );
    // Request order cannot establish an accepted, correlated credential outcome.
    if result == TemporalMonitorResult::Satisfied
        && graph.nodes[root]
            .actions
            .iter()
            .any(|action| target.matches_effect(action, registry, types))
    {
        TemporalMonitorResult::NeedsOutcomeEvidence
    } else {
        result
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct AbstractState {
    monitor: ProductState<u8, PriorEvidenceState>,
    prior_guard_request: bool,
}

struct SingleComponentMonitor<'a> {
    product: ProductAutomaton<u8, PriorEvidenceState, PriorEvidenceLabel<TraceSpecPattern>>,
    guard: &'a TraceSpecPattern,
    target: &'a TraceSpecPattern,
}

impl<'a> SingleComponentMonitor<'a> {
    fn new(
        automaton: SymbolicAutomaton<PriorEvidenceState, PriorEvidenceLabel<TraceSpecPattern>>,
        guard: &'a TraceSpecPattern,
        target: &'a TraceSpecPattern,
    ) -> Self {
        let mut product = ProductAutomaton::new();
        product.insert(0, automaton);
        Self {
            product,
            guard,
            target,
        }
    }

    #[cfg(test)]
    fn run(
        &self,
        trace: &ActionTraceDomain,
        registry: &EffectRegistry,
        types: &etas_types::TypeOutput,
        final_rejects: impl Fn(PriorEvidenceState) -> bool,
        unknown_needs_order: impl Fn(&EffectSet) -> bool,
    ) -> TemporalMonitorResult {
        let mut graph = TraceGraph::default();
        let root = graph.compile(trace);
        self.run_graph(
            &graph,
            root,
            registry,
            types,
            &mut TransitionCache::default(),
            final_rejects,
            unknown_needs_order,
        )
    }

    fn run_graph(
        &self,
        graph: &TraceGraph,
        root: NodeId,
        registry: &EffectRegistry,
        types: &etas_types::TypeOutput,
        transitions: &mut TransitionCache,
        final_rejects: impl Fn(PriorEvidenceState) -> bool,
        unknown_needs_order: impl Fn(&EffectSet) -> bool,
    ) -> TemporalMonitorResult {
        let states = BTreeSet::from([AbstractState {
            monitor: self.product.initial_state(),
            prior_guard_request: false,
        }]);
        let matcher = TraceSpecMatcher { registry, types };
        self.run_states(
            graph,
            root,
            states.clone(),
            &matcher,
            &unknown_needs_order,
            transitions,
        );
        // Rows range over a fixed finite product state space. Recursive calls
        // read the current relation, register their dependency, and are revisited
        // only when that relation gains a transition or a possible violation.
        while let Some(key) = transitions.pending.pop_first() {
            transitions.current = Some(key.clone());
            let row = self.run_node(
                graph,
                key.0,
                BTreeSet::from([key.1.clone()]),
                &matcher,
                &unknown_needs_order,
                transitions,
            );
            transitions.current = None;
            let previous = transitions
                .rows
                .get(&key)
                .expect("scheduled transition row");
            let joined = previous.join(&row);
            if &joined != previous {
                transitions.rows.insert(key.clone(), joined);
                transitions.pending.extend(
                    transitions
                        .dependents
                        .get(&key)
                        .into_iter()
                        .flatten()
                        .cloned(),
                );
            }
        }
        match self.run_states(
            graph,
            root,
            states,
            &matcher,
            &unknown_needs_order,
            transitions,
        ) {
            TraceRun::Violation => TemporalMonitorResult::Violation,
            TraceRun::States { states, incomplete } => {
                if states
                    .iter()
                    .any(|state| component_state(&state.monitor).is_some_and(&final_rejects))
                {
                    TemporalMonitorResult::Violation
                } else if incomplete {
                    TemporalMonitorResult::Unknown
                } else {
                    TemporalMonitorResult::Satisfied
                }
            }
        }
    }

    fn run_states(
        &self,
        _graph: &TraceGraph,
        node: NodeId,
        states: BTreeSet<AbstractState>,
        _matcher: &TraceSpecMatcher<'_>,
        _unknown_needs_order: &impl Fn(&EffectSet) -> bool,
        cache: &mut TransitionCache,
    ) -> TraceRun {
        let mut joined = BTreeSet::new();
        let mut incomplete = false;
        for state in states {
            let key = (node, state.clone());
            if let Some(parent) = &cache.current {
                cache
                    .dependents
                    .entry(key.clone())
                    .or_default()
                    .insert(parent.clone());
            }
            let result = cache
                .rows
                .entry(key.clone())
                .or_insert_with(|| {
                    cache.pending.insert(key);
                    TraceRun::known(BTreeSet::new())
                })
                .clone();
            match result {
                TraceRun::Violation => return TraceRun::Violation,
                TraceRun::States {
                    states,
                    incomplete: unknown,
                } => {
                    joined.extend(states);
                    incomplete |= unknown;
                }
            }
        }
        TraceRun::States {
            states: joined,
            incomplete,
        }
    }

    fn run_node(
        &self,
        graph: &TraceGraph,
        node: NodeId,
        states: BTreeSet<AbstractState>,
        matcher: &TraceSpecMatcher<'_>,
        unknown_needs_order: &impl Fn(&EffectSet) -> bool,
        cache: &mut TransitionCache,
    ) -> TraceRun {
        let stored = &graph.nodes[node];
        match &stored.node {
            Node::Leaf(ActionTraceDomain::Empty | ActionTraceDomain::TaskAwait { .. }) => {
                TraceRun::known(states)
            }
            Node::Leaf(ActionTraceDomain::Event(event)) => self.step_event(states, event, matcher),
            Node::Leaf(ActionTraceDomain::ParameterCall { .. }) => TraceRun::unknown(),
            Node::Leaf(ActionTraceDomain::Recursive { .. }) | Node::Equation(None) => {
                TraceRun::unknown()
            }
            Node::Equation(Some(body)) => {
                self.run_states(graph, *body, states, matcher, unknown_needs_order, cache)
            }
            Node::Leaf(ActionTraceDomain::UnknownOrder(_) | ActionTraceDomain::Widened { .. })
            | Node::Parallel(_)
            | Node::TaskStart { .. } => {
                if stored.parameter_calls || unknown_needs_order(&stored.actions) {
                    TraceRun::unknown()
                } else {
                    TraceRun::known(states)
                }
            }
            Node::DefaultHandler { body, .. } => {
                self.run_states(graph, *body, states, matcher, unknown_needs_order, cache)
            }
            Node::Seq(parts) => {
                let mut current = states;
                let mut incomplete = false;
                for part in parts {
                    match self.run_states(
                        graph,
                        *part,
                        current,
                        matcher,
                        unknown_needs_order,
                        cache,
                    ) {
                        TraceRun::Violation => return TraceRun::Violation,
                        TraceRun::States {
                            states,
                            incomplete: unknown,
                        } => {
                            current = states;
                            incomplete |= unknown;
                        }
                    }
                }
                TraceRun::States {
                    states: current,
                    incomplete,
                }
            }
            Node::Choice(parts) => {
                if parts.is_empty() {
                    return TraceRun::unknown();
                }
                let mut joined = BTreeSet::new();
                let mut incomplete = false;
                for part in parts {
                    match self.run_states(
                        graph,
                        *part,
                        states.clone(),
                        matcher,
                        unknown_needs_order,
                        cache,
                    ) {
                        TraceRun::Violation => return TraceRun::Violation,
                        TraceRun::States {
                            states,
                            incomplete: unknown,
                        } => {
                            joined.extend(states);
                            incomplete |= unknown;
                        }
                    }
                }
                TraceRun::States {
                    states: joined,
                    incomplete,
                }
            }
            Node::Repeat(body) => {
                let mut reached = states;
                let mut pending = reached.clone();
                let mut incomplete = false;
                while !pending.is_empty() {
                    match self.run_states(
                        graph,
                        *body,
                        pending,
                        matcher,
                        unknown_needs_order,
                        cache,
                    ) {
                        TraceRun::Violation => return TraceRun::Violation,
                        TraceRun::States {
                            states,
                            incomplete: unknown,
                        } => {
                            incomplete |= unknown;
                            pending = states.difference(&reached).cloned().collect();
                            reached.extend(pending.iter().cloned());
                        }
                    }
                }
                TraceRun::States {
                    states: reached,
                    incomplete,
                }
            }
            Node::Leaf(_) => unreachable!("composite trace was interned as a leaf"),
        }
    }

    fn step_event(
        &self,
        states: BTreeSet<AbstractState>,
        event: &ActionEvent,
        matcher: &TraceSpecMatcher<'_>,
    ) -> TraceRun {
        if [self.guard, self.target].iter().any(|pattern| {
            !pattern.matches_event(event, matcher.registry, matcher.types)
                && pattern.may_match_effect(&event.action, matcher.registry, matcher.types)
        }) {
            return TraceRun::unknown();
        }
        let mut next_states = BTreeSet::new();
        let mut incomplete = false;
        for state in states {
            let observation = TraceObservation {
                event,
                prior_guard_request: state.prior_guard_request,
            };
            let limits = ProductStepLimits {
                max_components: 1,
                max_product_states: 1,
                max_work: 3,
            };
            let Ok(step) = self
                .product
                .step_bounded(&state.monitor, &observation, matcher, limits)
            else {
                incomplete = true;
                continue;
            };
            if step.states.is_empty() || !step.rejecting.is_empty() {
                return TraceRun::Violation;
            }
            for next in step.states {
                if component_state(&next).is_some_and(|state| state == PriorEvidenceState::Rejected)
                {
                    return TraceRun::Violation;
                }
                next_states.insert(AbstractState {
                    monitor: next,
                    prior_guard_request: state.prior_guard_request
                        || self
                            .guard
                            .matches_event(event, matcher.registry, matcher.types),
                });
            }
        }
        TraceRun::States {
            states: next_states,
            incomplete,
        }
    }
}

#[derive(Clone, PartialEq, Eq)]
enum TraceRun {
    States {
        states: BTreeSet<AbstractState>,
        incomplete: bool,
    },
    Violation,
}

impl TraceRun {
    fn join(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Violation, _) | (_, Self::Violation) => Self::Violation,
            (
                Self::States {
                    states: left,
                    incomplete: a,
                },
                Self::States {
                    states: right,
                    incomplete: b,
                },
            ) => Self::States {
                states: left.union(right).cloned().collect(),
                incomplete: *a || *b,
            },
        }
    }
    fn known(states: BTreeSet<AbstractState>) -> Self {
        Self::States {
            states,
            incomplete: false,
        }
    }

    fn unknown() -> Self {
        Self::States {
            states: BTreeSet::new(),
            incomplete: true,
        }
    }
}

fn component_state(state: &ProductState<u8, PriorEvidenceState>) -> Option<PriorEvidenceState> {
    state.get(&0).copied()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{ActionEventSource, Effect, EffectRow, ParameterCallTarget};
    use etas_core::{SourceId, Span, TextRange, TextSize};

    #[test]
    fn recursive_ordered_equations_share_finite_spec_transfers() {
        let registry = EffectRegistry::with_standard_effects();
        let types = etas_types::TypeOutput::default();
        let guard = Effect::Action(registry.action_by_name("Console.stdin_read_line").unwrap());
        let target = Effect::Action(registry.action_by_name("Console.stdout_write").unwrap());
        let pattern = |effect| TraceSpecPattern {
            row: EffectRow::closed(EffectSet::one(effect)),
            label: String::new(),
            arg_bounds: vec![],
        };
        let guard_pattern = pattern(guard.clone());
        let target_pattern = pattern(target.clone());
        let event = |action| {
            ActionTraceDomain::Event(ActionEvent {
                action,
                span: Span::empty(SourceId(0), TextSize(0)),
                source: ActionEventSource::Perform,
            })
        };
        let id = etas_code::CodeFingerprint::of_bytes("test.recursive-order", b"f");
        // X = epsilon | A; X; B, a non-regular recursive trace language.
        let trace = ActionTraceDomain::Recursive {
            id,
            body: Some(Box::new(ActionTraceDomain::Choice(vec![
                ActionTraceDomain::Empty,
                ActionTraceDomain::Seq(vec![
                    event(guard.clone()),
                    ActionTraceDomain::Recursive { id, body: None },
                    event(target.clone()),
                ]),
            ]))),
        };
        let mut graph = TraceGraph::default();
        let root = graph.compile(&trace);
        let nodes = graph.nodes.len();
        assert_eq!(graph.compile(&trace), root);
        assert_eq!(graph.nodes.len(), nodes);
        let mut cache = TransitionCache::default();
        let check = |cache: &mut TransitionCache| {
            require_before_graph(
                &graph,
                root,
                &guard_pattern,
                &target_pattern,
                &registry,
                &types,
                cache,
            )
        };
        assert_eq!(
            check(&mut cache),
            TemporalMonitorResult::NeedsOutcomeEvidence
        );
        let rows = cache.rows.len();
        assert_eq!(
            check(&mut cache),
            TemporalMonitorResult::NeedsOutcomeEvidence
        );
        assert_eq!(cache.rows.len(), rows);
        assert!(cache.pending.is_empty());
        let invalid = ActionTraceDomain::Recursive {
            id,
            body: Some(Box::new(ActionTraceDomain::Choice(vec![
                ActionTraceDomain::Empty,
                ActionTraceDomain::Seq(vec![
                    event(target),
                    ActionTraceDomain::Recursive { id, body: None },
                    event(guard),
                ]),
            ]))),
        };
        assert_eq!(
            require_before(&invalid, &guard_pattern, &target_pattern, &registry, &types),
            TemporalMonitorResult::Violation
        );
    }

    #[test]
    fn unordered_segments_preserve_surrounding_transfers_and_handler_boundaries() {
        let registry = EffectRegistry::with_standard_effects();
        let types = etas_types::TypeOutput::default();
        let action = |name| Effect::Action(registry.action_by_name(name).unwrap());
        let guard = action("Console.stdin_read_line");
        let target = action("Console.stdout_write");
        let unrelated = EffectSet::one(action("Console.stderr_write"));
        let event = |action| {
            ActionTraceDomain::Event(ActionEvent {
                action,
                span: Span::empty(SourceId(0), TextSize(0)),
                source: ActionEventSource::Perform,
            })
        };
        let pattern = |action| TraceSpecPattern {
            row: EffectRow::closed(EffectSet::one(action)),
            label: String::new(),
            arg_bounds: vec![],
        };
        let handled = ActionTraceDomain::DefaultHandler {
            guards: unrelated.clone(),
            body: Box::new(ActionTraceDomain::Widened {
                actions: unrelated.clone(),
                parameter_calls: vec![],
            }),
        };
        let mut alternatives = ActionTraceDomain::UnknownOrder(unrelated);
        alternatives.choice_assign(handled.clone());
        let mut trace = event(guard.clone());
        trace.seq_assign(alternatives);
        trace.seq_assign(event(target.clone()));

        let ActionTraceDomain::Seq(parts) = &trace else {
            panic!("known sequence must surround the unordered segment");
        };
        assert_eq!(parts.len(), 3);
        let ActionTraceDomain::Choice(branches) = parts[1].structure() else {
            panic!("unordered alternatives must remain separate");
        };
        assert!(branches.iter().any(|branch| branch.structure() == &handled));
        assert_eq!(
            require_before(&trace, &pattern(guard), &pattern(target), &registry, &types),
            TemporalMonitorResult::NeedsOutcomeEvidence
        );
    }

    #[test]
    fn repeated_traces_use_zero_or_more_iteration_fixpoint() {
        let registry = EffectRegistry::with_standard_effects();
        let types = etas_types::TypeOutput::default();
        let guard = Effect::Action(registry.action_by_name("Console.stdin_read_line").unwrap());
        let target = Effect::Action(registry.action_by_name("Console.stdout_write").unwrap());
        let unrelated = Effect::Action(registry.action_by_name("Console.stderr_write").unwrap());
        let pattern = |action: Effect| TraceSpecPattern {
            row: EffectRow::closed(EffectSet::one(action)),
            label: String::new(),
            arg_bounds: Vec::new(),
        };
        let event = |action| {
            ActionTraceDomain::Event(ActionEvent {
                action,
                span: Span::new(SourceId(0), TextRange::new(TextSize(0), TextSize(0))),
                source: ActionEventSource::Perform,
            })
        };
        let repeat = |trace| ActionTraceDomain::Repeat(Box::new(trace));
        let check = |trace: &ActionTraceDomain| {
            require_before(
                trace,
                &pattern(guard.clone()),
                &pattern(target.clone()),
                &registry,
                &types,
            )
        };

        assert_eq!(
            check(&repeat(event(target.clone()))),
            TemporalMonitorResult::Violation
        );
        assert_eq!(
            check(&repeat(ActionTraceDomain::Seq(vec![
                event(guard.clone()),
                event(target.clone())
            ]))),
            TemporalMonitorResult::NeedsOutcomeEvidence
        );
        assert_eq!(
            check(&repeat(event(unrelated))),
            TemporalMonitorResult::Satisfied
        );
        assert_eq!(
            check(&repeat(ActionTraceDomain::Choice(vec![
                event(guard.clone()),
                event(target.clone())
            ]))),
            TemporalMonitorResult::Violation
        );
    }

    #[test]
    fn empty_product_transition_is_not_a_successful_monitor_result() {
        let registry = EffectRegistry::with_standard_effects();
        let types = etas_types::TypeOutput::default();
        let action = Effect::Action(registry.action_by_name("Console.stdout_write").unwrap());
        let guard = TraceSpecPattern {
            row: EffectRow::closed(EffectSet::one(action.clone())),
            label: String::new(),
            arg_bounds: Vec::new(),
        };
        let automaton = SymbolicAutomaton::new(
            PriorEvidenceState::Active,
            etas_utils::automaton::NoTransitionPolicy::Empty,
        );
        let monitor = SingleComponentMonitor::new(automaton, &guard, &guard);
        let trace = ActionTraceDomain::Event(ActionEvent {
            action,
            span: Span::new(SourceId(0), TextRange::new(TextSize(0), TextSize(0))),
            source: ActionEventSource::Perform,
        });
        assert_eq!(
            monitor.run(
                &trace,
                &registry,
                &types,
                |state| state == PriorEvidenceState::Rejected,
                |_| false
            ),
            TemporalMonitorResult::Violation
        );
    }

    #[test]
    fn empty_choice_is_not_proof_of_a_safe_trace() {
        assert!(!super::super::EpsilonTraceAnalysis::default().is_epsilon(
            &ActionTraceDomain::Choice(vec![
                ActionTraceDomain::Empty,
                ActionTraceDomain::Choice(vec![])
            ])
        ));
        let registry = EffectRegistry::with_standard_effects();
        let types = etas_types::TypeOutput::default();
        let pattern = |name| TraceSpecPattern {
            row: EffectRow::closed(EffectSet::one(Effect::Action(
                registry.action_by_name(name).unwrap(),
            ))),
            label: String::new(),
            arg_bounds: Vec::new(),
        };
        assert_eq!(
            require_before(
                &ActionTraceDomain::Choice(Vec::new()),
                &pattern("Console.stdin_read_line"),
                &pattern("Console.stdout_write"),
                &registry,
                &types
            ),
            TemporalMonitorResult::Unknown
        );
    }

    #[test]
    fn ordered_requests_do_not_prove_correlated_success() {
        let registry = EffectRegistry::with_standard_effects();
        let types = etas_types::TypeOutput::default();
        let action = |name| Effect::Action(registry.action_by_name(name).unwrap());
        let target_action = action("Console.stdout_write");
        let guard_action = action("Console.stdin_read_line");
        let pattern = |action: Effect| TraceSpecPattern {
            row: EffectRow::closed(EffectSet::one(action)),
            label: String::new(),
            arg_bounds: Vec::new(),
        };
        let target = pattern(target_action.clone());
        let guard = pattern(guard_action.clone());
        let event = |action| {
            ActionTraceDomain::Event(ActionEvent {
                action,
                span: Span::new(SourceId(0), TextRange::new(TextSize(0), TextSize(0))),
                source: ActionEventSource::Perform,
            })
        };

        assert_eq!(
            require_before(
                &ActionTraceDomain::Seq(vec![event(guard_action), event(target_action)]),
                &guard,
                &target,
                &registry,
                &types,
            ),
            TemporalMonitorResult::NeedsOutcomeEvidence
        );
        assert_eq!(
            require_before(
                &ActionTraceDomain::Empty,
                &guard,
                &target,
                &registry,
                &types,
            ),
            TemporalMonitorResult::Satisfied
        );

        let same_action = pattern(action("Console.stdout_write"));
        assert_eq!(
            require_before(
                &event(action("Console.stdout_write")),
                &same_action,
                &same_action,
                &registry,
                &types,
            ),
            TemporalMonitorResult::Violation,
            "an action cannot provide its own earlier evidence"
        );
    }

    #[test]
    fn static_and_concrete_prior_monitors_agree_where_evidence_is_known() {
        use etas_code::{
            CodeFingerprint, DefinitionKey, DefinitionKind, PackageKey, RevisionKey,
            contract::CanonicalEffect,
            descriptor::EffectTargetInfo,
            residual::{
                binding::{BindingLayout, BindingLayoutLimits, BorrowedBindingLimits},
                identity::{ActivationSiteId, SemanticScopeId},
                monitor::{
                    AcceptedPriorEvidence, ActionAttemptId, ConcreteActionAttempt,
                    ConcreteEvidenceLimits, ConcretePriorEvidence, EvidenceQuery, EvidenceStatus,
                    PriorEvidenceStep, ScopeInvocationId, SemanticEventCursor,
                    step_concrete_prior_evidence,
                },
                pattern::{ActionPattern, ActionPatternLimits},
            },
        };
        struct Evidence(EvidenceStatus);
        impl ConcretePriorEvidence for Evidence {
            fn query(&self, _: EvidenceQuery<'_, '_>) -> EvidenceStatus {
                self.0
            }
        }
        let registry = EffectRegistry::with_standard_effects();
        let types = etas_types::TypeOutput::default();
        let static_action = |name| Effect::Action(registry.action_by_name(name).unwrap());
        let guard_action = static_action("Console.stdin_read_line");
        let target_action = static_action("Console.stdout_write");
        let static_pattern = |action| TraceSpecPattern {
            row: EffectRow::closed(EffectSet::one(action)),
            label: String::new(),
            arg_bounds: Vec::new(),
        };
        let span = Span::new(SourceId(0), TextRange::new(TextSize(0), TextSize(0)));
        let event = |action| {
            ActionTraceDomain::Event(ActionEvent {
                action,
                span,
                source: ActionEventSource::Perform,
            })
        };
        let guard = static_pattern(guard_action.clone());
        let target = static_pattern(target_action.clone());
        assert_eq!(
            require_before(
                &event(target_action.clone()),
                &guard,
                &target,
                &registry,
                &types
            ),
            TemporalMonitorResult::Violation
        );
        assert_eq!(
            require_before(
                &ActionTraceDomain::Seq(vec![event(guard_action), event(target_action)]),
                &guard,
                &target,
                &registry,
                &types
            ),
            TemporalMonitorResult::NeedsOutcomeEvidence
        );
        let fp = CodeFingerprint::from_bytes([1; 32]);
        let owner = DefinitionKey::new(
            PackageKey::from_canonical_fingerprint(fp),
            vec!["std".into()],
            vec!["Console".into()],
            DefinitionKind::Effect,
        )
        .unwrap();
        let canonical = |name: &str| CanonicalEffect {
            target: EffectTargetInfo::Action {
                effect: owner.clone(),
                name: name.into(),
            },
            arguments: vec![],
        };
        let limits = ActionPatternLimits {
            max_selectors: 2,
            max_identity_segments: 8,
            max_identity_bytes: 80,
            max_literal_bytes: 80,
        };
        let checked_guard = ActionPattern::new(canonical("stdin_read_line"), limits).unwrap();
        let checked_target = ActionPattern::new(canonical("stdout_write"), limits).unwrap();
        let write = canonical("stdout_write");
        let bindings = Default::default();
        let layout = BindingLayout::new(
            Default::default(),
            BindingLayoutLimits {
                max_bindings: 0,
                max_projections_per_binding: 0,
                max_total_projections: 0,
            },
        )
        .unwrap();
        let attempt = ConcreteActionAttempt {
            scope: SemanticScopeId::from_canonical_fingerprint(fp),
            activation: ActivationSiteId::from_canonical_fingerprint(fp),
            revision: RevisionKey::from_canonical_fingerprint(fp),
            invocation: ScopeInvocationId::from_bytes([1; 16]),
            id: ActionAttemptId::from_bytes([2; 16]),
            cursor: SemanticEventCursor(2),
            action: &write,
            bindings: layout
                .validate_borrowed(
                    &bindings,
                    BorrowedBindingLimits {
                        max_bindings: 2,
                        max_value_bytes: 80,
                        max_total_value_bytes: 160,
                    },
                )
                .unwrap(),
        };
        let evidence_limits = ConcreteEvidenceLimits {
            pattern: limits,
            max_bindings: 2,
            max_value_bytes: 80,
        };
        for (status, expected) in [
            (EvidenceStatus::Absent, PriorEvidenceStep::Rejected),
            (EvidenceStatus::Denied, PriorEvidenceStep::Rejected),
            (
                EvidenceStatus::Accepted(AcceptedPriorEvidence {
                    scope: attempt.scope,
                    activation: attempt.activation,
                    revision: attempt.revision,
                    invocation: attempt.invocation,
                    guard_pattern: checked_guard.id(),
                    target_pattern: checked_target.id(),
                    guard_attempt: ActionAttemptId::from_bytes([3; 16]),
                    completed_at: SemanticEventCursor(1),
                }),
                PriorEvidenceStep::Active,
            ),
        ] {
            assert_eq!(
                step_concrete_prior_evidence(
                    &checked_guard,
                    &checked_target,
                    PriorEvidenceState::Active,
                    &attempt,
                    &Evidence(status),
                    evidence_limits
                ),
                Ok(expected)
            );
        }
    }

    #[test]
    fn unknown_choice_does_not_hide_a_definite_violation() {
        let registry = EffectRegistry::with_standard_effects();
        let types = etas_types::TypeOutput::default();
        let action = |name| Effect::Action(registry.action_by_name(name).unwrap());
        let target_action = action("Console.stdout_write");
        let guard_action = action("Console.stdin_read_line");
        let pattern = |action: Effect| TraceSpecPattern {
            row: EffectRow::closed(EffectSet::one(action)),
            label: String::new(),
            arg_bounds: Vec::new(),
        };
        let span = Span::new(SourceId(0), TextRange::new(TextSize(0), TextSize(0)));
        let unknown = ActionTraceDomain::ParameterCall {
            target: ParameterCallTarget::Interface(0).into(),
            parameter: "callback".to_owned(),
            span,
        };
        let violation = ActionTraceDomain::Event(ActionEvent {
            action: target_action.clone(),
            span,
            source: ActionEventSource::Perform,
        });
        for branches in [
            vec![unknown.clone(), violation.clone()],
            vec![violation.clone(), unknown.clone()],
        ] {
            assert_eq!(
                require_before(
                    &ActionTraceDomain::Choice(branches),
                    &pattern(guard_action.clone()),
                    &pattern(target_action.clone()),
                    &registry,
                    &types,
                ),
                TemporalMonitorResult::Violation
            );
        }

        assert_eq!(
            require_before(
                &ActionTraceDomain::Seq(vec![
                    ActionTraceDomain::Choice(vec![unknown.clone(), ActionTraceDomain::Empty]),
                    violation.clone(),
                ]),
                &pattern(guard_action.clone()),
                &pattern(target_action.clone()),
                &registry,
                &types,
            ),
            TemporalMonitorResult::Violation
        );

        assert_eq!(
            require_before(
                &ActionTraceDomain::Repeat(Box::new(unknown)),
                &pattern(guard_action.clone()),
                &pattern(target_action.clone()),
                &registry,
                &types,
            ),
            TemporalMonitorResult::Unknown
        );

        let repeated_guard =
            ActionTraceDomain::Repeat(Box::new(ActionTraceDomain::Event(ActionEvent {
                action: guard_action.clone(),
                span,
                source: ActionEventSource::Perform,
            })));
        assert_eq!(
            require_before(
                &ActionTraceDomain::Seq(vec![repeated_guard, violation]),
                &pattern(guard_action),
                &pattern(target_action),
                &registry,
                &types,
            ),
            TemporalMonitorResult::Violation
        );
    }
}
