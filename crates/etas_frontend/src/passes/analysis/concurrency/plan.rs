use std::collections::HashMap;

use etas_effects::{
    EffectFacts, EffectRegistry, InterpreterSupport, LimitKind, LimitValue, RequirementFact,
    TaskCallFact, TaskCallKind,
};
use etas_hir::{HirArg, HirExpr, HirExprId, HirPat, HirStmt, ResolveResult};
use etas_std::StdLimitKind;

use super::{
    AwaitSiteId, ConcurrencyFacts, ConcurrencyPlanFact, ConcurrencySiteFact,
    ContinuationTransferFact, ContinuationTransferId, SchedulingDecision, TaskAwaitFact,
    TaskBranchFact, TaskScopeFact, TaskSiteId, TaskStartFact, conflict, ownership,
};

pub(super) fn analyze(
    view: &etas_hir::HirTreeView<'_>,
    effects: &EffectFacts,
    registry: &EffectRegistry,
    types: &etas_types::TypeFacts,
    standard: &etas_std::StdRegistry,
) -> (ConcurrencyFacts, Vec<etas_core::Diagnostic>) {
    let hir = view.program();
    let mut groups = ConcurrencyFacts::default();
    let mut diagnostics = constant_limit_diagnostics(hir, types, standard, &mut groups);
    if !diagnostics.is_empty() {
        return (ConcurrencyFacts::default(), diagnostics);
    }
    let owners = ownership::task_scopes(effects.task_calls.values());
    let mut scope_facts = HashMap::new();
    let mut sites = HashMap::new();
    let mut starts = HashMap::new();
    let mut plans = HashMap::new();

    for (owner_scope, calls) in owners {
        let task_branches = ownership::task_branches(hir, effects, &calls);
        let branches = task_branches
            .iter()
            .enumerate()
            .map(|(source_index, branch)| TaskBranchFact {
                id: task_site_id(call_span(hir, branch.expr)),
                source_index,
                task_site: branch.expr,
                effects: branch.effects.clone(),
                behavior: branch.behavior.clone(),
                actions: branch.behavior.action_trace.action_set(),
                shape: branch.shape,
            })
            .collect::<Vec<_>>();
        let incomplete = task_branches.iter().any(|branch| {
            branch.incomplete
                || branch.effects.open.is_some()
                || branch.behavior.requested_actions.open.is_some()
                || branch.behavior.action_trace.has_parameter_calls()
        });
        let rejected = calls
            .iter()
            .any(|call| matches!(call.behavior.support, InterpreterSupport::Rejected(_)));
        let decision = if rejected {
            SchedulingDecision::Reject
        } else {
            conflict::scheduling_decision(&branches, registry, incomplete)
        };
        let concurrency_limit = calls
            .iter()
            .filter_map(|call| match concurrency_limit(call) {
                Ok(limit) => limit,
                Err(value) => {
                    diagnostics.push(invalid_limit(call_span(hir, call.call), value));
                    None
                }
            })
            .min();
        let scope = TaskScopeFact {
            owner_scope,
            sites: calls.iter().map(|call| call.call).collect(),
            branches: branches.clone(),
            decision: decision.clone(),
            concurrency_limit,
        };
        let stable_branches = task_branches
            .iter()
            .map(|branch| task_site_id(call_span(hir, branch.expr)))
            .collect::<Vec<_>>();
        plans.insert(
            owner_scope,
            ConcurrencyPlanFact {
                owner_scope,
                branches: stable_branches,
                decision: decision.clone(),
                concurrency_limit,
            },
        );
        for call in calls {
            let scheduling = match call.kind {
                TaskCallKind::Await | TaskCallKind::Requeue | TaskCallKind::Park => {
                    SchedulingDecision::Concurrent
                }
                _ => decision.clone(),
            };
            sites.insert(
                call.call,
                ConcurrencySiteFact {
                    kind: call.kind,
                    owner_scope,
                    decision: scheduling,
                    branches: branches.clone(),
                    concurrency_limit,
                },
            );
            if call.kind == TaskCallKind::Start {
                let span = call_span(hir, call.call);
                starts.insert(
                    call.call,
                    TaskStartFact {
                        id: task_site_id(span),
                        call: call.call,
                        owner_scope,
                        span,
                        output: call.output,
                        effects: call.effects.clone(),
                        behavior: call.behavior.clone(),
                        decision: decision.clone(),
                        concurrency_limit,
                    },
                );
            }
        }
        scope_facts.insert(owner_scope, scope);
    }

    let start_symbols = start_bindings(hir, &starts);
    let awaits = effects
        .task_calls
        .values()
        .filter(|call| call.kind == TaskCallKind::Await)
        .map(|call| {
            let span = call_span(hir, call.call);
            let task = first_argument(hir, call.call)
                .and_then(|argument| resolve_task_start(hir, argument, &starts, &start_symbols));
            (
                call.call,
                TaskAwaitFact {
                    id: await_site_id(span),
                    call: call.call,
                    owner_scope: call.owner_scope,
                    span,
                    output: call.output,
                    task,
                },
            )
        })
        .collect();
    let continuation_transfers = effects
        .continuation_transfers
        .values()
        .map(|transfer| {
            let span = call_span(hir, transfer.call);
            (
                transfer.call,
                ContinuationTransferFact {
                    id: continuation_transfer_id(span),
                    call: transfer.call,
                    binder: transfer.binder,
                    span,
                    target: transfer.target.clone(),
                },
            )
        })
        .collect();

    let (resource_callables, resource_closures) =
        super::resource::analyze(view, types, standard, effects);
    (
        ConcurrencyFacts {
            sites,
            owners: scope_facts,
            starts,
            awaits,
            continuation_transfers,
            plans,
            resource_callables,
            resource_closures,
            ..groups
        },
        diagnostics,
    )
}

fn constant_limit_diagnostics(
    hir: &etas_hir::HirProgram,
    types: &etas_types::TypeFacts,
    standard: &etas_std::StdRegistry,
    groups: &mut ConcurrencyFacts,
) -> Vec<etas_core::Diagnostic> {
    // Follow immutable aliases only. A var or a decoded array must be
    // validated in input order by the SDK at admission time.
    let mut bindings = HashMap::new();
    for (_, statement) in hir.stmts.iter() {
        if let HirStmt::Let { pat, value, .. } = statement
            && let HirPat::Binding { symbol, .. } = hir.pats[*pat]
        {
            bindings.insert(symbol, *value);
        }
    }
    let resolve = |mut id: HirExprId| {
        for _ in 0..bindings.len() {
            let HirExpr::Path(path) = &hir.exprs[id] else {
                break;
            };
            let ResolveResult::Resolved(symbol) = path.resolution else {
                break;
            };
            let Some(next) = bindings.get(&symbol) else {
                break;
            };
            id = *next;
        }
        id
    };
    let constructor = |id: HirExprId| {
        let HirExpr::Call { callee, args, .. } = &hir.exprs[id] else {
            return None;
        };
        let HirExpr::Path(path) = &hir.exprs[*callee] else {
            return None;
        };
        let ResolveResult::Resolved(symbol) = path.resolution else {
            return None;
        };
        let [arg] = args.as_slice() else { return None };
        let kind = etas_types::facts::enums::standard_limit_constructor(hir, standard, symbol)?;
        Some((kind, resolve(argument_expr(arg))))
    };
    let mut diagnostics = Vec::new();
    for (id, expr) in hir.exprs.iter() {
        let HirExpr::Call { callee, args, .. } = expr else {
            continue;
        };
        if let Some((StdLimitKind::Concurrency, value)) = constructor(id)
            && let HirExpr::Literal(etas_hir::HirLiteral::Int { text, span }) = &hir.exprs[value]
            && let Ok(value) =
                etas_types::checked_integer_literal(text, etas_types::PrimitiveType::USize)
            && (value.magnitude == 0
                || value.magnitude > u128::from(etas_std::intrinsic::task::MAX_CONCURRENCY))
        {
            diagnostics.push(invalid_limit(*span, value.magnitude));
        }

        // Only a resolved standard combinator gives Iterations its task-specific
        // meaning. The same value is legal in a loop or a user-defined API.
        let Some(path) = types
            .library_flow_calls
            .get(&id)
            .and_then(|call| standard.symbol(call.symbol))
            .map(|symbol| symbol.qualified_path.as_slice())
            .or_else(|| {
                types
                    .std_intrinsic_calls
                    .get(&id)
                    .map(|call| call.qualified_path.as_slice())
            })
            .or_else(|| {
                // A single-overload SDK flow can use ordinary direct-call
                // facts instead of the overload-specific library call table.
                let symbol = etas_types::source_execution::callable_symbol(hir, *callee)?;
                let path = hir.declaration_path(symbol)?;
                standard
                    .lookup_qualified(&path)
                    .map(|flow| flow.qualified_path.as_slice())
            })
        else {
            continue;
        };
        let [root, module, name] = path else { continue };
        if root != "std" || module != "task" {
            continue;
        }
        let (input, index) = match name.as_str() {
            "join" | "try_join" | "collect" | "race" => ("jobs", 1),
            "map_concurrent" | "map_concurrent_collect" => ("values", 2),
            _ => continue,
        };
        let argument = |index: usize, label: &str| {
            args.iter().enumerate().find_map(|(i, arg)| match arg {
                HirArg::Positional(value) if i == index => Some(resolve(*value)),
                HirArg::Named { label: key, value } if key.name == label => Some(resolve(*value)),
                _ => None,
            })
        };
        let empty = argument(0, input).is_some_and(|arg| match &hir.exprs[arg] {
            HirExpr::EmptySequence { .. } => true,
            HirExpr::Array { elems, .. } | HirExpr::Tuple { elems, .. } => elems.is_empty(),
            _ => false,
        });
        if empty && input == "jobs" {
            groups.empty_job_arrays.insert(id);
        }
        let Some(limits) = argument(index, "limits") else {
            continue;
        };
        let HirExpr::Array { elems, .. } = &hir.exprs[limits] else {
            continue;
        };
        for element in elems {
            let element = resolve(*element);
            match constructor(element) {
                Some((StdLimitKind::Iterations, value)) => {
                    if matches!(hir.exprs[value], HirExpr::Literal(_)) {
                        diagnostics.push(etas_core::Diagnostic::effect_check(
                            etas_core::EffectDiagnosticCode::MissingOrInvalidLimit,
                            call_span(hir, element),
                            "Iterations is a loop-only bound and cannot limit a task group",
                        ));
                    }
                }
                Some((StdLimitKind::Concurrency, _)) | None => {}
                Some((kind, _)) if !empty => {
                    groups.group_budgets.entry(id).or_insert(kind);
                }
                _ => {}
            }
        }
    }
    diagnostics
}

fn invalid_limit(span: etas_core::Span, value: impl std::fmt::Display) -> etas_core::Diagnostic {
    etas_core::Diagnostic::effect_check(
        etas_core::EffectDiagnosticCode::MissingOrInvalidLimit,
        span,
        format!(
            "Concurrency({value}) requires a positive usize no greater than {}",
            etas_std::intrinsic::task::MAX_CONCURRENCY
        ),
    )
}

fn call_span(hir: &etas_hir::HirProgram, call: etas_hir::HirExprId) -> etas_core::Span {
    hir.exprs[call].span(&hir.blocks)
}

fn task_site_id(span: etas_core::Span) -> TaskSiteId {
    TaskSiteId {
        source: span.source,
        start: span.range.start.0,
        end: span.range.end.0,
    }
}

fn await_site_id(span: etas_core::Span) -> AwaitSiteId {
    AwaitSiteId {
        source: span.source,
        start: span.range.start.0,
        end: span.range.end.0,
    }
}

fn continuation_transfer_id(span: etas_core::Span) -> ContinuationTransferId {
    ContinuationTransferId {
        source: span.source,
        start: span.range.start.0,
        end: span.range.end.0,
    }
}

fn start_bindings(
    hir: &etas_hir::HirProgram,
    starts: &HashMap<etas_hir::HirExprId, TaskStartFact>,
) -> HashMap<etas_hir::SymbolId, TaskSiteId> {
    let mut bindings = HashMap::new();
    for (_, statement) in hir.stmts.iter() {
        let (pat, value) = match statement {
            HirStmt::Let { pat, value, .. } | HirStmt::Var { pat, value, .. } => (*pat, *value),
            _ => continue,
        };
        let Some(start) = starts.get(&value) else {
            continue;
        };
        if let HirPat::Binding { symbol, .. } = hir.pats[pat] {
            bindings.insert(symbol, start.id);
        }
    }
    bindings
}

fn first_argument(
    hir: &etas_hir::HirProgram,
    call: etas_hir::HirExprId,
) -> Option<etas_hir::HirExprId> {
    match &hir.exprs[call] {
        HirExpr::Call { args, .. } => args.first().map(argument_expr),
        HirExpr::MethodCall { receiver, .. } => Some(*receiver),
        _ => None,
    }
}

fn argument_expr(argument: &HirArg) -> etas_hir::HirExprId {
    match argument {
        HirArg::Positional(expr) | HirArg::Named { value: expr, .. } => *expr,
    }
}

fn resolve_task_start(
    hir: &etas_hir::HirProgram,
    argument: etas_hir::HirExprId,
    starts: &HashMap<etas_hir::HirExprId, TaskStartFact>,
    bindings: &HashMap<etas_hir::SymbolId, TaskSiteId>,
) -> Option<TaskSiteId> {
    if let Some(start) = starts.get(&argument) {
        return Some(start.id);
    }
    let HirExpr::Path(path) = &hir.exprs[argument] else {
        return None;
    };
    let ResolveResult::Resolved(symbol) = path.resolution else {
        return None;
    };
    bindings.get(&symbol).copied()
}

fn concurrency_limit(call: &TaskCallFact) -> Result<Option<u32>, u64> {
    let mut selected: Option<u32> = None;
    for requirement in call.behavior.requirements.iter() {
        let RequirementFact::Limit(limit) = requirement else {
            continue;
        };
        if limit.kind != LimitKind::Concurrency {
            continue;
        }
        let Some(LimitValue::Count(value)) = limit.value else {
            continue;
        };
        if value == 0 || value > u64::from(etas_std::intrinsic::task::MAX_CONCURRENCY) {
            return Err(value);
        }
        selected = Some(selected.map_or(value as u32, |previous| previous.min(value as u32)));
    }
    Ok(selected)
}
