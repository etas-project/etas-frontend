//! Scope-relative UI borrows. Unlike an affine lease, an endpoint can be
//! aliased freely on its owner. Track retained values, not just their types:
//! e.g. an empty array of images does not contain a live image.
use super::*;
use etas_effects::{EffectFacts, TaskCallKind};
use etas_hir::{HirBodyKind, HirBodyRef, HirNodeRef, HirTreeChild, PatternBindingOwner, ScopeId};
use etas_types::{
    facts::CheckedMethodCallFact,
    method::{MethodReceiver, MethodTarget, argument_expression},
};

mod returns;
use captures::Callback;
use returns::Calls;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Node {
    Expr(HirExprId),
    Binding(SymbolId),
    // Retaining a callback and retaining its return value are different
    // operations. Only the former necessarily keeps every capture alive.
    Invoked(SymbolId),
    Result(HirBodyRef),
}
use Node::{Binding, Expr, Invoked, Result as Returned};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Access {
    Owner,
    Wake,
}

fn handle(types: &TypeOutput, ty: TypeId) -> Option<Access> {
    let Type::Nominal(name) = types.store.get(ty)? else {
        return None;
    };
    match name.name.as_str() {
        "std.ui.App" | "std.ui.Window" | "std.ui.Image" | "std.ui.Font" | "std.ui.TextLayout" => {
            Some(Access::Owner)
        }
        "std.ui.Waker" => Some(Access::Wake),
        _ => None,
    }
}

// A method's callable owns its parameters, while its body is keyed by
// the enclosing impl. Use the checked ABI slots (including self) to bind
// arguments to precisely the same symbols that occur in the body.
struct LocalCall {
    body: HirBodyRef,
    arguments: Vec<(SymbolId, HirExprId)>,
    complete: bool,
}

fn method_call(
    hir: &HirRevision,
    expr: HirExprId,
    method: &CheckedMethodCallFact,
) -> Option<LocalCall> {
    let MethodTarget::Source {
        callable,
        body: Some(body),
        ..
    } = method.target
    else {
        return None;
    };
    let etas_hir::HirItem::Flow(flow) = &hir.items[callable] else {
        return None;
    };
    let arguments: Vec<_> = flow
        .params
        .iter()
        .enumerate()
        .filter_map(|(slot, &param)| {
            Some((param, argument_expression(hir, expr, method, slot as u32)?))
        })
        .collect();
    Some(LocalCall {
        body,
        complete: arguments.len() == flow.params.len(),
        arguments,
    })
}

#[derive(Default)]
struct CallSite {
    local: Vec<LocalCall>,
    parameters: Vec<SymbolId>,
    unresolved: bool,
}

fn call_site(
    hir: &HirRevision,
    expr: HirExprId,
    method: Option<&CheckedMethodCallFact>,
) -> CallSite {
    let mut site = CallSite::default();
    if let Some(method) = method {
        site.local.extend(method_call(hir, expr, method));
    } else if let HirExpr::Call { callee, args, .. } = &hir.exprs[expr] {
        for target in captures::callbacks(hir, *callee) {
            match target {
                Callback::Body(body, _) => {
                    if let Some(call) = bind_arguments(hir, body, args) {
                        site.local.push(call);
                    } else {
                        site.unresolved = true;
                    }
                }
                Callback::Parameter(symbol) => site.parameters.push(symbol),
                Callback::Unknown => site.unresolved = true,
            }
        }
    }
    site
}

fn bind_arguments(hir: &HirRevision, body: HirBodyRef, args: &[HirArg]) -> Option<LocalCall> {
    let params = match body.kind {
        HirBodyKind::Lambda(lambda) => match &hir.exprs[lambda] {
            HirExpr::Lambda { params, .. } => params,
            _ => return None,
        },
        _ => match &hir.items[body.item] {
            etas_hir::HirItem::Flow(flow) => &flow.params,
            _ => return None,
        },
    };
    let arguments: Vec<_> = args
        .iter()
        .enumerate()
        .filter_map(|(slot, arg)| match arg {
            HirArg::Positional(value) => Some((*params.get(slot)?, *value)),
            HirArg::Named { label, value } => {
                let param = params
                    .iter()
                    .find(|&&param| hir.symbols.get(param).is_some_and(|p| p.name == label.name))?;
                Some((*param, *value))
            }
        })
        .collect();
    Some(LocalCall {
        body,
        complete: arguments.len() == params.len(),
        arguments,
    })
}

// A forwarded boundary is checked where its actual callback is supplied.
fn scoped_parameter(hir: &HirProgram, types: &TypeOutput, param: SymbolId) -> bool {
    hir.symbols.get(param).is_some_and(|s| {
        let SymbolDef::Param {
            owner, param_index, ..
        } = s.def
        else {
            return false;
        };
        hir.items[owner]
            .symbol()
            .and_then(|symbol| types.facts.scoped_callbacks.get(&symbol))
            .is_some_and(|contract| contract.resource_boundaries.contains(&param_index))
    })
}

#[derive(Default)]
struct Transfers {
    // Origin scopes distinguish a resource created here from an outer
    // resource passed through an inner, unrelated resource scope.
    origins: HashMap<Node, HashSet<(ScopeId, Access)>>,
    edges: HashMap<Node, Vec<(Node, Option<Access>)>>,
    // The callee may publish through a sender borrowed from the caller.
    sender_arguments: HashMap<SymbolId, Vec<(SymbolId, ScopeId, Span)>>,
    boundaries: HashSet<ScopeId>,
    unproven: HashSet<Span>,
    results: Vec<(Node, ScopeId, Span)>,
    stores: Vec<(Node, SymbolId, ScopeId, Span)>,
    tasks: Vec<(Node, Span)>,
    shapes: HashMap<TypeId, Option<Access>>,
}

impl Transfers {
    fn edge(&mut self, from: Node, to: Node) {
        self.edges.entry(from).or_default().push((to, None));
    }

    // Match arms have their own indexed bodies, but their tail values
    // contribute to the match expression, not to a callable result.
    fn tail(&mut self, body: HirBodyRef, value: HirExprId) {
        let target = match body.kind {
            HirBodyKind::MatchArm { expr, .. } => Expr(expr),
            _ => Returned(body),
        };
        self.edge(Expr(value), target);
    }

    // A handle method mints its result under the receiver's owner. The
    // access class can change (App -> Waker), but the owner does not.
    fn reborrow(&mut self, from: Node, to: Node, access: Access) {
        self.edges.entry(from).or_default().push((to, Some(access)));
    }

    fn source(&mut self, node: Node, scope: ScopeId, access: Access) {
        self.origins
            .entry(node)
            .or_default()
            .insert((scope, access));
    }

    // An opaque result can contain any handle permitted by its concrete
    // shape. Only a shape containing Wakers alone is safe for a child.
    fn retained_access(&mut self, types: &TypeOutput, root: TypeId) -> Option<Access> {
        if let Some(&result) = self.shapes.get(&root) {
            return result;
        }
        let mut seen = HashSet::new();
        let mut pending = vec![root];
        let mut result = None;
        while let Some(ty) = pending.pop() {
            if !seen.insert(ty) {
                continue;
            }
            let access = if let Some(&known) = self.shapes.get(&ty) {
                known
            } else if let Some(access) = handle(types, ty) {
                Some(access)
            } else if matches!(
                types.store.get(ty),
                Some(
                    Type::Function(_)
                        | Type::Handler(_)
                        | Type::Existential { .. }
                        | Type::Named(_)
                        | Type::Var(_)
                )
            ) {
                Some(Access::Owner)
            } else {
                push_value_members(types, ty, &mut pending);
                None
            };
            if access.is_some() {
                result = access;
                if result == Some(Access::Owner) {
                    break;
                }
            }
        }
        if result.is_none() {
            self.shapes.extend(seen.into_iter().map(|ty| (ty, None)));
        } else {
            self.shapes.insert(root, result);
        }
        result
    }

    fn solve(&mut self) {
        let mut work: Vec<_> = self
            .origins
            .iter()
            .flat_map(|(&node, origins)| origins.iter().map(move |&o| (node, o)))
            .collect();
        while let Some((from, (scope, access))) = work.pop() {
            for &(to, borrow) in self.edges.get(&from).into_iter().flatten() {
                let origin = (scope, borrow.unwrap_or(access));
                if self.origins.entry(to).or_default().insert(origin) {
                    work.push((to, origin));
                }
            }
        }
    }

    fn validate(
        mut self,
        hir: &HirRevision,
        declarations: &HashMap<SymbolId, ScopeId>,
    ) -> Vec<Diagnostic> {
        self.solve();
        let owns = |scope, value| {
            self.origins.get(&value).is_some_and(|origins| {
                origins
                    .iter()
                    .any(|&(origin, _)| captures::within(hir, scope, origin))
            })
        };
        let mut escapes = self.unproven;
        for (value, scope, span) in self.results {
            if owns(scope, value) {
                escapes.insert(span);
            }
        }
        let mut visited = HashSet::new();
        while let Some((value, target, site, span)) = self.stores.pop() {
            if !self.origins.contains_key(&value) {
                continue;
            }
            if self.boundaries.iter().any(|&scope| {
                captures::within(hir, scope, site)
                    && !declarations
                        .get(&target)
                        .is_some_and(|&decl| captures::within(hir, scope, decl))
                    && owns(scope, value)
            }) {
                escapes.insert(span);
            }
            if let Some(arguments) = self.sender_arguments.get(&target)
                && visited.insert((value, target))
            {
                self.stores.extend(
                    arguments
                        .iter()
                        .map(|&(sender, caller, call)| (value, sender, caller, call)),
                );
            }
        }
        let mut diagnostics: Vec<_> = escapes
            .into_iter()
            .map(|span| {
                Diagnostic::type_check(
                    TypeDiagnosticCode::TypeMismatch,
                    span,
                    "a UI handle, including a Waker, cannot escape its owning resource scope",
                )
            })
            .collect();
        let mut crossings = HashSet::new();
        for (value, span) in self.tasks {
            if self
                .origins
                .get(&value)
                .is_some_and(|origins| origins.iter().any(|&(_, access)| access == Access::Owner))
                && crossings.insert(span)
            {
                diagnostics.push(Diagnostic::type_check(TypeDiagnosticCode::InvalidTaskScope, span,
                    "a UI handle cannot cross a task boundary; only a Waker may be shared with a scoped child task"));
            }
        }
        diagnostics.sort_by_key(|d| {
            (
                d.primary.span.source.0,
                d.primary.span.range.start,
                d.primary.span.range.end,
            )
        });
        diagnostics
    }
}

fn root(hir: &HirProgram, value: HirExprId) -> Option<SymbolId> {
    let AliasTarget::Symbol(symbol) = place_of(hir, value)?.root else {
        return None;
    };
    Some(symbol)
}

// A local copy of a sender does not move its queue into a shorter-lived
// scope. Resolve aliases to the declaration of the original endpoint.
fn channel_binding(hir: &HirProgram, expr: HirExprId) -> Option<SymbolId> {
    let mut binding = root(hir, expr)?;
    let mut seen = HashSet::new();
    while seen.insert(binding) {
        let SymbolDef::Local {
            initializer: Some(value),
            ..
        } = hir.symbols.get(binding)?.def
        else {
            break;
        };
        let Some(source) = root(hir, value) else {
            break;
        };
        binding = source;
    }
    Some(binding)
}

pub(crate) fn check(
    hir: &HirRevision,
    types: &TypeOutput,
    effects: &EffectFacts,
) -> Result<Vec<Diagnostic>, String> {
    let facts = &types.facts;
    let mut graph = Transfers::default();
    let mut calls = Calls::default();
    // Do not construct an ownership graph for projects without UI values.
    if !facts
        .expr_types
        .values()
        .any(|&ty| handle(types, ty).is_some())
        && !facts
            .symbol_types
            .values()
            .filter_map(value_type)
            .any(|ty| handle(types, ty).is_some())
    {
        return Ok(Vec::new());
    }
    let view = hir.view();
    let index = hir.index();
    let layouts = hir.runtime_captures()?;
    let declarations: HashMap<_, _> = hir
        .scopes
        .iter()
        .flat_map(|scope| scope.symbols.iter().map(move |&id| (id, scope.id)))
        .collect();

    for symbol in hir.symbols.iter() {
        let Some(ty) = facts.symbol_types.get(&symbol.id).and_then(value_type) else {
            continue;
        };
        if graph.retained_access(types, ty).is_none() {
            continue;
        }
        let target = Binding(symbol.id);
        match symbol.def {
            // Matching only borrows the scrutinee through the bindings
            // that an arm actually uses to produce or store a value.
            SymbolDef::PatternBinding {
                owner: PatternBindingOwner::MatchArm { expr },
                ..
            } => {
                if let HirExpr::Match { scrutinee, .. } = hir.exprs[expr] {
                    if let Some(access) = handle(types, ty) {
                        graph.reborrow(Expr(scrutinee), target, access);
                    } else {
                        graph.edge(Expr(scrutinee), target);
                    }
                }
            }
            SymbolDef::Local {
                initializer: Some(value),
                ..
            }
            | SymbolDef::PatternBinding {
                initializer: Some(value),
                ..
            }
            | SymbolDef::TopLevelLet {
                initializer: value, ..
            } => graph.edge(Expr(value), target),
            _ => {
                if let Some(access) = handle(types, ty)
                    && let Some(&scope) = declarations.get(&symbol.id)
                {
                    graph.source(target, scope, access);
                }
            }
        }
    }
    for (stmt, node) in hir.stmts.iter() {
        match *node {
            HirStmt::Assign {
                target,
                value,
                span,
            } => {
                if let Some(id) = root(hir, target)
                    && let Some(site) = view.enclosing_scope(HirNodeRef::Stmt(stmt))
                {
                    graph.edge(Expr(value), Binding(id));
                    graph.stores.push((Expr(value), id, site, span));
                }
            }
            HirStmt::Return {
                value: Some(value), ..
            }
            | HirStmt::Finish { value, .. } => {
                let mut body = index.body_containing_expr(value);
                while let Some(HirBodyRef {
                    kind: HirBodyKind::MatchArm { expr, .. },
                    ..
                }) = body
                {
                    body = index.body_containing_expr(expr);
                }
                if let Some(body) = body {
                    graph.edge(Expr(value), Returned(body));
                }
            }
            _ => {}
        }
    }
    for (&body, exprs) in &index.body_exprs {
        if let Some(&expr) = exprs.first() {
            graph.tail(body, expr);
        }
    }
    for (&body, blocks) in &index.body_blocks {
        if let Some(value) = blocks.first().and_then(|b| hir.blocks[*b].final_expr) {
            graph.tail(body, value);
        }
    }
    for (expr, node) in hir.exprs.iter() {
        let method = facts.checked_method_calls.get(&expr);
        let span = node.span(&hir.blocks);
        // The checked ABI determines whether this is a boundary, even
        // when the callable is selected at run time or has no local body.
        let resources = etas_types::task_scope::resource_arguments(hir, facts, expr, method);
        let boundary = !resources.is_empty();
        let retains = facts
            .expr_types
            .get(&expr)
            .is_some_and(|&ty| graph.retained_access(types, ty).is_some());
        for arg in resources {
            for candidate in captures::callbacks(hir, arg) {
                match candidate {
                    Callback::Body(body, scope) => {
                        graph.boundaries.insert(scope);
                        graph.results.push((Returned(body), scope, span));
                        // Borrowed values retain their original owner across this
                        // boundary and may still escape a surrounding scope.
                        if retains {
                            graph.edge(Returned(body), Expr(expr));
                        }
                    }
                    Callback::Parameter(id) if scoped_parameter(hir, types, id) => {
                        if retains {
                            graph.edge(Invoked(id), Expr(expr));
                        }
                    }
                    _ if retains => {
                        graph.unproven.insert(span);
                    }
                    _ => {}
                }
            }
        }
        if let Some(task) = effects.task_calls.get(&expr)
            && matches!(
                task.kind,
                TaskCallKind::Start
                    | TaskCallKind::MapConcurrent
                    | TaskCallKind::Join
                    | TaskCallKind::TryJoin
                    | TaskCallKind::Collect
                    | TaskCallKind::Race
            )
        {
            etas_hir::for_each_expr_child(hir, expr, |child| {
                if let HirTreeChild::Expr(value) = child {
                    graph.tasks.push((Expr(value), span));
                    for candidate in captures::callbacks(hir, value) {
                        if let Callback::Body(body, _) = candidate {
                            graph.tasks.push((Returned(body), span));
                        }
                    }
                }
            });
        }
        let mut sending = false;
        if let Some(method) = method
            && let HirExpr::MethodCall { receiver, args, .. }
            | HirExpr::SpecMethodCall { receiver, args, .. } = node
            && let Some(site) = view.enclosing_scope(HirNodeRef::Expr(expr))
        {
            let updating = matches!(method.receiver, MethodReceiver::Updating { .. });
            sending = channel_sender(types, method.receiver_type);
            let receiver = if sending {
                channel_binding(hir, *receiver)
            } else {
                root(hir, *receiver)
            };
            for arg in args {
                let (HirArg::Positional(value) | HirArg::Named { value, .. }) = arg;
                if updating && let Some(id) = receiver {
                    graph.edge(Expr(*value), Binding(id));
                }
                if sending {
                    graph.tasks.push((Expr(*value), span));
                }
                if (updating || sending)
                    && let Some(id) = receiver
                {
                    graph.stores.push((Expr(*value), id, site, span));
                }
            }
        }
        if let HirExpr::Perform { action, args, .. } = node
            && matches!(action.action.as_str(), "send" | "try_send")
            && let ResolveResult::Resolved(symbol) = action.effect.path.resolution
            && hir
                .canonical_source_symbol(symbol)
                .and_then(|s| hir.declaration_path(s))
                .is_some_and(|path| path == ["std", "task", "channel", "ChannelOps"])
            && let [first, second] = args.as_slice()
            && let Some(site) = view.enclosing_scope(HirNodeRef::Expr(expr))
        {
            let (HirArg::Positional(endpoint)
            | HirArg::Named {
                value: endpoint, ..
            }) = first;
            let (HirArg::Positional(value) | HirArg::Named { value, .. }) = second;
            if facts
                .expr_types
                .get(endpoint)
                .is_some_and(|&ty| channel_sender(types, ty))
            {
                graph.tasks.push((Expr(*value), span));
                if let Some(id) = channel_binding(hir, *endpoint) {
                    graph.stores.push((Expr(*value), id, site, span));
                }
            }
        }
        let mut site = call_site(hir, expr, method);
        for call in &site.local {
            for &(param, value) in &call.arguments {
                // Sender transfers were checked at the call site. Do not
                // check the same value again inside its raw channel effect
                // when compiling the standard library from source.
                if !sending {
                    calls.arguments.push((Expr(value), Binding(param)));
                }
                if !boundary
                    && facts
                        .symbol_types
                        .get(&param)
                        .and_then(value_type)
                        .is_some_and(|ty| matches!(types.store.get(ty), Some(Type::Function(_))))
                {
                    // Keep the invocation distinct from retaining the closure
                    // when checking a store or task crossing in this helper.
                    for candidate in captures::callbacks(hir, value) {
                        let returned = match candidate {
                            Callback::Body(body, _) => Returned(body),
                            Callback::Parameter(symbol) => Invoked(symbol),
                            Callback::Unknown => Expr(value),
                        };
                        calls.arguments.push((returned, Invoked(param)));
                    }
                }
                if facts
                    .expr_types
                    .get(&value)
                    .is_some_and(|&ty| channel_sender(types, ty))
                    && let Some(sender) = channel_binding(hir, value)
                    && let Some(site) = view.enclosing_scope(HirNodeRef::Expr(expr))
                {
                    graph
                        .sender_arguments
                        .entry(param)
                        .or_default()
                        .push((sender, site, span));
                }
            }
        }
        let Some(&ty) = facts.expr_types.get(&expr) else {
            continue;
        };
        if boundary || matches!(node, HirExpr::Match { .. }) || !retains {
            continue;
        }
        let target = Expr(expr);
        let parameter_call = !site.parameters.is_empty();
        site.parameters.retain(|&param| {
            graph.edge(Invoked(param), target);
            !scoped_parameter(hir, types, param)
        });
        if !site.parameters.is_empty()
            && let HirExpr::Call { args, .. } = node
        {
            // Replaced by the concrete targets in the return summary.
            for arg in args {
                let (HirArg::Positional(value) | HirArg::Named { value, .. }) = arg;
                if let Some(access) = handle(types, ty) {
                    graph.reborrow(Expr(*value), target, access);
                } else {
                    graph.edge(Expr(*value), target);
                }
            }
        }
        // Keep argument transfers above for opaque methods and omitted
        // defaults, but only use complete bindings to compute summaries.
        site.local.retain(|call| {
            let known = call.complete
                && (index.body_blocks.contains_key(&call.body)
                    || index.body_exprs.contains_key(&call.body));
            site.unresolved |= !known;
            known
        });
        let summarized = !site.unresolved && (!site.local.is_empty() || parameter_call);
        if !site.local.is_empty() || !site.parameters.is_empty() {
            calls.sites.insert(expr, site);
        }
        // A checked helper's return, and each arm of an if/block, already
        // carry the original owner. A use site does not create a new one.
        if let Some(access) = handle(types, ty)
            && let Some(scope) = view.enclosing_scope(HirNodeRef::Expr(expr))
            && !summarized
            && !matches!(
                node,
                HirExpr::Path(_) | HirExpr::If { .. } | HirExpr::Block(_) | HirExpr::Limited { .. }
            )
        {
            if let Some(method) = method
                && handle(types, method.receiver_type).is_some()
                && let HirExpr::MethodCall { receiver, .. }
                | HirExpr::SpecMethodCall { receiver, .. } = node
            {
                graph.reborrow(Expr(*receiver), target, access);
            } else {
                graph.source(target, scope, access);
                // Preserve provenance when a handle returned by a nested
                // helper is placed into an aggregate before returning.
                etas_hir::for_each_expr_child(hir, expr, |child| {
                    if let HirTreeChild::Expr(value) = child {
                        graph.reborrow(Expr(value), target, access);
                    }
                });
            }
            continue;
        }
        match node {
            HirExpr::Path(_) => {
                if let Some(id) = root(hir, expr) {
                    graph.edge(Binding(id), target);
                }
            }
            HirExpr::Lambda { .. } | HirExpr::Handler { .. } => {
                for &symbol in &layouts[&expr].captures {
                    graph.edge(Binding(symbol), target);
                }
            }
            _ if !summarized => {
                if let HirExpr::Record(record) = node {
                    for field in &record.fields {
                        if let HirFieldInit::Shorthand {
                            resolution: ResolveResult::Resolved(id),
                            ..
                        } = field
                        {
                            graph.edge(Binding(*id), target);
                        }
                    }
                }
                etas_hir::for_each_expr_child(hir, expr, |child| {
                    let value = match child {
                        HirTreeChild::Expr(value) => Some(value),
                        HirTreeChild::Block(block) => hir.blocks[block].final_expr,
                        _ => None,
                    };
                    if let Some(value) = value {
                        graph.edge(Expr(value), target);
                    }
                });
            }
            _ => {}
        }
    }
    calls.link(hir, types, &declarations, &mut graph);
    Ok(graph.validate(hir, &declarations))
}

fn channel_sender(types: &TypeOutput, ty: TypeId) -> bool {
    let ty = match types.store.get(ty) {
        Some(Type::Applied { constructor, .. }) => TypeId(constructor.0),
        _ => ty,
    };
    matches!(types.store.get(ty), Some(Type::Nominal(n)) if n.name=="std.task.channel.Sender")
}
