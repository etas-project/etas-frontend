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

fn local_call(
    hir: &HirRevision,
    expr: HirExprId,
    method: Option<&CheckedMethodCallFact>,
) -> Option<LocalCall> {
    if let Some(method) = method {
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
        return Some(LocalCall {
            body,
            complete: arguments.len() == flow.params.len(),
            arguments,
        });
    }
    let HirExpr::Call { callee, args, .. } = &hir.exprs[expr] else {
        return None;
    };
    let (body, _) = captures::callback(hir, *callee)?;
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

// Resolve immutable aliases of a function parameter without guessing
// which value is held by a mutable binding.
fn callback_parameter(hir: &HirProgram, mut expr: HirExprId) -> Option<SymbolId> {
    let mut seen = HashSet::new();
    while seen.insert(expr) {
        let HirExpr::Path(path) = &hir.exprs[expr] else {
            return None;
        };
        let ResolveResult::Resolved(id) = path.resolution else {
            return None;
        };
        match hir.symbols.get(id)?.def {
            SymbolDef::Param { .. } => return Some(id),
            SymbolDef::Local {
                binding,
                initializer: Some(value),
                ..
            } if matches!(hir.stmts[binding], HirStmt::Let { .. }) => expr = value,
            _ => return None,
        }
    }
    None
}

// Actual-to-formal edges are needed for checking stores and task
// crossings *inside* a helper. Keep them out of the result summary: a
// helper used by two scopes must never mix the callers' retained values.
#[derive(Default)]
struct Calls {
    arguments: Vec<(Node, Node)>,
    sites: HashMap<(HirBodyRef, Node), Vec<(Node, HirExprId)>>,
}

impl Calls {
    fn site(&mut self, body: HirBodyRef, param: Node, arg: Node, result: Option<HirExprId>) {
        if let Some(result) = result {
            self.sites
                .entry((body, param))
                .or_default()
                .push((arg, result));
        }
    }

    fn link(self, types: &TypeOutput, graph: &mut Transfers) {
        // Propagate symbolic parameters through the same alias, capture
        // and update edges as concrete origins. Instantiate a transfer at
        // each call only when its parameter reaches a return. Revisit new
        // edges for already-seen inputs so recursive calls reach a fixpoint.
        let mut seen = HashMap::<Node, HashSet<(Node, Option<Access>)>>::new();
        let mut work: Vec<_> = self
            .sites
            .keys()
            .map(|&(_, param)| (param, (param, None)))
            .collect();
        while let Some((node, source @ (param, access))) = work.pop() {
            if !seen.entry(node).or_default().insert(source) {
                continue;
            }
            if let Returned(body) = node
                && let Some(sites) = self.sites.get(&(body, param))
            {
                for &(arg, call) in sites {
                    // Generic results acquire a concrete access class only at
                    // instantiation. Preserve the owner across that conversion.
                    let access = handle(types, types.facts.expr_types[&call]).or(access);
                    let result = Expr(call);
                    graph.edges.entry(arg).or_default().push((result, access));
                    for &(outer, prior) in seen.get(&arg).into_iter().flatten() {
                        work.push((result, (outer, access.or(prior))));
                    }
                }
            }
            for &(to, borrow) in graph.edges.get(&node).into_iter().flatten() {
                work.push((to, (param, borrow.or(access))));
            }
        }
        for (arg, param) in self.arguments {
            graph.edge(arg, param);
        }
    }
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
    results: Vec<(Node, ScopeId, Span)>,
    stores: Vec<(Node, SymbolId, ScopeId, Span)>,
    tasks: Vec<(Node, Span)>,
    shapes: HashMap<TypeId, bool>,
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

    fn may_retain(&mut self, types: &TypeOutput, root: TypeId) -> bool {
        if let Some(result) = self.shapes.get(&root) {
            return *result;
        }
        let mut seen = HashSet::new();
        let mut pending = vec![root];
        while let Some(ty) = pending.pop() {
            if !seen.insert(ty) || self.shapes.get(&ty) == Some(&false) {
                continue;
            }
            if self.shapes.get(&ty) == Some(&true)
                || handle(types, ty).is_some()
                || matches!(
                    types.store.get(ty),
                    Some(
                        Type::Function(_)
                            | Type::Handler(_)
                            | Type::Existential { .. }
                            | Type::Named(_)
                            | Type::Var(_)
                    )
                )
            {
                self.shapes.insert(root, true);
                return true;
            }
            push_value_members(types, ty, &mut pending);
        }
        self.shapes.extend(seen.into_iter().map(|ty| (ty, false)));
        false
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
        let mut escapes = HashSet::new();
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
        if !graph.may_retain(types, ty) {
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
        let mut boundary = false;
        for arg in etas_types::task_scope::resource_arguments(hir, facts, expr, method) {
            if let Some((body, scope)) = captures::callback(hir, arg) {
                graph.boundaries.insert(scope);
                graph.results.push((Returned(body), scope, span));
                // A value borrowed from an outer owner survives this
                // boundary. Keep its provenance for the next scope check.
                if facts
                    .expr_types
                    .get(&expr)
                    .is_some_and(|&ty| graph.may_retain(types, ty))
                {
                    graph.edge(Returned(body), Expr(expr));
                }
                boundary = true;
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
                    if let Some((body, _)) = captures::callback(hir, value) {
                        graph.tasks.push((Returned(body), span));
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
        let mut summarized = false;
        if let Some(LocalCall {
            body,
            arguments,
            complete,
        }) = local_call(hir, expr, method)
        {
            // Opaque or declaration-only callbacks have no local proof.
            // Preserve conservative propagation for these and defaults.
            summarized = !boundary
                && complete
                && (index.body_blocks.contains_key(&body) || index.body_exprs.contains_key(&body))
                && facts
                    .expr_types
                    .get(&expr)
                    .is_some_and(|&ty| graph.may_retain(types, ty));
            for (param, value) in arguments {
                // Sender transfers were checked at the call site. Do not
                // check the same value again inside its raw channel effect
                // when compiling the standard library from source.
                let result = summarized.then_some(expr);
                calls.site(body, Binding(param), Expr(value), result);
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
                    // Substitute the concrete result at this call site.
                    // Forwarded parameters stay symbolic, so nested calls
                    // and recursion use the same fixpoint as value borrows.
                    let returned = captures::callback(hir, value)
                        .map(|(body, _)| Returned(body))
                        .or_else(|| callback_parameter(hir, value).map(Invoked))
                        .unwrap_or(Expr(value));
                    calls.site(body, Invoked(param), returned, result);
                    calls.arguments.push((returned, Invoked(param)));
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
        if boundary || matches!(node, HirExpr::Match { .. }) || !graph.may_retain(types, ty) {
            continue;
        }
        let target = Expr(expr);
        if let HirExpr::Call { callee, args, .. } = node
            && let Some(param) = callback_parameter(hir, *callee)
        {
            graph.edge(Invoked(param), target);
            // Resource callbacks are checked at the caller's concrete
            // boundary. An invocation inside the scope can receive a local
            // resource without returning it.
            let scoped = hir.symbols.get(param).is_some_and(|s| {
                let SymbolDef::Param {
                    owner, param_index, ..
                } = s.def
                else {
                    return false;
                };
                hir.items[owner]
                    .symbol()
                    .and_then(|symbol| facts.scoped_callbacks.get(&symbol))
                    .is_some_and(|contract| contract.resource_boundaries.contains(&param_index))
            });
            if !scoped {
                for arg in args {
                    let (HirArg::Positional(value) | HirArg::Named { value, .. }) = arg;
                    if let Some(access) = handle(types, ty) {
                        graph.reborrow(Expr(*value), target, access);
                    } else {
                        graph.edge(Expr(*value), target);
                    }
                }
            }
            continue;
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
            HirExpr::Call { callee, .. } if summarized => {
                // Captures of a closure remain possible origins independently
                // of the parameters of the invocation.
                if let Some(access) = handle(types, ty) {
                    graph.reborrow(Expr(*callee), target, access);
                } else {
                    graph.edge(Expr(*callee), target);
                }
            }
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
    calls.link(types, &mut graph);
    Ok(graph.validate(hir, &declarations))
}

fn channel_sender(types: &TypeOutput, ty: TypeId) -> bool {
    let ty = match types.store.get(ty) {
        Some(Type::Applied { constructor, .. }) => TypeId(constructor.0),
        _ => ty,
    };
    matches!(types.store.get(ty), Some(Type::Nominal(n)) if n.name=="std.task.channel.Sender")
}
