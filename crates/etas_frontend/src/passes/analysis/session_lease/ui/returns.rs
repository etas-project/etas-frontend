//! A local call returns a combination of newly minted resources, borrows
//! from its arguments and retained captures. Compute those dependencies
//! before aliasing actuals to formals for stores and task crossings.
use super::*;

#[derive(Default)]
pub(super) struct Calls {
    pub(super) arguments: Vec<(Node, Node)>,
    pub(super) sites: HashMap<HirExprId, CallSite>,
}

// Only callable arguments affect the transfer function. Ordinary values
// are symbolic, even when this body is called from many unrelated scopes.
#[derive(Clone, PartialEq, Eq, Hash)]
struct Instance {
    body: HirBodyRef,
    callbacks: Vec<(SymbolId, Targets)>,
}

#[derive(Clone, Default, PartialEq, Eq, Hash)]
struct Targets {
    bodies: Vec<HirBodyRef>,
    unresolved: bool,
}

impl Targets {
    fn resolve(hir: &HirRevision, arg: HirExprId, parent: Option<&Instance>) -> Self {
        let mut targets = Self::default();
        for callback in captures::callbacks(hir, arg) {
            match callback {
                Callback::Body(body, _) => targets.bodies.push(body),
                Callback::Parameter(symbol) => {
                    if let Some(inherited) = parent.and_then(|ctx| ctx.callback(symbol)) {
                        targets.bodies.extend_from_slice(&inherited.bodies);
                        targets.unresolved |= inherited.unresolved;
                    } else {
                        targets.unresolved = true;
                    }
                }
                Callback::Unknown => targets.unresolved = true,
            }
        }
        // Only flows and lambda bodies are possible here. Canonicalize
        // unions so recursive forwarding cannot grow a specialization key.
        targets.bodies.sort_unstable_by_key(|body| {
            (
                body.item,
                match body.kind {
                    HirBodyKind::Lambda(expr) => Some(expr),
                    _ => None,
                },
            )
        });
        targets.bodies.dedup();
        targets
    }
}

impl Instance {
    fn callback(&self, param: SymbolId) -> Option<&Targets> {
        self.callbacks
            .iter()
            .find_map(|(id, targets)| (param == *id).then_some(targets))
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Origin {
    Fresh(Access),
    // Opaque callbacks may be factories. Defer their access class until
    // substitution has supplied an actual result shape, including containers.
    Unresolved(Option<Access>),
    Borrow(Node, Option<Access>),
}

impl LocalCall {
    fn instance(
        &self,
        hir: &HirRevision,
        types: &TypeOutput,
        parent: Option<&Instance>,
    ) -> Instance {
        let callbacks = self
            .arguments
            .iter()
            .filter_map(|&(param, arg)| {
                let ty = types.facts.symbol_types.get(&param).and_then(value_type)?;
                if !matches!(types.store.get(ty), Some(Type::Function(_))) {
                    return None;
                }
                Some((param, Targets::resolve(hir, arg, parent)))
            })
            .collect();
        Instance {
            body: self.body,
            callbacks,
        }
    }

    fn substitute(&self, origin: Origin, access: Option<Access>) -> Origin {
        match origin {
            Origin::Fresh(kind) => Origin::Fresh(access.unwrap_or(kind)),
            Origin::Unresolved(prior) => Origin::Unresolved(access.or(prior)),
            Origin::Borrow(input, prior) => {
                let node = self
                    .arguments
                    .iter()
                    .find_map(|&(param, value)| {
                        (input == Binding(param) || input == Invoked(param)).then_some(Expr(value))
                    })
                    .unwrap_or(input);
                Origin::Borrow(node, access.or(prior))
            }
        }
    }
}

#[derive(Default)]
struct Summaries {
    results: HashMap<Instance, HashSet<Origin>>,
    callers: HashMap<Instance, HashSet<Instance>>,
    pending: Vec<Instance>,
}

impl Summaries {
    fn request(&mut self, query: Instance, caller: Option<&Instance>) -> &HashSet<Origin> {
        if let Some(caller) = caller {
            self.callers
                .entry(query.clone())
                .or_default()
                .insert(caller.clone());
        }
        self.results.entry(query.clone()).or_insert_with(|| {
            self.pending.push(query);
            HashSet::new()
        })
    }
}

impl Calls {
    pub(super) fn link(
        self,
        hir: &HirRevision,
        types: &TypeOutput,
        declarations: &HashMap<SymbolId, ScopeId>,
        graph: &mut Transfers,
    ) {
        if !self.sites.is_empty() {
            self.link_returns(hir, types, declarations, graph);
        }
        for (arg, param) in self.arguments {
            graph.edge(arg, param);
        }
    }

    fn link_returns(
        &self,
        hir: &HirRevision,
        types: &TypeOutput,
        declarations: &HashMap<SymbolId, ScopeId>,
        graph: &mut Transfers,
    ) {
        let mut inputs = HashMap::<Node, Vec<(Node, Option<Access>)>>::new();
        for (&from, edges) in &graph.edges {
            for &(to, access) in edges {
                inputs.entry(to).or_default().push((from, access));
            }
        }
        let mut summaries = Summaries::default();
        let mut roots = Vec::new();
        for (&expr, site) in &self.sites {
            for call in &site.local {
                let instance = call.instance(hir, types, None);
                summaries.request(instance.clone(), None);
                roots.push((expr, call, instance));
            }
        }
        let access_at = |expr| handle(types, types.facts.expr_types[&expr]);
        // Walk only paths feeding the return. Revisit callers when a
        // recursive or forwarded dependency learns another origin.
        while let Some(instance) = summaries.pending.pop() {
            let owner = match instance.body.kind {
                HirBodyKind::Lambda(expr) => HirNodeRef::Expr(expr),
                _ => HirNodeRef::Item(instance.body.item),
            };
            let scope = hir.view().enclosing_scope(owner);
            let mut work = vec![(Returned(instance.body), None)];
            let mut seen = HashSet::new();
            let mut found = HashSet::new();
            while let Some((node, access)) = work.pop() {
                if !seen.insert((node, access)) {
                    continue;
                }
                if let Binding(id) | Invoked(id) = node {
                    // Captures can pass through several helpers before
                    // reaching their defining caller. Keep their binding
                    // until that point, never re-mint them in a helper.
                    if let Some(scope) = scope
                        && let Some(&decl) = declarations.get(&id)
                        && !captures::within(hir, scope, decl)
                    {
                        found.insert(Origin::Borrow(node, access));
                        continue;
                    }
                    if matches!(
                        hir.symbols.get(id).map(|s| &s.def),
                        Some(SymbolDef::Param { .. })
                    ) {
                        found.insert(Origin::Borrow(node, access));
                        // An updating method can retain additional inputs
                        // in an aggregate parameter. Follow those as well.
                    }
                }
                if let Expr(expr) = node {
                    if let Some(site) = self.sites.get(&expr) {
                        let mut unresolved = site.unresolved;
                        let mut invoked = Vec::new();
                        if let HirExpr::Call { args, .. } = &hir.exprs[expr] {
                            for &symbol in &site.parameters {
                                let Some(targets) = instance.callback(symbol) else {
                                    unresolved = true;
                                    continue;
                                };
                                unresolved |= targets.unresolved;
                                for &body in &targets.bodies {
                                    match bind_arguments(hir, body, args) {
                                        Some(call) if call.complete => invoked.push(call),
                                        _ => unresolved = true,
                                    }
                                }
                            }
                        }
                        let result_access = access.or_else(|| access_at(expr));
                        for call in site.local.iter().chain(&invoked) {
                            let nested = call.instance(hir, types, Some(&instance));
                            for &origin in summaries.request(nested, Some(&instance)) {
                                match call.substitute(origin, result_access) {
                                    Origin::Borrow(input, kind) => work.push((input, kind)),
                                    other => {
                                        found.insert(other);
                                    }
                                }
                            }
                        }
                        if !unresolved {
                            continue;
                        }
                        found.insert(Origin::Unresolved(result_access));
                        // Keep possible aliases from arguments and captures
                        // in addition to the unknown source.
                    }
                    for &(_, kind) in graph.origins.get(&node).into_iter().flatten() {
                        found.insert(Origin::Fresh(access.unwrap_or(kind)));
                    }
                }
                for &(from, prior) in inputs.get(&node).into_iter().flatten() {
                    work.push((from, access.or(prior)));
                }
            }
            let result = summaries.results.get_mut(&instance).unwrap();
            let count = result.len();
            result.extend(found);
            if result.len() != count
                && let Some(callers) = summaries.callers.get(&instance)
            {
                summaries.pending.extend(callers.iter().cloned());
            }
        }
        for (expr, call, instance) in roots {
            for &origin in &summaries.results[&instance] {
                match call.substitute(origin, access_at(expr)) {
                    Origin::Fresh(kind) => {
                        if let Some(scope) = hir.view().enclosing_scope(HirNodeRef::Expr(expr)) {
                            graph.source(Expr(expr), scope, kind);
                        }
                    }
                    Origin::Unresolved(prior) => {
                        let ty = types.facts.expr_types[&expr];
                        if let Some(kind) = prior.or_else(|| graph.retained_access(types, ty))
                            && let Some(scope) = hir.view().enclosing_scope(HirNodeRef::Expr(expr))
                        {
                            graph.source(Expr(expr), scope, kind);
                        }
                    }
                    Origin::Borrow(node, access) => {
                        graph
                            .edges
                            .entry(node)
                            .or_default()
                            .push((Expr(expr), access));
                    }
                }
            }
        }
    }
}
