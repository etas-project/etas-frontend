//! A local call returns a combination of newly minted resources, borrows
//! from its arguments and retained captures. Compute those dependencies
//! before aliasing actuals to formals for stores and task crossings.
use super::*;

#[derive(Default)]
pub(super) struct Calls {
    pub(super) arguments: Vec<(Node, Node)>,
    pub(super) sites: HashMap<HirExprId, LocalCall>,
    pub(super) invocations: HashMap<HirExprId, SymbolId>,
}

// Only callable arguments affect the transfer function. Ordinary values
// are symbolic, even when this body is called from many unrelated scopes.
#[derive(Clone, PartialEq, Eq, Hash)]
struct Instance {
    body: HirBodyRef,
    callbacks: Vec<(SymbolId, HirBodyRef)>,
}

impl Instance {
    fn callback(&self, param: SymbolId) -> Option<HirBodyRef> {
        self.callbacks
            .iter()
            .find_map(|&(id, body)| (param == id).then_some(body))
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Origin {
    Fresh(Access),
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
                let body = captures::callback(hir, arg)
                    .map(|(body, _)| body)
                    .or_else(|| parent?.callback(callback_parameter(hir, arg)?))?;
                let index = hir.index();
                (index.body_blocks.contains_key(&body) || index.body_exprs.contains_key(&body))
                    .then_some((param, body))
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
        for (&expr, call) in &self.sites {
            let instance = call.instance(hir, types, None);
            summaries.request(instance.clone(), None);
            roots.push((expr, call, instance));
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
                    let invocation = self
                        .invocations
                        .get(&expr)
                        .and_then(|&param| instance.callback(param))
                        .and_then(|body| match &hir.exprs[expr] {
                            HirExpr::Call { args, .. } => bind_arguments(hir, body, args),
                            _ => None,
                        })
                        .filter(|call| call.complete);
                    if let Some(call) = self.sites.get(&expr).or(invocation.as_ref()) {
                        let nested = call.instance(hir, types, Some(&instance));
                        for &origin in summaries.request(nested, Some(&instance)) {
                            match call.substitute(origin, access.or_else(|| access_at(expr))) {
                                Origin::Borrow(input, kind) => work.push((input, kind)),
                                fresh => {
                                    found.insert(fresh);
                                }
                            }
                        }
                        continue;
                    }
                    if self.invocations.contains_key(&expr)
                        && let Some(kind) = access_at(expr)
                    {
                        // A callback with no checked body may be a factory.
                        // Keep possible argument and capture aliases too.
                        found.insert(Origin::Fresh(access.unwrap_or(kind)));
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
