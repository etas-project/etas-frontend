//! Capture layouts depend on lexical resolution and tree ownership only.
use crate::{
    HirExpr, HirExprId, HirFieldInit, HirNodeRef, HirProgram, HirRevision, HirTreeView,
    ResolveResult, SymbolDef, SymbolId, SymbolKind,
};
use std::collections::{BTreeSet, HashMap};
use std::sync::OnceLock;
mod scopes;
pub use scopes::{ClosureScope, ClosureScopes};

/// Runtime locals use the same classification in capture analysis and frame planning.
pub fn is_runtime_local(kind: SymbolKind, def: &SymbolDef) -> bool {
    matches!(kind, SymbolKind::Param | SymbolKind::Local)
        || matches!(def, SymbolDef::PatternBinding { .. })
}

#[derive(Clone, Debug, PartialEq, Eq, etas_core::RetainedSize)]
pub struct ClosureCaptureLayout {
    pub captures: Vec<SymbolId>,
    pub locals: Vec<SymbolId>,
}

pub type CaptureLayouts = HashMap<HirExprId, ClosureCaptureLayout>;

#[derive(Debug, Default)]
pub(crate) struct RuntimeCaptures(OnceLock<Result<CaptureLayouts, String>>);

impl etas_core::memory::RetainedSize for RuntimeCaptures {
    fn visit_retained<'a>(&'a self, visitor: &mut etas_core::memory::MemoryVisitor<'a>) {
        if let Some(result) = self.0.get() {
            result.visit_retained(visitor);
        }
    }
}

impl HirRevision {
    /// Borrow the lambda and handler layouts for this resolved revision.
    /// A rewritten, linked or deserialized revision starts with a fresh cache.
    pub fn runtime_captures(&self) -> Result<&CaptureLayouts, String> {
        self.captures
            .0
            .get_or_init(|| analyze_runtime_captures(&self.view()))
            .as_ref()
            .map_err(Clone::clone)
    }
}

/// Captures are sorted symbol identities, including values forwarded to nested closures.
pub fn analyze_closures(
    view: &HirTreeView<'_>,
) -> Result<HashMap<HirExprId, ClosureCaptureLayout>, String> {
    analyze_captures(view, false)
}

pub fn analyze_runtime_captures(
    view: &HirTreeView<'_>,
) -> Result<HashMap<HirExprId, ClosureCaptureLayout>, String> {
    analyze_captures(view, true)
}

fn analyze_captures(
    view: &HirTreeView<'_>,
    handlers: bool,
) -> Result<HashMap<HirExprId, ClosureCaptureLayout>, String> {
    let hir: &HirProgram = view.program();
    let local = |symbol| {
        hir.symbols
            .get(symbol)
            .is_some_and(|symbol| is_runtime_local(symbol.kind, &symbol.def))
    };
    let mut captures = HashMap::<_, BTreeSet<SymbolId>>::new();
    let mut locals = HashMap::<_, BTreeSet<SymbolId>>::new();
    for (expr, data) in hir.exprs.iter() {
        if matches!(data, HirExpr::Lambda { .. })
            || (handlers && matches!(data, HirExpr::Handler { .. }))
        {
            captures.insert(expr, BTreeSet::new());
            locals.insert(expr, BTreeSet::new());
        }
    }
    if captures.is_empty() {
        return Ok(HashMap::new());
    }
    let scope_index = ClosureScopes::build(&hir.scopes)?;
    let mut declarations = HashMap::new();
    for scope in hir.scopes.iter() {
        for symbol in scope
            .symbols
            .iter()
            .copied()
            .filter(|symbol| local(*symbol))
        {
            if let Some(previous) = declarations.insert(symbol, scope.id)
                && previous != scope.id
            {
                return Err(format!(
                    "local symbol {symbol:?} has multiple declaring scopes"
                ));
            }
            if let Some(closure) = scope_index.nearest(scope.id)? {
                locals
                    .get_mut(&closure.expr)
                    .ok_or("lambda scope has no expression")?
                    .insert(symbol);
            }
        }
    }

    // Each resolved use contributes to every intervening closure, including an
    // outer closure that only forwards the binding to a nested closure.
    for (expr, data) in hir.exprs.iter() {
        let mut record_use = |resolution: &ResolveResult| -> Result<(), String> {
            let symbol = match resolution {
                ResolveResult::Resolved(symbol) => *symbol,
                ResolveResult::PartiallyResolved(partial) => match partial.resolved_prefix {
                    Some(symbol) => symbol,
                    None => return Ok(()),
                },
                _ => return Ok(()),
            };
            if !local(symbol) {
                return Ok(());
            }
            let declaration = *declarations
                .get(&symbol)
                .ok_or_else(|| format!("local symbol {symbol:?} has no declaring scope"))?;
            let scope = view
                .enclosing_scope(HirNodeRef::Expr(expr))
                .ok_or("local use has no enclosing scope")?;
            if !scope_index.contains(declaration, scope)? {
                return Err(format!(
                    "local symbol {symbol:?} is outside the lexical scope of {expr:?}"
                ));
            }
            if handlers {
                use crate::{HirBodyKind, HirOwner};
                let index = view.index();
                let mut owner = HirOwner::Expr(expr);
                loop {
                    let arm = match owner {
                        HirOwner::HandlerArm(arm) => Some(arm),
                        HirOwner::Body(body) => match body.kind {
                            HirBodyKind::HandlerArm(arm) => Some(arm),
                            _ => None,
                        },
                        _ => None,
                    };
                    if let Some(arm) = arm {
                        if !scope_index.contains(hir.handler_arms[arm].scope, declaration)?
                            && let Some(HirOwner::Expr(handler)) = index.handler_arm_owner.get(&arm)
                        {
                            captures
                                .get_mut(handler)
                                .ok_or("handler has no capture layout")?
                                .insert(symbol);
                        }
                    }
                    owner = match owner {
                        HirOwner::Expr(expr) => match index.expr_owner.get(&expr) {
                            Some(owner) => owner,
                            None => break,
                        },
                        HirOwner::Body(body) => match index.body_owner.get(&body) {
                            Some(owner) => *owner,
                            None => break,
                        },
                        HirOwner::Block(block) => match index.block_owner.get(&block) {
                            Some(owner) => owner,
                            None => break,
                        },
                        HirOwner::Stmt(stmt) => match index.stmt_block.get(&stmt) {
                            Some(block) => HirOwner::Block(*block),
                            None => break,
                        },
                        HirOwner::Pattern(pat) => match index.pat_owner.get(&pat) {
                            Some(owner) => owner,
                            None => break,
                        },
                        HirOwner::HandlerArm(arm) => match index.handler_arm_owner.get(&arm) {
                            Some(owner) => *owner,
                            None => break,
                        },
                        HirOwner::Item(_) | HirOwner::Module(_) => break,
                    };
                }
            }
            let mut nearest = scope_index.nearest(scope)?;
            while let Some(closure) = nearest {
                if closure.scope == declaration
                    || !scope_index.contains(declaration, closure.scope)?
                {
                    break;
                }
                captures
                    .get_mut(&closure.expr)
                    .ok_or("lambda scope has no expression")?
                    .insert(symbol);
                nearest = scope_index.outer(closure)?;
            }
            Ok(())
        };
        match data {
            HirExpr::Path(path) => record_use(&path.resolution)?,
            HirExpr::Reflect(reflection) => record_use(&reflection.target.root_path().resolution)?,
            HirExpr::Record(record) => {
                for field in &record.fields {
                    if let HirFieldInit::Shorthand { resolution, .. } = field {
                        record_use(resolution)?;
                    }
                }
            }
            _ => {}
        }
    }
    captures
        .into_iter()
        .map(|(expr, captures)| {
            let locals = locals.remove(&expr).ok_or("missing closure locals")?;
            Ok((
                expr,
                ClosureCaptureLayout {
                    captures: captures.into_iter().collect(),
                    locals: locals.into_iter().collect(),
                },
            ))
        })
        .collect()
}
