//! Keep the scalar control flow between word kernels in the same evaluator.
//! A call outside the selected graph deoptimizes the whole pure region to HIR.
use super::CheckedHir;
use super::{ArithmeticBody, ArithmeticPrograms, NumericLiterals, Output};
use etas_hir::{
    HirArg, HirBinaryOp as Bin, HirBlockId, HirExpr, HirExprId, HirItem, HirItemId, HirPat,
    HirStmt, ResolveResult, SymbolId,
};
use etas_types::numeric::NumericValue as N;
use etas_types::{
    ItemSignature, PrimitiveType as P, Type,
    value_representation::{ValueLength, ValueProjection},
};
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

#[derive(Clone, Debug, etas_core::RetainedSize, Serialize, Deserialize)]
pub struct Calls {
    pub params: usize,
    pub slots: usize,
    pub code: Vec<Stmt>,
}
#[derive(Clone, Debug, etas_core::RetainedSize, Serialize, Deserialize)]
pub enum Stmt {
    Store(usize, Expr),
    If(Expr, Vec<Stmt>),
    While(Expr, Vec<Stmt>),
    Return(Expr),
}
#[derive(Clone, Debug, etas_core::RetainedSize, Serialize, Deserialize)]
pub enum Expr {
    Slot(usize),
    Number(N),
    BytesLength(Box<Expr>),
    Bits(Box<Expr>),
    Binary(Bin, Box<Expr>, Box<Expr>),
    Call(HirItemId, Vec<Expr>),
}

struct Builder<'a> {
    project: &'a CheckedHir<'a>,
    literals: &'a NumericLiterals,
    slots: HashMap<SymbolId, usize>,
    targets: Vec<HirItemId>,
    size: usize,
}
pub(super) fn prepare(
    project: &CheckedHir,
    literals: &NumericLiterals,
    bodies: &mut ArithmeticPrograms,
) {
    let agents: HashSet<_> = project
        .types
        .agent_methods
        .values()
        .map(|m| m.body)
        .collect();
    let mut candidates = HashMap::new();
    let mut callers = HashMap::<HirItemId, Vec<HirItemId>>::new();
    for (id, item) in project.hir.items.iter() {
        let HirItem::Flow(f) = item else {
            continue;
        };
        let Some(ItemSignature::Flow(sig)) = project.types.item_signatures.get(&id) else {
            continue;
        };
        if bodies.contains_key(&id)
            || f.receiver_mode != etas_hir::HirReceiverMode::None
            || agents.contains(&id)
            || project.hir.item_annotations.contains_key(&id)
            || !sig.generic_params.is_empty()
            || !f.type_params.is_empty()
            || f.params.len() != sig.params.len()
        {
            continue;
        }
        let supported = |t| match project.type_store.get(t) {
            Some(Type::Primitive(P::Bytes | P::U128 | P::USize)) => true,
            Some(Type::Array(element)) => matches!(
                project.type_store.get(*element),
                Some(Type::Primitive(P::U128))
            ),
            _ => false,
        };
        if !supported(sig.output) || !sig.params.iter().all(|t| supported(*t)) {
            continue;
        }
        let Some(block) = f.body.as_block() else {
            continue;
        };
        let mut builder = Builder {
            project,
            literals,
            slots: f.params.iter().enumerate().map(|(i, s)| (*s, i)).collect(),
            targets: vec![],
            size: 0,
        };
        if let Some(code) = builder.block(block)
            && !builder.targets.is_empty()
        {
            for target in builder.targets {
                callers.entry(target).or_default().push(id);
            }
            candidates.insert(
                id,
                Calls {
                    params: f.params.len(),
                    slots: builder.slots.len(),
                    code,
                },
            );
        }
    }
    let mut reachable: Vec<_> = bodies.keys().copied().collect();
    while let Some(callee) = reachable.pop() {
        for caller in callers.remove(&callee).unwrap_or_default() {
            if let Some(plan) = candidates.remove(&caller) {
                bodies.insert(
                    caller,
                    ArithmeticBody {
                        inputs: vec![],
                        instructions: vec![],
                        output: Output::Calls(plan),
                        work: 0,
                    },
                );
                reachable.push(caller);
            }
        }
    }
}
impl Builder<'_> {
    fn block(&mut self, id: HirBlockId) -> Option<Vec<Stmt>> {
        let block = &self.project.hir.blocks[id];
        if block.final_expr.is_some() {
            return None;
        }
        let mut code = Vec::with_capacity(block.stmts.len());
        for id in &block.stmts {
            let stmt = match self.project.hir.stmts[*id] {
                HirStmt::Let { pat, value, .. } | HirStmt::Var { pat, value, .. } => {
                    let HirPat::Binding { symbol, .. } = self.project.hir.pats[pat] else {
                        return None;
                    };
                    let value = self.expr(value)?;
                    let slot = self.slots.len();
                    self.slots.insert(symbol, slot);
                    Stmt::Store(slot, value)
                }
                HirStmt::Assign { target, value, .. } => {
                    let Expr::Slot(slot) = self.expr(target)? else {
                        return None;
                    };
                    Stmt::Store(slot, self.expr(value)?)
                }
                HirStmt::Return { value: Some(x), .. } => Stmt::Return(self.expr(x)?),
                HirStmt::If(id) => {
                    let HirExpr::If {
                        cond,
                        then_block,
                        else_branch: None,
                        ..
                    } = self.project.hir.exprs[id]
                    else {
                        return None;
                    };
                    Stmt::If(self.expr(cond)?, self.block(then_block)?)
                }
                HirStmt::While { cond, body, .. } => {
                    Stmt::While(self.expr(cond)?, self.block(body)?)
                }
                _ => return None,
            };
            code.push(stmt);
        }
        Some(code)
    }
    fn projection(&self, v: Expr, id: HirExprId, index: usize) -> Option<Expr> {
        match self.project.projection(id, index)? {
            ValueProjection::Length(ValueLength::Bytes) => Some(Expr::BytesLength(Box::new(v))),
            ValueProjection::NumericBits(P::USize) | ValueProjection::NumericFamilyBits => {
                Some(Expr::Bits(Box::new(v)))
            }
            _ => None,
        }
    }
    fn expr(&mut self, id: HirExprId) -> Option<Expr> {
        self.size += 1;
        if self.size > 128 || self.project.types.existential_packs.contains_key(&id) {
            return None;
        }
        Some(match &self.project.hir.exprs[id] {
            HirExpr::Literal(_) => Expr::Number(self.literals.get(&id)?.1),
            HirExpr::Path(p) => match &p.resolution {
                ResolveResult::Resolved(s) => Expr::Slot(*self.slots.get(s)?),
                ResolveResult::PartiallyResolved(p) => {
                    let prefix = p.resolved_prefix?;
                    let mut val = Expr::Slot(*self.slots.get(&prefix)?);
                    for index in 0..p.remaining.len() {
                        val = self.projection(val, id, index)?;
                    }
                    val
                }
                _ => return None,
            },
            HirExpr::Field { base, .. } => {
                let val = self.expr(*base)?;
                self.projection(val, id, 0)?
            }
            HirExpr::Binary { op, lhs, rhs, .. }
                if matches!(
                    op,
                    Bin::Add
                        | Bin::Sub
                        | Bin::Mul
                        | Bin::Div
                        | Bin::Rem
                        | Bin::Lt
                        | Bin::LtEq
                        | Bin::EqEq
                ) =>
            {
                let ty = self
                    .project
                    .type_store
                    .get(self.project.types.expression_producer_type(*lhs)?)?;
                if !matches!(ty, Type::Primitive(P::U128 | P::USize))
                    && !matches!((op, ty), (Bin::Add, Type::Array(_)))
                {
                    return None;
                }
                Expr::Binary(*op, Box::new(self.expr(*lhs)?), Box::new(self.expr(*rhs)?))
            }
            HirExpr::Call {
                args, generic_args, ..
            }
            | HirExpr::MethodCall {
                args, generic_args, ..
            } if generic_args.is_empty() => {
                let target = super::direct_target(self.project, id, args.len())?;
                self.targets.push(target);
                Expr::Call(
                    target,
                    args.iter()
                        .map(|arg| {
                            let HirArg::Positional(x) = arg else {
                                return None;
                            };
                            self.expr(*x)
                        })
                        .collect::<Option<_>>()?,
                )
            }
            _ => return None,
        })
    }
}
