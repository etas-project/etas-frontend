//! Byte-driven cursors over immutable data. Branches, byte lanes, strides
//! and projections come from checked HIR, including the tail call.
use super::*;
use etas_hir::{HirArg, HirBlockId, HirFlowDecl, HirLambdaBody, HirMatchArmBody, HirPatId};
use etas_types::{PrimitiveType as P, value_representation::ValueProjection};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, etas_core::RetainedSize, Serialize, Deserialize)]
pub struct BytePiece {
    pub cases: Vec<PieceCase>,
}
#[derive(Clone, Debug, etas_core::RetainedSize, Serialize, Deserialize)]
pub struct PieceCase {
    pub below: u16,
    pub stride: u8,
    pub lanes: Vec<Lane>,
}
#[derive(Clone, Debug, etas_core::RetainedSize, Serialize, Deserialize)]
pub struct Lane {
    pub offset: u8,
    pub mask: u8,
    pub scale: u32,
}
#[derive(Clone, Debug, etas_core::RetainedSize, Serialize, Deserialize)]
pub struct ByteCursor {
    pub next: HirExprId,
    pub bytes: SymbolId,
    pub offset: SymbolId,
    pub reader: HirItemId,
}
#[derive(Clone, Debug, etas_core::RetainedSize, Serialize, Deserialize)]
pub struct Reduction {
    pub iter: HirExprId,
    pub accumulator: SymbolId,
    pub term: Term,
}
#[derive(Clone, Debug, etas_core::RetainedSize, Serialize, Deserialize)]
pub enum Term {
    Constant(u64),
    Utf8Length,
}

struct Matcher<'a> {
    p: &'a CheckedHir<'a>,
    literals: &'a NumericLiterals,
}
impl Matcher<'_> {
    fn local(&self, id: HirExprId) -> Option<SymbolId> {
        let HirExpr::Path(path) = &self.p.hir.exprs[id] else {
            return None;
        };
        let ResolveResult::Resolved(s) = path.resolution else {
            return None;
        };
        Some(s)
    }
    fn binding(&self, id: HirPatId) -> Option<SymbolId> {
        let HirPat::Binding { symbol, .. } = self.p.hir.pats[id] else {
            return None;
        };
        Some(symbol)
    }
    fn int(&self, id: HirExprId) -> Option<u128> {
        self.literals.get(&id)?.1.as_u128()
    }
    fn bin(&self, id: HirExprId, operator: HirBinaryOp) -> Option<(HirExprId, HirExprId)> {
        let HirExpr::Binary { lhs, rhs, op, .. } = self.p.hir.exprs[id] else {
            return None;
        };
        (op == operator).then_some((lhs, rhs))
    }
    fn returned(&self, id: etas_hir::HirStmtId) -> Option<HirExprId> {
        let HirStmt::Return { value, .. } = self.p.hir.stmts[id] else {
            return None;
        };
        value
    }
    fn only_return(&self, id: HirBlockId) -> Option<HirExprId> {
        let b = &self.p.hir.blocks[id];
        let [s] = *b.stmts.as_slice() else {
            return None;
        };
        if b.final_expr.is_some() {
            return None;
        }
        self.returned(s)
    }
    fn record_input(&self, id: HirExprId, primitive: P) -> Option<HirExprId> {
        if self.p.type_store.get(self.p.primitive_constructor(id)?)
            != Some(&Type::Primitive(primitive))
        {
            return None;
        }
        let HirExpr::Record(r) = &self.p.hir.exprs[id] else {
            return None;
        };
        let [etas_hir::HirFieldInit::Named { value, .. }] = r.fields.as_slice() else {
            return None;
        };
        Some(*value)
    }
    fn byte_offset(&self, id: HirExprId, input: SymbolId, at: SymbolId) -> Option<u8> {
        let HirExpr::Field { base, .. } = self.p.hir.exprs[id] else {
            return None;
        };
        if !matches!(
            self.p.projection(id, 0)?,
            ValueProjection::NumericBits(P::U8) | ValueProjection::NumericFamilyBits
        ) {
            return None;
        }
        let HirExpr::Index {
            base: bytes, index, ..
        } = self.p.hir.exprs[base]
        else {
            return None;
        };
        if self.local(bytes)? != input
            || !matches!(
                self.p.types.index_facts.get(&base)?,
                etas_types::CheckedIndexKind::Sequence { .. }
            )
        {
            return None;
        }
        if self.local(index) == Some(at) {
            return Some(0);
        }
        let (offset, delta) = self.bin(index, HirBinaryOp::Add)?;
        if self.local(offset)? != at {
            return None;
        }
        self.int(delta)?.try_into().ok()
    }
    fn lanes(
        &self,
        id: HirExprId,
        input: SymbolId,
        at: SymbolId,
        lead: SymbolId,
        lanes: &mut Vec<Lane>,
    ) -> Option<()> {
        if let Some((left, right)) = self.bin(id, HirBinaryOp::Add) {
            self.lanes(left, input, at, lead, lanes)?;
            return self.lanes(right, input, at, lead, lanes);
        }
        if lanes.len() >= 8 {
            return None;
        }
        let (value, scale) = match self.bin(id, HirBinaryOp::Mul) {
            Some((v, k)) => (v, self.int(k)?.try_into().ok()?),
            None => (id, 1),
        };
        let (value, mask) = match self.bin(value, HirBinaryOp::Rem) {
            Some((v, k)) => {
                let modulus = self.int(k)?;
                if !modulus.is_power_of_two() {
                    return None;
                }
                (v, (modulus - 1).min(255) as u8)
            }
            None => (value, 255),
        };
        let offset = if self.local(value) == Some(lead) {
            0
        } else {
            self.byte_offset(value, input, at)?
        };
        lanes.push(Lane {
            offset,
            mask,
            scale,
        });
        Some(())
    }
    fn piece(&self, f: &HirFlowDecl) -> Option<BytePiece> {
        let [input, at] = *f.params.as_slice() else {
            return None;
        };
        let b = &self.p.hir.blocks[f.body.as_block()?];
        let [first, branches @ .., last] = b.stmts.as_slice() else {
            return None;
        };
        if b.final_expr.is_some() || branches.len() > 8 {
            return None;
        }
        let HirStmt::Let { pat, value, .. } = self.p.hir.stmts[*first] else {
            return None;
        };
        let lead = self.binding(pat)?;
        if self.byte_offset(value, input, at)? != 0 {
            return None;
        }
        let mut cases = vec![];
        for (below, output) in branches
            .iter()
            .map(|stmt| {
                let HirStmt::If(id) = self.p.hir.stmts[*stmt] else {
                    return None;
                };
                let HirExpr::If {
                    cond,
                    then_block,
                    else_branch: None,
                    ..
                } = self.p.hir.exprs[id]
                else {
                    return None;
                };
                let (val, k) = self.bin(cond, HirBinaryOp::Lt)?;
                if self.local(val)? != lead {
                    return None;
                }
                Some((self.int(k)?.try_into().ok()?, self.only_return(then_block)?))
            })
            .chain(std::iter::once(self.returned(*last).map(|out| (256, out))))
            .collect::<Option<Vec<_>>>()?
        {
            let HirExpr::Tuple { elems, .. } = &self.p.hir.exprs[output] else {
                return None;
            };
            let [piece, width] = *elems.as_slice() else {
                return None;
            };
            let array = self.record_input(piece, P::String)?;
            let HirExpr::Array { elems, .. } = &self.p.hir.exprs[array] else {
                return None;
            };
            let [scalar] = *elems.as_slice() else {
                return None;
            };
            let bits = self.record_input(scalar, P::Char)?;
            let mut lanes = vec![];
            self.lanes(bits, input, at, lead, &mut lanes)?;
            let stride: u8 = self.int(width)?.try_into().ok()?;
            if stride == 0 || lanes.iter().any(|lane| lane.offset >= stride) {
                return None;
            }
            // Prove each term and every partial sum fits the executor's word.
            lanes.iter().try_fold(0u32, |sum, l| {
                sum.checked_add(l.scale.checked_mul(u32::from(l.mask))?)
            })?;
            cases.push(PieceCase {
                below,
                stride,
                lanes,
            });
        }
        Some(BytePiece { cases })
    }
    fn variant(&self, path: &etas_hir::ResolvedPath, name: &str) -> Option<()> {
        let ResolveResult::Resolved(s) = path.resolution else {
            return None;
        };
        let symbol = self
            .p
            .hir
            .symbols
            .get(self.p.hir.canonical_source_symbol(s)?)?;
        let (owner, _, variant) = self.p.types.enum_constructor(self.p.type_store, symbol)?;
        let expected = match name {
            "None" | "Some" => self.p.types.known_std_types.option_enum?,
            "Ok" | "Err" => self.p.types.known_std_types.result_enum?,
            _ => return None,
        };
        (owner == expected && variant.name == name).then_some(())
    }
    fn variant_value(&self, id: HirExprId, name: &str) -> Option<()> {
        let HirExpr::Path(p) = &self.p.hir.exprs[id] else {
            return None;
        };
        self.variant(p, name)
    }
    fn cursor(
        &self,
        id: HirItemId,
        f: &HirFlowDecl,
        kernels: &ArithmeticPrograms,
    ) -> Option<ByteCursor> {
        let [bytes, offset] = *f.params.as_slice() else {
            return None;
        };
        let record = self.only_return(f.body.as_block()?)?;
        let HirExpr::Record(rec) = &self.p.hir.exprs[record] else {
            return None;
        };
        let [
            etas_hir::HirFieldInit::Named {
                name, value: next, ..
            },
        ] = rec.fields.as_slice()
        else {
            return None;
        };
        let HirExpr::Lambda {
            params,
            body: HirLambdaBody::Block(block),
            ..
        } = &self.p.hir.exprs[*next]
        else {
            return None;
        };
        if rec.base.is_some() || name != "next" || !params.is_empty() {
            return None;
        }
        let b = &self.p.hir.blocks[*block];
        let [guard, ret] = *b.stmts.as_slice() else {
            return None;
        };
        let HirStmt::If(cond) = self.p.hir.stmts[guard] else {
            return None;
        };
        let HirExpr::If {
            cond,
            then_block,
            else_branch: None,
            ..
        } = self.p.hir.exprs[cond]
        else {
            return None;
        };
        let (at, len) = self.bin(cond, HirBinaryOp::EqEq)?;
        if b.final_expr.is_some() || self.local(at)? != offset {
            return None;
        }
        let HirExpr::Path(path) = &self.p.hir.exprs[len] else {
            return None;
        };
        let ResolveResult::PartiallyResolved(path) = &path.resolution else {
            return None;
        };
        if path.resolved_prefix != Some(bytes)
            || path.remaining.as_slice() != ["length"]
            || self.p.projection(len, 0)?
                != ValueProjection::Length(etas_types::value_representation::ValueLength::Bytes)
        {
            return None;
        }
        self.variant_value(self.only_return(then_block)?, "None")?;
        let HirExpr::Match {
            scrutinee, arms, ..
        } = &self.p.hir.exprs[self.returned(ret)?]
        else {
            return None;
        };
        let HirExpr::Try { expr: call, .. } = self.p.hir.exprs[*scrutinee] else {
            return None;
        };
        let call_args = |call| match &self.p.hir.exprs[call] {
            HirExpr::Call { args, .. } | HirExpr::MethodCall { args, .. } => Some(args.as_slice()),
            _ => None,
        };
        let reader = super::direct_target(self.p, call, 2)?;
        if !matches!(kernels.get(&reader)?.output, Output::BytePiece(_)) {
            return None;
        }
        let [HirArg::Positional(a), HirArg::Positional(b)] = call_args(call)? else {
            return None;
        };
        if self.local(*a)? != bytes || self.local(*b)? != offset {
            return None;
        }
        let [ok, err] = arms.as_slice() else {
            return None;
        };
        let HirPat::Variant { path, args, .. } = &self.p.hir.pats[err.pat] else {
            return None;
        };
        self.variant(path, "Err")?;
        let [pat] = args.as_slice() else { return None };
        if !matches!(self.p.hir.pats[*pat], HirPat::Wildcard { .. }) {
            return None;
        }
        let HirMatchArmBody::Expr(none) = err.body else {
            return None;
        };
        self.variant_value(none, "None")?;
        let HirPat::Variant { path, args, .. } = &self.p.hir.pats[ok.pat] else {
            return None;
        };
        self.variant(path, "Ok")?;
        let [pair] = args.as_slice() else { return None };
        let HirPat::Tuple { elems, .. } = &self.p.hir.pats[*pair] else {
            return None;
        };
        let [piece, width] = *elems.as_slice() else {
            return None;
        };
        let HirMatchArmBody::Expr(some) = ok.body else {
            return None;
        };
        let HirExpr::Call { callee, args, .. } = &self.p.hir.exprs[some] else {
            return None;
        };
        self.variant_value(*callee, "Some")?;
        let [HirArg::Positional(pair)] = args.as_slice() else {
            return None;
        };
        let HirExpr::Tuple { elems, .. } = &self.p.hir.exprs[*pair] else {
            return None;
        };
        let [head, tail] = *elems.as_slice() else {
            return None;
        };
        if self.local(head)? != self.binding(piece)? || super::direct_target(self.p, tail, 2)? != id
        {
            return None;
        }
        let [HirArg::Positional(input), HirArg::Positional(advance)] = call_args(tail)? else {
            return None;
        };
        let (at, stride) = self.bin(*advance, HirBinaryOp::Add)?;
        if self.local(*input)? != bytes
            || self.local(at)? != offset
            || self.local(stride)? != self.binding(width)?
        {
            return None;
        }
        Some(ByteCursor {
            next: *next,
            bytes,
            offset,
            reader,
        })
    }
    fn reduction(&self, pat: HirPatId, iter: HirExprId, body: HirBlockId) -> Option<Reduction> {
        let b = &self.p.hir.blocks[body];
        let [stmt] = *b.stmts.as_slice() else {
            return None;
        };
        if b.final_expr.is_some() {
            return None;
        }
        let HirStmt::Assign { target, value, .. } = self.p.hir.stmts[stmt] else {
            return None;
        };
        let (left, right) = self.bin(value, HirBinaryOp::Add)?;
        let accumulator = self.local(target)?;
        if self.local(left)? != accumulator
            || self
                .p
                .type_store
                .get(self.p.types.expression_producer_type(left)?)
                != Some(&Type::Primitive(P::USize))
        {
            return None;
        }
        let element = match &self.p.hir.pats[pat] {
            HirPat::Binding { symbol, .. } => Some(*symbol),
            HirPat::Wildcard { .. } => None,
            _ => return None,
        };
        let term = if let Some((_, NumericValue::USize(k))) = self.literals.get(&right) {
            Term::Constant(*k)
        } else {
            let HirExpr::Path(path) = &self.p.hir.exprs[right] else {
                return None;
            };
            let ResolveResult::PartiallyResolved(path) = &path.resolution else {
                return None;
            };
            if path.resolved_prefix.is_none()
                || path.resolved_prefix != element
                || path.remaining.len() != 2
                || self.p.projection(right, 0)? != ValueProjection::Utf8
                || self.p.projection(right, 1)?
                    != ValueProjection::Length(etas_types::value_representation::ValueLength::Bytes)
            {
                return None;
            }
            Term::Utf8Length
        };
        Some(Reduction {
            iter,
            accumulator,
            term,
        })
    }
}

pub(super) fn prepare(
    p: &CheckedHir,
    literals: &NumericLiterals,
    kernels: &mut ArithmeticPrograms,
) {
    let m = Matcher { p, literals };
    let agents: HashSet<_> = p.types.agent_methods.values().map(|m| m.body).collect();
    let eligible = |id, f: &HirFlowDecl| {
        let ItemSignature::Flow(sig) = p.types.item_signatures.get(&id)? else {
            return None;
        };
        if sig.params.len() != 2
            || f.params.len() != 2
            || !sig.generic_params.is_empty()
            || !f.type_params.is_empty()
            || f.receiver_mode != etas_hir::HirReceiverMode::None
            || agents.contains(&id)
            || p.hir.item_annotations.contains_key(&id)
            || p.type_store.get(sig.params[0]) != Some(&Type::Primitive(P::Bytes))
            || p.type_store.get(sig.params[1]) != Some(&Type::Primitive(P::USize))
        {
            return None;
        }
        Some(sig.output)
    };
    let body = |output| ArithmeticBody {
        inputs: vec![],
        instructions: vec![],
        output,
        work: 0,
    };
    for (id, item) in p.hir.items.iter() {
        let HirItem::Flow(f) = item else { continue };
        let Some(ty) = eligible(id, f) else { continue };
        if let Some(Type::Tuple(ts)) = p.type_store.get(ty)
            && ts.len() == 2
            && p.type_store.get(ts[0]) == Some(&Type::Primitive(P::String))
            && p.type_store.get(ts[1]) == Some(&Type::Primitive(P::USize))
            && let Some(piece) = m.piece(f)
        {
            kernels.insert(id, body(Output::BytePiece(piece)));
        }
    }
    for (id, item) in p.hir.items.iter() {
        let HirItem::Flow(f) = item else { continue };
        let Some(ty) = eligible(id, f) else { continue };
        if let Some(Type::Applied { constructor, args }) = p.type_store.get(ty)
            && Some(etas_types::TypeId(constructor.0)) == p.types.known_std_types.source_iterator
            && args.len() == 1
            && p.type_store.get(args[0]) == Some(&Type::Primitive(P::String))
            && let Some(cursor) = m.cursor(id, f, kernels)
        {
            kernels.insert(id, body(Output::ByteCursor(cursor)));
        }
    }
    let mut loops = std::collections::BTreeMap::<_, Vec<_>>::new();
    for (_, stmt) in p.hir.stmts.iter() {
        if let HirStmt::For {
            pat, iter, body, ..
        } = *stmt
            && let Some(reduction) = m.reduction(pat, iter, body)
            && let Some(&item) = p.hir.index().expr_item.get(&iter)
        {
            loops.entry(item).or_default().push(reduction);
        }
    }
    for (id, loops) in loops {
        kernels
            .entry(id)
            .or_insert_with(|| body(Output::Reductions(loops)));
    }
}
