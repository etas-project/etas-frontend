//! Lower a counted sum of weights indexed by bytes. Bounds and arithmetic
//! failures resume at the source loop with its original arguments.
use super::*;
use etas_types::PrimitiveType as P;

#[derive(Clone, Debug, etas_core::RetainedSize, serde::Serialize, serde::Deserialize)]
pub struct ByteWeightSum {
    pub bytes: usize,
    pub weights: usize,
    pub start: usize,
    pub end: usize,
}

pub(super) fn lower(
    p: &CheckedHir,
    literals: &NumericLiterals,
    f: &etas_hir::HirFlowDecl,
    sig: &etas_types::FlowSignature,
) -> Option<ByteWeightSum> {
    let block = &p.hir.blocks[f.body.as_block()?];
    let [init, zero, loop_stmt, ret] = *block.stmts.as_slice() else {
        return None;
    };
    if block.final_expr.is_some()
        || f.params.len() != 4
        || sig.params.len() != 4
        || p.type_store.get(sig.output) != Some(&Type::Primitive(P::USize))
    {
        return None;
    }
    let var = |id| {
        let HirStmt::Var { pat, value, .. } = p.hir.stmts[id] else {
            return None;
        };
        let HirPat::Binding { symbol, .. } = p.hir.pats[pat] else {
            return None;
        };
        Some((symbol, value))
    };
    let local = |id| {
        let HirExpr::Path(ref path) = p.hir.exprs[id] else {
            return None;
        };
        let ResolveResult::Resolved(s) = path.resolution else {
            return None;
        };
        Some(s)
    };
    let param = |expr| {
        let symbol = local(expr)?;
        f.params.iter().position(|s| *s == symbol)
    };
    let binary = |id, operator| {
        let HirExpr::Binary { op, lhs, rhs, .. } = p.hir.exprs[id] else {
            return None;
        };
        (op == operator).then_some((lhs, rhs))
    };
    let (i, initial) = var(init)?;
    let (sum, z) = var(zero)?;
    let HirStmt::Return {
        value: Some(result),
        ..
    } = p.hir.stmts[ret]
    else {
        return None;
    };
    if local(result)? != sum || literals.get(&z)?.1 != NumericValue::USize(0) {
        return None;
    }
    let HirStmt::While { cond, body, .. } = p.hir.stmts[loop_stmt] else {
        return None;
    };
    let (test, end) = binary(cond, HirBinaryOp::Lt)?;
    let body = &p.hir.blocks[body];
    let [add, step] = *body.stmts.as_slice() else {
        return None;
    };
    let assign = |id, symbol| {
        let HirStmt::Assign { target, value, .. } = p.hir.stmts[id] else {
            return None;
        };
        (local(target)? == symbol).then_some(value)
    };
    let (prev, one) = binary(assign(step, i)?, HirBinaryOp::Add)?;
    let (acc, lookup) = binary(assign(add, sum)?, HirBinaryOp::Add)?;
    if body.final_expr.is_some()
        || local(test)? != i
        || local(prev)? != i
        || local(acc)? != sum
        || literals.get(&one)?.1 != NumericValue::USize(1)
    {
        return None;
    }
    let index = |id| {
        let HirExpr::Index { base, index, .. } = p.hir.exprs[id] else {
            return None;
        };
        matches!(
            p.types.index_facts.get(&id)?,
            etas_types::CheckedIndexKind::Sequence { .. }
        )
        .then_some((base, index))
    };
    let (weights, cast) = index(lookup)?;
    let HirExpr::Record(rec) = &p.hir.exprs[cast] else {
        return None;
    };
    let [etas_hir::HirFieldInit::Named { value: bits, .. }] = rec.fields.as_slice() else {
        return None;
    };
    let HirExpr::Field { base: byte, .. } = p.hir.exprs[*bits] else {
        return None;
    };
    let (input, offset) = index(byte)?;
    use etas_types::value_representation::ValueProjection;
    if local(offset)? != i
        || p.type_store.get(p.primitive_constructor(cast)?) != Some(&Type::Primitive(P::USize))
        || !matches!(
            p.projection(*bits, 0)?,
            ValueProjection::NumericBits(P::U8) | ValueProjection::NumericFamilyBits
        )
    {
        return None;
    }
    let kernel = ByteWeightSum {
        bytes: param(input)?,
        weights: param(weights)?,
        start: param(initial)?,
        end: param(end)?,
    };
    let ty = |pos: usize| p.type_store.get(sig.params[pos]);
    let Some(Type::Array(elem)) = ty(kernel.weights) else {
        return None;
    };
    if p.type_store.get(*elem) != Some(&Type::Primitive(P::USize))
        || ty(kernel.bytes) != Some(&Type::Primitive(P::Bytes))
        || [kernel.start, kernel.end]
            .iter()
            .any(|pos| ty(*pos) != Some(&Type::Primitive(P::USize)))
    {
        return None;
    }
    Some(kernel)
}
