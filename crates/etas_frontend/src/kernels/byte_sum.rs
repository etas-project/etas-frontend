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

/// A checked byte transducer. Transition bases, both digits and output weights
/// are ordinary input tables. The arithmetic constants come from source HIR.
#[derive(Clone, Debug, etas_core::RetainedSize, serde::Serialize, serde::Deserialize)]
pub struct ByteTableSum {
    pub bytes: usize,
    pub high: usize,
    pub low: usize,
    pub bases: usize,
    pub weights: usize,
    pub start: usize,
    pub end: usize,
    pub initial: usize,
    pub factor: usize,
    pub bias_high: u64,
    pub radix: u64,
    pub bias_low: u64,
}

pub(super) fn lower(
    p: &CheckedHir,
    literals: &NumericLiterals,
    f: &etas_hir::HirFlowDecl,
    sig: &etas_types::FlowSignature,
) -> Option<Output> {
    let block = &p.hir.blocks[f.body.as_block()?];
    if block.final_expr.is_some() {
        return None;
    }
    let (init, state_init, zero, loop_stmt, ret) = match *block.stmts.as_slice() {
        [init, zero, while_loop, ret]
            if f.params.len() == 4
                && p.type_store.get(sig.output) == Some(&Type::Primitive(P::USize)) =>
        {
            (init, None, zero, while_loop, ret)
        }
        [init, state, zero, while_loop, ret]
            if f.params.len() == 9
                && matches!(p.type_store.get(sig.output), Some(Type::Tuple(ts)) if ts.len() == 2 && ts.iter().all(|t| p.type_store.get(*t) == Some(&Type::Primitive(P::USize)))) =>
        {
            (init, Some(state), zero, while_loop, ret)
        }
        _ => return None,
    };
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
    if literals.get(&z)?.1 != NumericValue::USize(0) {
        return None;
    }
    let HirStmt::While { cond, body, .. } = p.hir.stmts[loop_stmt] else {
        return None;
    };
    let (test, end) = binary(cond, HirBinaryOp::Lt)?;
    let body = &p.hir.blocks[body];
    let (transition, add, step) = match *body.stmts.as_slice() {
        [add, step] if state_init.is_none() => (None, add, step),
        [edge, update, add, step] if state_init.is_some() => (Some((edge, update)), add, step),
        _ => return None,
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
    use etas_types::value_representation::ValueProjection;
    let byte_at = |cast| {
        let HirExpr::Record(rec) = &p.hir.exprs[cast] else {
            return None;
        };
        let [etas_hir::HirFieldInit::Named { value: bits, .. }] = rec.fields.as_slice() else {
            return None;
        };
        let HirExpr::Field { base: byte, .. } = p.hir.exprs[*bits] else {
            return None;
        };
        if p.type_store.get(p.primitive_constructor(cast)?) != Some(&Type::Primitive(P::USize))
            || !matches!(
                p.projection(*bits, 0)?,
                ValueProjection::NumericBits(P::U8) | ValueProjection::NumericFamilyBits
            )
        {
            return None;
        }
        index(byte)
    };
    let ty = |pos: usize| p.type_store.get(sig.params[pos]);
    let usize_array = |pos| matches!(ty(pos), Some(Type::Array(t)) if p.type_store.get(*t) == Some(&Type::Primitive(P::USize)));
    let start = param(initial)?;
    let end = param(end)?;
    let (weights, term) = index(lookup)?;
    let weights = param(weights)?;
    if !usize_array(weights)
        || [start, end]
            .iter()
            .any(|&pos| ty(pos) != Some(&Type::Primitive(P::USize)))
    {
        return None;
    }
    if let (Some(state_init), Some((edge, update))) = (state_init, transition) {
        let (state, z) = var(state_init)?;
        let initial = param(z)?;
        let (prior, multiplier) = binary(acc, HirBinaryOp::Mul)?;
        let factor = param(multiplier)?;
        let HirExpr::Tuple { elems, .. } = &p.hir.exprs[result] else {
            return None;
        };
        let [out, next_state] = elems.as_slice() else {
            return None;
        };
        if local(*out)? != sum
            || local(*next_state)? != state
            || local(prior)? != sum
            || local(term)? != state
            || [initial, factor]
                .iter()
                .any(|&pos| ty(pos) != Some(&Type::Primitive(P::USize)))
        {
            return None;
        }
        let HirStmt::Let { pat, value, .. } = p.hir.stmts[edge] else {
            return None;
        };
        let HirPat::Binding { symbol: key, .. } = p.hir.pats[pat] else {
            return None;
        };
        let (base, byte) = binary(value, HirBinaryOp::Add)?;
        let (bases, which) = index(base)?;
        let bases = param(bases)?;
        let (input, at) = byte_at(byte)?;
        let bytes = param(input)?;
        if local(which)? != state || local(at)? != i || !usize_array(bases) {
            return None;
        }
        let (scaled, low_digit) = binary(assign(update, state)?, HirBinaryOp::Add)?;
        let (high_digit, scale) = binary(scaled, HirBinaryOp::Mul)?;
        let constant = |expr| match literals.get(&expr)?.1 {
            NumericValue::USize(n) => Some(n),
            _ => None,
        };
        let digit = |expr| {
            let (byte, bias) = binary(expr, HirBinaryOp::Sub)?;
            let (table, at) = byte_at(byte)?;
            (local(at)? == key).then_some((param(table)?, constant(bias)?))
        };
        let (high, bias_high) = digit(high_digit)?;
        let (low, bias_low) = digit(low_digit)?;
        if [bytes, high, low]
            .iter()
            .any(|&pos| ty(pos) != Some(&Type::Primitive(P::Bytes)))
        {
            return None;
        }
        return Some(Output::ByteTableSum(ByteTableSum {
            bytes,
            high,
            low,
            bases,
            weights,
            start,
            end,
            initial,
            factor,
            bias_high,
            radix: constant(scale)?,
            bias_low,
        }));
    }
    let (input, offset) = byte_at(term)?;
    let bytes = param(input)?;
    if local(result)? != sum
        || local(acc)? != sum
        || local(offset)? != i
        || ty(bytes) != Some(&Type::Primitive(P::Bytes))
    {
        return None;
    }
    Some(Output::ByteWeightSum(ByteWeightSum {
        bytes,
        weights,
        start,
        end,
    }))
}
