use super::*;

impl Compiler<'_> {
    fn literal_block(&self, id: HirBlockId) -> Option<u32> {
        let b = &self.project.hir.blocks[id];
        if !b.stmts.is_empty() {
            return None;
        }
        let (_, N::U128(n)) = self.literals.get(&b.final_expr?)? else {
            return None;
        };
        (*n).try_into().ok()
    }
    // Match a little-endian word assembled from four checked byte reads. Bounds
    // failure re-enters HIR, which raises the original IndexError at its source.
    fn load_le32(&self, total: HirExprId) -> Option<(SymbolId, SymbolId)> {
        use etas_types::value_representation::ValueProjection;
        let p = self.project;
        let symbol = |id| match &p.hir.exprs[id] {
            HirExpr::Path(path) if let ResolveResult::Resolved(symbol) = path.resolution => {
                Some(symbol)
            }
            _ => None,
        };
        let mut sum = total;
        let mut pair = None;
        for lane in (0..4).rev() {
            let mut term = sum;
            if lane > 0 {
                let HirExpr::Binary {
                    op: Bin::Add,
                    lhs,
                    rhs,
                    ..
                } = p.hir.exprs[sum]
                else {
                    return None;
                };
                sum = lhs;
                let HirExpr::Binary {
                    op: Bin::Mul,
                    lhs,
                    rhs,
                    ..
                } = p.hir.exprs[rhs]
                else {
                    return None;
                };
                if self.literals.get(&rhs)?.1 != N::U128(1 << (8 * lane)) {
                    return None;
                }
                term = lhs;
            }
            let HirExpr::Field { base: index, .. } = p.hir.exprs[term] else {
                return None;
            };
            if !matches!(
                self.project.projection(term, 0),
                Some(ValueProjection::NumericBits(P::U8) | ValueProjection::NumericFamilyBits)
            ) {
                return None;
            }
            let HirExpr::Index {
                base, index: at, ..
            } = p.hir.exprs[index]
            else {
                return None;
            };
            if !matches!(
                p.type_store.get(p.types.expression_producer_type(base)?),
                Some(Type::Primitive(P::Bytes))
            ) {
                return None;
            }
            p.types.index_facts.get(&index)?;
            let offset = if lane == 0 {
                at
            } else {
                let HirExpr::Binary {
                    op: Bin::Add,
                    lhs,
                    rhs,
                    ..
                } = p.hir.exprs[at]
                else {
                    return None;
                };
                if self.literals.get(&rhs)?.1 != N::USize(lane) {
                    return None;
                }
                lhs
            };
            let operands = (symbol(base)?, symbol(offset)?);
            if pair.replace(operands).is_some_and(|prev| prev != operands) {
                return None;
            }
        }
        pair
    }
    pub(super) fn expr(&mut self, id: HirExprId, locals: &Locals) -> Option<Val> {
        self.work += 1;
        if self.work >= MAX_EXPANSION || self.project.types.existential_packs.contains_key(&id) {
            return None;
        }
        let e = &self.project.hir.exprs[id];
        if matches!(e, HirExpr::Binary { op: Bin::Add, .. })
            && let Some((bytes, offset)) = self.load_le32(id)
        {
            let Val::Input(input) = locals.get(&bytes)? else {
                return None;
            };
            if !input.steps.is_empty() {
                return None;
            }
            let offset = self.reg_kind(locals.get(&offset)?.clone(), P::USize)?;
            self.work += 20;
            return Some(Val::Reg(self.op(Op::LoadLe32 {
                bytes: input.arg,
                offset,
            })?));
        }
        Some(match e {
            HirExpr::Path(path) => match &path.resolution {
                ResolveResult::Resolved(s) => locals.get(s)?.clone(),
                _ => return None,
            },
            HirExpr::Literal(_) => match self.literals.get(&id)?.1 {
                N::U128(n) => Val::Const(n),
                N::USize(n) => Val::Const(n as u128),
                _ => return None,
            },
            HirExpr::Tuple { elems, .. } | HirExpr::Array { elems, .. } => {
                if elems.len() > MAX_REGS {
                    return None;
                }
                let vals = elems
                    .iter()
                    .map(|e| self.expr(*e, locals))
                    .collect::<Option<Vec<_>>>()?;
                if vals
                    .iter()
                    .any(|v| matches!(v, Val::Array(_) | Val::Tuple(_) | Val::Bytes(_)))
                {
                    return None;
                }
                if matches!(e, HirExpr::Tuple { .. }) {
                    Val::Tuple(vals)
                } else {
                    Val::Array(vals)
                }
            }
            HirExpr::EmptySequence { .. }
                if matches!(
                    self.project
                        .type_store
                        .get(self.project.types.expression_producer_type(id)?),
                    Some(Type::Array(_))
                ) =>
            {
                Val::Array(vec![])
            }
            HirExpr::Record(rec) => {
                let ty = self.project.primitive_constructor(id)?;
                let [etas_hir::HirFieldInit::Named { value, .. }] = rec.fields.as_slice() else {
                    return None;
                };
                let val = self.expr(*value, locals)?;
                match self.project.type_store.get(ty)? {
                    Type::Primitive(P::U8) => Val::Byte(self.reg(val)?),
                    Type::Primitive(P::Bytes) => {
                        let Val::Array(vals) = val else {
                            return None;
                        };
                        Val::Bytes(
                            vals.into_iter()
                                .map(|v| match v {
                                    Val::Byte(r) => Some(r),
                                    _ => None,
                                })
                                .collect::<Option<_>>()?,
                        )
                    }
                    _ => return None,
                }
            }
            HirExpr::Index { base, index, .. } => {
                self.project.types.index_facts.get(&id)?;
                let n = match self.literals.get(index) {
                    Some((_, literal)) => literal.as_usize()?,
                    None => {
                        let Val::Const(n) = self.expr(*index, locals)? else {
                            return None;
                        };
                        n.try_into().ok()?
                    }
                };
                match self.expr(*base, locals)? {
                    Val::Input(mut path) => {
                        path.steps.push(Step::Element(n));
                        Val::Reg(self.reg(Val::Input(path))?)
                    }
                    Val::Array(xs) => xs.get(n)?.clone(),
                    _ => return None,
                }
            }
            HirExpr::If {
                cond,
                then_block,
                else_branch: Some(HirElseBranch::Block(other)),
                ..
            } => {
                let yes = self.literal_block(*then_block)?;
                let no = self.literal_block(*other)?;
                let cond = self.expr(*cond, locals)?;
                let r = self.reg_kind(cond, P::Bool)?;
                Val::Reg(self.op(Op::Select(r, yes, no))?)
            }
            HirExpr::Call {
                args, generic_args, ..
            }
            | HirExpr::MethodCall {
                args, generic_args, ..
            } => {
                if !generic_args.is_empty() {
                    return None;
                }
                let target = super::super::direct_target(self.project, id, args.len())?;
                let vals = args
                    .iter()
                    .map(|arg| {
                        let HirArg::Positional(x) = arg else {
                            return None;
                        };
                        self.expr(*x, locals)
                    })
                    .collect::<Option<_>>()?;
                self.call(target, vals)?
            }
            HirExpr::Binary { op, lhs, rhs, .. } => {
                let a = self.expr(*lhs, locals)?;
                let b = self.expr(*rhs, locals)?;
                match (op, a, b) {
                    (Bin::EqEq, a, b)
                        if matches!(
                            self.project
                                .type_store
                                .get(self.project.types.expression_producer_type(*lhs)?),
                            Some(Type::Primitive(P::USize))
                        ) =>
                    {
                        let a = self.reg_kind(a, P::USize)?;
                        let b = self.reg_kind(b, P::USize)?;
                        Val::Reg(self.op(Op::Equal(a, b))?)
                    }
                    (Bin::Lt, Val::Const(a), Val::Const(b)) => Val::Const(u128::from(a < b)),
                    (Bin::Add, Val::Array(mut a), Val::Array(b)) => {
                        if a.len() + b.len() > MAX_REGS {
                            return None;
                        }
                        a.extend(b);
                        Val::Array(a)
                    }
                    (Bin::Gt, Val::Const(a), Val::Const(b)) => Val::Const(u128::from(a > b)),
                    (Bin::Sub, Val::Const(a), Val::Const(b)) => Val::Const(a.checked_sub(b)?),
                    (Bin::Add, a, b)
                        if matches!(
                            self.project
                                .type_store
                                .get(self.project.types.expression_producer_type(id)?),
                            Some(Type::Primitive(P::USize))
                        ) =>
                    {
                        match (a, b) {
                            (Val::Const(a), Val::Const(b)) => Val::Const(
                                u64::try_from(a).ok()?.checked_add(b.try_into().ok()?)? as u128,
                            ),
                            (a, b) => {
                                let a = self.reg_kind(a, P::USize)?;
                                let b = self.reg_kind(b, P::USize)?;
                                Val::Reg(self.op(Op::Add(a, b))?)
                            }
                        }
                    }
                    (Bin::Add, a, b) => self.add(a, b)?,
                    (Bin::BitXor, a, b) => self.xor(a, b)?,
                    (Bin::Mul, a, b) => {
                        let kind = match self
                            .project
                            .type_store
                            .get(self.project.types.expression_producer_type(id)?)?
                        {
                            Type::Primitive(k @ (P::U128 | P::USize)) => *k,
                            _ => return None,
                        };
                        let a = self.reg_kind(a, kind)?;
                        let b = self.reg_kind(b, kind)?;
                        Val::Reg(self.op(Op::Mul(a, b))?)
                    }
                    (Bin::Rem, a, Val::Const(b)) if b.is_power_of_two() => self.mask(a, b - 1)?,
                    (Bin::Div, a, Val::Const(b)) if b.is_power_of_two() => {
                        let a = self.reg(a)?;
                        Val::Reg(self.op(Op::Shr(a, b.trailing_zeros()))?)
                    }
                    _ => return None,
                }
            }
            _ => return None,
        })
    }
}
