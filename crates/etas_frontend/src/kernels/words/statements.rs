use super::*;

impl Compiler<'_> {
    pub(super) fn call(&mut self, id: HirItemId, args: Vec<Val>) -> Option<Val> {
        let HirItem::Flow(f) = &self.project.hir.items[id] else {
            return None;
        };
        let ItemSignature::Flow(sig) = self.project.types.item_signatures.get(&id)? else {
            return None;
        };
        if self.agents.contains(&id)
            || self.project.hir.item_annotations.contains_key(&id)
            || f.receiver_mode == etas_hir::HirReceiverMode::Updating
            || !sig.generic_params.is_empty()
            || !f.type_params.is_empty()
            || f.params.len() != args.len()
            || self.stack.len() >= 8
            || self.stack.contains(&id)
            || self.work >= MAX_EXPANSION
        {
            return None;
        }
        if !self.stack.is_empty() && !self.callees.contains(&id) {
            self.callees.push(id);
        }
        if let Some(leaf) = self.leaves.get(&id) {
            return self.leaf(leaf, args);
        }
        let block = &self.project.hir.blocks[f.body.as_block()?];
        let (stmts, result) = match block.final_expr {
            Some(x) => (block.stmts.as_slice(), x),
            None => {
                let (last, body) = block.stmts.split_last()?;
                let HirStmt::Return { value: Some(x), .. } = self.project.hir.stmts[*last] else {
                    return None;
                };
                (body, x)
            }
        };
        if self.project.types.expression_producer_type(result) != Some(sig.output) {
            return None;
        }
        self.stack.push(id);
        if self.stack.len() == 1
            && let Some(form) = self.fold_form(f, stmts, result)
        {
            let out = self.compile_fold(f, form)?;
            self.stack.pop();
            return Some(out);
        }
        let mut locals = f.params.iter().copied().zip(args).collect();
        self.stmts(stmts, &mut locals)?;
        let v = self.expr(result, &locals)?;
        self.stack.pop();
        Some(v)
    }

    fn local(&self, id: HirExprId) -> Option<SymbolId> {
        let HirExpr::Path(ref path) = self.project.hir.exprs[id] else {
            return None;
        };
        let ResolveResult::Resolved(s) = path.resolution else {
            return None;
        };
        Some(s)
    }

    // Recognize the canonical counted reduction. The source controls the seed,
    // trip count and entire body. The only backedge values are the array and i.
    fn fold_form(
        &self,
        f: &etas_hir::HirFlowDecl,
        stmts: &[etas_hir::HirStmtId],
        result: HirExprId,
    ) -> Option<FoldForm> {
        let [seed, index, loop_stmt] = stmts else {
            return None;
        };
        let var = |id| {
            let HirStmt::Var { pat, value, .. } = self.project.hir.stmts[id] else {
                return None;
            };
            let HirPat::Binding { symbol, .. } = self.project.hir.pats[pat] else {
                return None;
            };
            Some((symbol, value))
        };
        let (acc, initial) = var(*seed)?;
        let (i, zero) = var(*index)?;
        if self.local(result)? != acc || self.literals.get(&zero)?.1 != N::USize(0) {
            return None;
        }
        let HirStmt::While { cond, body, .. } = self.project.hir.stmts[*loop_stmt] else {
            return None;
        };
        let HirExpr::Binary {
            op: Bin::Lt,
            lhs,
            rhs,
            ..
        } = self.project.hir.exprs[cond]
        else {
            return None;
        };
        if self.local(lhs)? != i {
            return None;
        }
        let param = |x| f.params.iter().position(|p| *p == x);
        let count = param(self.local(rhs)?)?;
        let seed = param(self.local(initial)?)?;
        let b = &self.project.hir.blocks[body];
        if b.final_expr.is_some() {
            return None;
        }
        let (inc, _) = b.stmts.split_last()?;
        let HirStmt::Assign { target, value, .. } = self.project.hir.stmts[*inc] else {
            return None;
        };
        let HirExpr::Binary {
            op: Bin::Add,
            lhs,
            rhs,
            ..
        } = self.project.hir.exprs[value]
        else {
            return None;
        };
        if self.local(target)? != i
            || self.local(lhs)? != i
            || self.literals.get(&rhs)?.1 != N::USize(1)
        {
            return None;
        }
        Some(FoldForm {
            fold: Fold { seed, count },
            acc,
            i,
            body,
        })
    }
    fn compile_fold(&mut self, f: &etas_hir::HirFlowDecl, form: FoldForm) -> Option<Val> {
        let mut locals: Locals = f
            .params
            .iter()
            .enumerate()
            .map(|(arg, s)| (*s, Val::Input(Input { arg, steps: vec![] })))
            .collect();
        locals.insert(
            form.acc,
            Val::Input(Input {
                arg: f.params.len(),
                steps: vec![],
            }),
        );
        let index = self.op(Op::Index)?;
        locals.insert(form.i, Val::Reg(index));
        let (_, body) = self.project.hir.blocks[form.body].stmts.split_last()?;
        self.stmts(body, &mut locals)?;
        if !matches!(locals.get(&form.i),Some(Val::Reg(x)) if *x==index) {
            return None;
        }
        let out = locals.remove(&form.acc)?;
        if !matches!(&out, Val::Array(xs) if xs.len()<=MAX_CARRY) {
            return None;
        }
        self.fold = Some(form.fold);
        self.work += 4;
        Some(out)
    }

    fn bind(&mut self, pat: HirPatId, v: Val, locals: &mut Locals) -> Option<()> {
        match (&self.project.hir.pats[pat], v) {
            (HirPat::Binding { symbol, .. }, v) => {
                locals.insert(*symbol, v);
            }
            (HirPat::Tuple { elems, .. }, Val::Tuple(xs)) if elems.len() == xs.len() => {
                for (p, x) in elems.iter().zip(xs) {
                    self.bind(*p, x, locals)?;
                }
            }
            (HirPat::Tuple { elems, .. }, Val::Input(input)) => {
                for (n, p) in elems.iter().enumerate() {
                    let mut path = input.clone();
                    path.steps.push(Step::Tuple(n, elems.len()));
                    self.bind(*p, Val::Input(path), locals)?;
                }
            }
            _ => return None,
        }
        Some(())
    }

    fn stmts(&mut self, stmts: &[etas_hir::HirStmtId], locals: &mut Locals) -> Option<()> {
        for stmt in stmts {
            self.work += 1;
            if self.work >= MAX_EXPANSION {
                return None;
            }
            match self.project.hir.stmts[*stmt] {
                HirStmt::Let { pat, value, .. } | HirStmt::Var { pat, value, .. } => {
                    let x = self.expr(value, locals)?;
                    self.bind(pat, x, locals)?;
                }
                HirStmt::Assign { target, value, .. } => {
                    let HirExpr::Path(ref p) = self.project.hir.exprs[target] else {
                        return None;
                    };
                    let ResolveResult::Resolved(sym) = p.resolution else {
                        return None;
                    };
                    let x = self.expr(value, locals)?;
                    *locals.get_mut(&sym)? = x;
                }
                HirStmt::While { cond, body, .. } => {
                    let b = &self.project.hir.blocks[body];
                    if b.final_expr.is_some() {
                        return None;
                    }
                    for i in 0..=32 {
                        match self.expr(cond, locals)? {
                            Val::Const(0) => break,
                            Val::Const(1) if i < 32 => self.stmts(&b.stmts, locals)?,
                            _ => return None,
                        }
                    }
                }
                _ => return None,
            }
        }
        Some(())
    }
}
