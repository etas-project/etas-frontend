use super::program::{LowerCtx, PreludeContext};
use crate::*;
use etas_syntax::ast::{self, *};

impl LowerCtx {
    pub(super) fn lower_expr(
        &mut self,
        expr: &Expr,
        scope: ScopeId,
        item_id: HirItemId,
    ) -> HirExprId {
        let span = expr.span();
        if let Some((head, tail)) = self.value_cons_operands(expr, scope) {
            let head = self.lower_expr(&head, scope, item_id);
            let tail = self.lower_expr(&tail, scope, item_id);
            return self.alloc_expr(HirExpr::ListCons { head, tail, span }, span);
        }
        if self.hir.source_standard_types {
            match expr {
                Expr::Range(range) => {
                    let path = ast::Path {
                        member: false,
                        segments: ["std", "collections", "Range"]
                            .into_iter()
                            .map(|text| ast::Name {
                                text: text.to_owned(),
                                span,
                            })
                            .collect(),
                        span,
                    };
                    let path =
                        self.resolve_path_in_context(&path, scope, true, PreludeContext::Type);
                    let start = self.lower_expr(&range.start, scope, item_id);
                    let end = self.lower_expr(&range.end, scope, item_id);
                    let include_start = matches!(range.bounds, RangeBounds::ClosedOpen);
                    let include_end = matches!(range.bounds, RangeBounds::OpenClosed);
                    let include_start = self.alloc_expr(
                        HirExpr::Literal(HirLiteral::Bool {
                            value: include_start,
                            span,
                        }),
                        span,
                    );
                    let include_end = self.alloc_expr(
                        HirExpr::Literal(HirLiteral::Bool {
                            value: include_end,
                            span,
                        }),
                        span,
                    );
                    return self.alloc_expr(
                        HirExpr::Record(Box::new(HirRecordExpr {
                            base: None,
                            injections: None,
                            path: Some(Box::new(path)),
                            generic_args: Default::default(),
                            span,
                            fields: [
                                ("start", start),
                                ("end", end),
                                ("include_start", include_start),
                                ("include_end", include_end),
                            ]
                            .into_iter()
                            .map(|(name, value)| HirFieldInit::Named {
                                name: name.into(),
                                value,
                                span,
                            })
                            .collect(),
                        })),
                        span,
                    );
                }
                Expr::Set { elems, .. } => {
                    let elems = elems
                        .iter()
                        .map(|elem| self.lower_expr(elem, scope, item_id))
                        .collect();
                    return self.lower_source_collection_literal(
                        "Set",
                        "from_list",
                        elems,
                        scope,
                        span,
                    );
                }
                Expr::Map(map) => {
                    let mut entries = Vec::with_capacity(map.entries.len());
                    for entry in &map.entries {
                        let key = self.lower_expr(&entry.key, scope, item_id);
                        let value = self.lower_expr(&entry.value, scope, item_id);
                        entries.push(self.alloc_expr(
                            HirExpr::Tuple {
                                elems: vec![key, value],
                                span: entry.span,
                            },
                            entry.span,
                        ));
                    }
                    return self.lower_source_collection_literal(
                        "Map",
                        "from_entries",
                        entries,
                        scope,
                        span,
                    );
                }
                _ => {}
            }
        }
        match expr {
            Expr::Limited(limited) => {
                let bounds = self.lower_local_limits(&limited.annotations, scope, item_id);
                let body = self.lower_block(&limited.block, scope, item_id);
                return self.alloc_expr(
                    HirExpr::Limited {
                        bounds,
                        body,
                        target: HirLimitTarget::Block,
                        span,
                    },
                    span,
                );
            }
            Expr::Handle(handle) => return self.lower_handle_expr(handle, scope, item_id),
            Expr::Match(match_expr) => return self.lower_match_expr(match_expr, scope, item_id),
            Expr::Lambda(lambda) => return self.lower_lambda_expr(lambda, scope, item_id),
            Expr::MethodCall(_) => return self.lower_method_call_chain(expr, scope, item_id),
            Expr::Binary(binary) if logical_chain_op(binary.op) => {
                return self.lower_logical_binary_chain(expr, binary.op, scope, item_id);
            }
            _ => {}
        }

        let hir_expr = match expr {
            Expr::Limited(_) => unreachable!("limited expression lowered above"),
            Expr::Literal(lit) => HirExpr::Literal(match lit {
                Literal::Bool { value, span } => HirLiteral::Bool {
                    value: *value,
                    span: *span,
                },
                Literal::Int { text, span } => HirLiteral::Int {
                    text: text.as_str().into(),
                    span: *span,
                },
                Literal::Float { text, span } => HirLiteral::Float {
                    text: text.as_str().into(),
                    span: *span,
                },
                Literal::String { value, span } => HirLiteral::String {
                    value: value.as_str().into(),
                    span: *span,
                },
                Literal::Char { value, span } => HirLiteral::Char {
                    value: *value,
                    span: *span,
                },
            }),
            Expr::Path(path) => HirExpr::Path(self.resolve_path_in_context(
                path,
                scope,
                true,
                PreludeContext::Value,
            )),
            Expr::Reflect(reflection) => {
                HirExpr::Reflect(Box::new(self.lower_reflection(reflection, scope, item_id)))
            }
            Expr::Record(record) => {
                let path = record
                    .path
                    .as_ref()
                    .map(|path| self.resolve_path(path, scope, true));
                let base = path
                    .as_ref()
                    .filter(|path| match path.resolution {
                        ResolveResult::Resolved(symbol) => {
                            let symbol = self
                                .hir
                                .source_import_targets
                                .get(&symbol)
                                .copied()
                                .unwrap_or(symbol);
                            self.symbols.get(symbol).is_some_and(|symbol| {
                                matches!(
                                    symbol.kind,
                                    SymbolKind::Local
                                        | SymbolKind::Param
                                        | SymbolKind::TopLevelLet
                                        | SymbolKind::Field
                                )
                            })
                        }
                        ResolveResult::PartiallyResolved(ref partial) => {
                            partial.reason == PartialResolutionReason::MemberRequiresTypeChecking
                        }
                        _ => false,
                    })
                    .cloned()
                    .map(|path| self.alloc_expr(HirExpr::Path(path), record.span));
                HirExpr::Record(Box::new(HirRecordExpr {
                    base,
                    injections: None,
                    path: path.map(Box::new),
                    generic_args: record
                        .generic_args
                        .iter()
                        .map(|arg| self.lower_generic_arg(arg, scope, item_id))
                        .collect(),
                    fields: record
                        .fields
                        .iter()
                        .map(|field| self.lower_field_init(field, scope, item_id))
                        .collect(),
                    span: record.span,
                }))
            }
            Expr::EmptyRecordOrMap { span } => HirExpr::EmptyRecordOrMap { span: *span },
            Expr::Tuple { elems, span } => HirExpr::Tuple {
                elems: elems
                    .iter()
                    .map(|elem| self.lower_expr(elem, scope, item_id))
                    .collect(),
                span: *span,
            },
            Expr::Array { elems, span } => HirExpr::Array {
                elems: elems
                    .iter()
                    .map(|elem| self.lower_expr(elem, scope, item_id))
                    .collect(),
                span: *span,
            },
            Expr::List { elems, span } => HirExpr::List {
                elems: elems
                    .iter()
                    .map(|elem| self.lower_expr(elem, scope, item_id))
                    .collect(),
                span: *span,
            },
            Expr::ListCons { head, tail, span } => HirExpr::ListCons {
                head: self.lower_expr(head, scope, item_id),
                tail: self.lower_expr(tail, scope, item_id),
                span: *span,
            },
            Expr::EmptySequence { span } => HirExpr::EmptySequence { span: *span },
            Expr::Map(map) => HirExpr::Map {
                entries: map
                    .entries
                    .iter()
                    .map(|entry| HirMapEntry {
                        key: self.lower_expr(&entry.key, scope, item_id),
                        value: self.lower_expr(&entry.value, scope, item_id),
                        span: entry.span,
                    })
                    .collect(),
                span: map.span,
            },
            Expr::Set { elems, span } => HirExpr::Set {
                elems: elems
                    .iter()
                    .map(|elem| self.lower_expr(elem, scope, item_id))
                    .collect(),
                span: *span,
            },
            Expr::Range(range) => HirExpr::Range {
                start: self.lower_expr(&range.start, scope, item_id),
                end: self.lower_expr(&range.end, scope, item_id),
                bounds: match range.bounds {
                    RangeBounds::ClosedOpen => HirRangeBounds::ClosedOpen,
                    RangeBounds::OpenClosed => HirRangeBounds::OpenClosed,
                },
                span: range.span,
            },
            Expr::Call(call) => HirExpr::Call {
                callee: self.lower_expr(&call.callee, scope, item_id),
                generic_args: call
                    .generic_args
                    .iter()
                    .map(|arg| self.lower_generic_arg(arg, scope, item_id))
                    .collect(),
                args: call
                    .args
                    .iter()
                    .map(|arg| self.lower_arg(arg, scope, item_id))
                    .collect(),
                span: call.span,
            },
            Expr::MethodCall(call) => HirExpr::MethodCall {
                receiver: self.lower_expr(&call.receiver, scope, item_id),
                method: call.method.text.as_str().into(),
                generic_args: call
                    .generic_args
                    .iter()
                    .map(|arg| self.lower_generic_arg(arg, scope, item_id))
                    .collect(),
                args: call
                    .args
                    .iter()
                    .map(|arg| self.lower_arg(arg, scope, item_id))
                    .collect(),
                span: call.span,
            },
            Expr::SpecMethodCall(call) => HirExpr::SpecMethodCall {
                receiver: self.lower_expr(&call.receiver, scope, item_id),
                selection: Box::new(crate::HirSpecMethodTypes {
                    spec_path: self.resolve_path(&call.spec_path, scope, true),
                    spec_args: call
                        .spec_args
                        .iter()
                        .map(|arg| self.lower_type(arg, scope, item_id))
                        .collect(),
                    generic_args: call
                        .generic_args
                        .iter()
                        .map(|arg| self.lower_generic_arg(arg, scope, item_id))
                        .collect(),
                }),
                method: call.method.text.as_str().into(),
                args: call
                    .args
                    .iter()
                    .map(|arg| self.lower_arg(arg, scope, item_id))
                    .collect(),
                span: call.span,
            },
            Expr::Perform(perform) => {
                let action =
                    self.lower_action_ref(&perform.effect, &perform.action, scope, item_id);
                if action.effect.path.segments.is_empty() {
                    HirExpr::Error { span: perform.span }
                } else {
                    HirExpr::Perform {
                        action: Box::new(action),
                        generic_args: perform
                            .generic_args
                            .iter()
                            .map(|arg| self.lower_generic_arg(arg, scope, item_id))
                            .collect(),
                        args: perform
                            .args
                            .iter()
                            .map(|arg| self.lower_arg(arg, scope, item_id))
                            .collect(),
                        span: perform.span,
                    }
                }
            }
            Expr::Infer(infer) => {
                if let Some(action) = self.resolve_compiler_action(
                    etas_std::CompilerActionRole::AgentInference,
                    infer.span,
                ) {
                    HirExpr::Infer {
                        action: Box::new(action),
                        generic_args: infer
                            .generic_args
                            .iter()
                            .map(|arg| self.lower_generic_arg(arg, scope, item_id))
                            .collect(),
                        args: self.lower_infer_arguments(infer, scope, item_id).into(),
                        span: infer.span,
                    }
                } else {
                    self.diagnostics
                        .unresolved_effect_action("agent inference compiler action", infer.span);
                    HirExpr::Error { span: infer.span }
                }
            }
            Expr::Handle(_) => {
                unreachable!("handle expressions are lowered with a preallocated id")
            }
            Expr::StageCompose(compose) => HirExpr::StageCompose {
                stages: compose
                    .stages
                    .iter()
                    .map(|stage| self.lower_stage(stage, scope, item_id))
                    .collect(),
                span: compose.span,
            },
            Expr::Pipeline(pipeline) => HirExpr::Pipeline {
                input: self.lower_expr(&pipeline.input, scope, item_id),
                stages: pipeline
                    .stages
                    .iter()
                    .map(|stage| self.lower_stage(stage, scope, item_id))
                    .collect(),
                span: pipeline.span,
            },
            Expr::Field(field) => HirExpr::Field {
                base: self.lower_expr(&field.receiver, scope, item_id),
                field: field.field.text.clone(),
                span: field.span,
            },
            Expr::Index(index) => HirExpr::Index {
                base: self.lower_expr(&index.receiver, scope, item_id),
                index: self.lower_expr(&index.index, scope, item_id),
                span: index.span,
            },
            Expr::Slice(slice) => HirExpr::Slice {
                base: self.lower_expr(&slice.receiver, scope, item_id),
                start: self.lower_expr(&slice.start, scope, item_id),
                end: self.lower_expr(&slice.end, scope, item_id),
                bounds: match slice.bounds {
                    etas_syntax::ast::RangeBounds::ClosedOpen => HirRangeBounds::ClosedOpen,
                    etas_syntax::ast::RangeBounds::OpenClosed => HirRangeBounds::OpenClosed,
                },
                span: slice.span,
            },
            Expr::Try(try_expr) => HirExpr::Try {
                expr: self.lower_expr(&try_expr.expr, scope, item_id),
                span: try_expr.span,
            },
            Expr::Unary(unary) => HirExpr::Unary {
                op: unary.op,
                expr: self.lower_expr(&unary.expr, scope, item_id),
                span: unary.span,
            },
            Expr::Binary(binary) => HirExpr::Binary {
                op: binary.op,
                lhs: self.lower_expr(&binary.lhs, scope, item_id),
                rhs: self.lower_expr(&binary.rhs, scope, item_id),
                span: binary.span,
            },
            Expr::If(if_expr) => HirExpr::If {
                cond: self.lower_expr(&if_expr.condition, scope, item_id),
                then_block: self.lower_block(&if_expr.then_branch, scope, item_id),
                else_branch: Some(HirElseBranch::Block(self.lower_block(
                    &if_expr.else_branch,
                    scope,
                    item_id,
                ))),
                span: if_expr.span,
            },
            Expr::Match(_) => unreachable!("match expressions are lowered with a preallocated id"),
            Expr::Lambda(_) => {
                unreachable!("lambda expressions are lowered with a preallocated id")
            }
            Expr::Block(block) => HirExpr::Block(self.lower_block(&block.block, scope, item_id)),
            Expr::Handler(handler) => {
                let id = self.hir.exprs.alloc(HirExpr::Error { span: handler.span });
                self.source_map.map_expr(id, handler.span);
                let handlers = self.lower_handler_arms(&handler.block, id, scope, item_id);
                *self.hir.exprs.get_mut(id).unwrap() = HirExpr::Handler {
                    handlers,
                    span: handler.span,
                };
                return id;
            }
            Expr::Error(span) => HirExpr::Error { span: *span },
        };
        self.alloc_expr(hir_expr, span)
    }

    // The parser gives an ambiguous `path::name` the precedence of a member.
    // A value owner makes it a cons instead. Keep tighter operations on their
    // own operand and attach any following cons to the right.
    fn value_cons_operands(&mut self, expr: &Expr, scope: ScopeId) -> Option<(Expr, Expr)> {
        let candidate = match expr {
            Expr::ListCons { head, .. } => head.as_ref(),
            Expr::MethodCall(call) if !call.associated => call.receiver.as_ref(),
            Expr::Field(field) => field.receiver.as_ref(),
            Expr::Index(index) => index.receiver.as_ref(),
            Expr::Binary(binary) if matches!(binary.lhs.as_ref(),Expr::Path(p) if p.member) => {
                binary.lhs.as_ref()
            }
            Expr::Binary(binary) => binary.rhs.as_ref(),
            _ => expr,
        };
        let Expr::Path(path) = candidate else {
            return None;
        };
        if !path.member {
            return None;
        }
        let (last, segments) = path.segments.split_last()?;
        let prefix = ast::Path {
            member: false,
            span: segments.first()?.span.cover(segments.last()?.span),
            segments: segments.to_vec(),
        };
        let owner = self.resolve_path_in_context(&prefix, scope, false, PreludeContext::Value);
        if !self.is_value_path(&owner) {
            return None;
        }
        let left = Expr::Path(prefix);
        let right = Expr::Path(ast::Path {
            member: false,
            segments: vec![last.clone()],
            span: last.span,
        });
        let mut span = expr.span();
        span.range.start = last.span.range.start;
        let right = match expr {
            Expr::ListCons { tail, .. } => Expr::ListCons {
                head: Box::new(right),
                tail: tail.clone(),
                span,
            },
            Expr::MethodCall(call) => Expr::MethodCall(MethodCallExpr {
                receiver: Box::new(right),
                span,
                ..call.clone()
            }),
            Expr::Field(field) => Expr::Field(FieldExpr {
                receiver: Box::new(right),
                span,
                ..field.clone()
            }),
            Expr::Index(index) => Expr::Index(IndexExpr {
                receiver: Box::new(right),
                span,
                ..index.clone()
            }),
            Expr::Binary(binary) if std::ptr::eq(candidate, binary.lhs.as_ref()) => {
                Expr::Binary(BinaryExpr {
                    lhs: Box::new(right),
                    span,
                    ..binary.clone()
                })
            }
            Expr::Binary(binary) => {
                let span = binary.lhs.span().cover(left.span());
                return Some((
                    Expr::Binary(BinaryExpr {
                        rhs: Box::new(left),
                        span,
                        ..binary.clone()
                    }),
                    right,
                ));
            }
            _ => right,
        };
        Some((left, right))
    }

    fn lower_method_call_chain(
        &mut self,
        expr: &Expr,
        scope: ScopeId,
        item_id: HirItemId,
    ) -> HirExprId {
        let mut calls = Vec::new();
        let mut current = expr;
        while let Expr::MethodCall(call) = current {
            calls.push(call);
            current = call.receiver.as_ref();
        }

        let mut receiver = self.lower_expr(current, scope, item_id);
        for call in calls.into_iter().rev() {
            if let HirExpr::Path(path) = &self.hir.exprs[receiver]
                && let ResolveResult::Resolved(owner) = path.resolution
            {
                if self.is_member_owner(owner) {
                    if !call.associated {
                        self.require_member_separator(call.method.span);
                    }
                } else if call.associated
                    && self.symbols.get(owner).is_some_and(|s| {
                        matches!(
                            s.kind,
                            SymbolKind::Param
                                | SymbolKind::Local
                                | SymbolKind::TopLevelLet
                                | SymbolKind::Field
                        )
                    })
                {
                    let tail = self.lower_expr(
                        &Expr::Call(CallExpr {
                            callee: Box::new(Expr::Path(ast::Path {
                                member: false,
                                segments: vec![call.method.clone()],
                                span: call.method.span,
                            })),
                            generic_args: call.generic_args.clone(),
                            args: call.args.clone(),
                            span: call.method.span.cover(call.span),
                        }),
                        scope,
                        item_id,
                    );
                    receiver = self.alloc_expr(
                        HirExpr::ListCons {
                            head: receiver,
                            tail,
                            span: call.span,
                        },
                        call.span,
                    );
                    continue;
                }
            }
            let namespace_call =
                self.lower_std_namespace_callee(receiver, &call.method, call.associated);
            let mut generic_args = Vec::new();
            if !call.owner_args.is_empty() {
                if namespace_call {
                    // Enum constructors use the enum's parameters as their own.
                    generic_args.extend(
                        call.owner_args
                            .iter()
                            .map(|arg| HirGenericArg::Type(self.lower_type(arg, scope, item_id))),
                    );
                } else if let Expr::Path(path) = call.receiver.as_ref() {
                    let ty = self.lower_type(
                        &TypeExpr::Path {
                            path: path.clone(),
                            args: call.owner_args.clone(),
                            span: path.span.cover(call.owner_args.last().unwrap().span()),
                        },
                        scope,
                        item_id,
                    );
                    self.hir.explicit_method_owners.insert(receiver, ty);
                }
            }
            generic_args.extend(
                call.generic_args
                    .iter()
                    .map(|arg| self.lower_generic_arg(arg, scope, item_id)),
            );
            let args = call
                .args
                .iter()
                .map(|arg| self.lower_arg(arg, scope, item_id))
                .collect();
            let hir_expr = if namespace_call {
                HirExpr::Call {
                    callee: receiver,
                    generic_args: generic_args.into(),
                    args,
                    span: call.span,
                }
            } else {
                HirExpr::MethodCall {
                    receiver,
                    method: call.method.text.as_str().into(),
                    generic_args: generic_args.into(),
                    args,
                    span: call.span,
                }
            };
            receiver = self.alloc_expr(hir_expr, call.span);
        }
        receiver
    }

    fn lower_logical_binary_chain(
        &mut self,
        expr: &Expr,
        op: BinaryOp,
        scope: ScopeId,
        item_id: HirItemId,
    ) -> HirExprId {
        let mut leaves = Vec::new();
        let mut current = expr;
        loop {
            match current {
                Expr::Binary(binary) if binary.op == op => {
                    leaves.push(binary.rhs.as_ref());
                    current = binary.lhs.as_ref();
                }
                _ => {
                    leaves.push(current);
                    break;
                }
            }
        }
        leaves.reverse();

        let mut nodes = leaves
            .into_iter()
            .map(|leaf| {
                let id = self.lower_expr(leaf, scope, item_id);
                (id, leaf.span())
            })
            .collect::<Vec<_>>();

        while nodes.len() > 1 {
            let mut next = Vec::with_capacity(nodes.len().div_ceil(2));
            let mut iter = nodes.into_iter();
            while let Some((lhs, lhs_span)) = iter.next() {
                if let Some((rhs, rhs_span)) = iter.next() {
                    let span = lhs_span.cover(rhs_span);
                    let id = self.alloc_expr(HirExpr::Binary { op, lhs, rhs, span }, span);
                    next.push((id, span));
                } else {
                    next.push((lhs, lhs_span));
                }
            }
            nodes = next;
        }

        nodes
            .pop()
            .map(|(id, _)| id)
            .expect("logical binary chain should contain at least one leaf")
    }

    pub(super) fn alloc_expr(&mut self, hir_expr: HirExpr, span: etas_core::Span) -> HirExprId {
        let id = self.hir.exprs.alloc(hir_expr);
        self.source_map.map_expr(id, span);
        id
    }

    fn lower_source_collection_literal(
        &mut self,
        owner: &str,
        method: &str,
        elements: Vec<HirExprId>,
        scope: ScopeId,
        span: etas_core::Span,
    ) -> HirExprId {
        let path = ast::Path {
            member: false,
            segments: ["std", "collections", owner]
                .into_iter()
                .map(|text| ast::Name {
                    text: text.to_owned(),
                    span,
                })
                .collect(),
            span,
        };
        let path = self.resolve_path_in_context(&path, scope, true, PreludeContext::Type);
        let receiver = self.alloc_expr(HirExpr::Path(path), span);
        let items = self.alloc_expr(
            HirExpr::List {
                elems: elements,
                span,
            },
            span,
        );
        let call = self.alloc_expr(
            HirExpr::MethodCall {
                receiver,
                method: method.into(),
                generic_args: Default::default(),
                args: vec![HirArg::Positional(items)].into(),
                span,
            },
            span,
        );
        self.source_map.mark_collection_literal(call, span);
        call
    }

    fn lower_handle_expr(
        &mut self,
        handle: &ast::HandleExpr,
        scope: ScopeId,
        item_id: HirItemId,
    ) -> HirExprId {
        let id = self.hir.exprs.alloc(HirExpr::Error { span: handle.span });
        self.source_map.map_expr(id, handle.span);
        let body = self.lower_expr(&handle.body, scope, item_id);
        let handler = self.lower_handler_arg(&handle.handler, scope, item_id);
        *self.hir.exprs.get_mut(id).unwrap() = HirExpr::Handle {
            body,
            handler,
            span: handle.span,
        };
        id
    }

    fn lower_handler_arms(
        &mut self,
        block: &ast::HandlerBlock,
        owner: HirExprId,
        scope: ScopeId,
        item_id: HirItemId,
    ) -> Vec<HirHandlerArmId> {
        let mut handlers = block
            .arms
            .iter()
            .map(|arm| {
                let handler_scope =
                    self.scopes
                        .alloc(Some(scope), ScopeOwner::Handler(owner), arm.span);
                let previous_binding = self.pattern_binding;
                self.pattern_binding = Some(super::program::PatternBindingContext {
                    owner: PatternBindingOwner::Handler { expr: owner },
                    ty: None,
                    initializer: None,
                });
                let mut provider_name = None;
                let mut provider_type = None;
                if let Some(provider) = &arm.provider {
                    match provider {
                        ast::DependencyProviderHead::Named { name, ty } => {
                            provider_name = Some(name.text.clone());
                            provider_type = ty.as_ref();
                        }
                        ast::DependencyProviderHead::Type(ty) => provider_type = Some(ty),
                    }
                }
                let patterns = if arm.provider.is_some() {
                    let pattern = provider_name.map_or(ast::Pattern::Wildcard(arm.span), |value| {
                        ast::Pattern::Literal(ast::Literal::String {
                            value,
                            span: arm.span,
                        })
                    });
                    vec![self.lower_pattern(&pattern, handler_scope, item_id)]
                } else {
                    arm.patterns
                        .iter()
                        .map(|pat| self.lower_pattern(pat, handler_scope, item_id))
                        .collect::<Vec<_>>()
                };
                let continuation = arm.continuation.as_ref().map(|name| {
                    self.lower_pattern(&ast::Pattern::Ident(name.clone()), handler_scope, item_id)
                });
                self.pattern_binding = previous_binding;
                let mut effect_syntax = arm.effect.clone();
                if arm.provider.is_some() {
                    effect_syntax.args = provider_type
                        .into_iter()
                        .cloned()
                        .map(ast::EffectArg::Type)
                        .collect();
                }
                let handler = HirHandlerArm {
                    provider: arm.provider.is_some(),
                    action: self.lower_action_ref(&effect_syntax, &arm.action, scope, item_id),
                    generic_args: arm
                        .generic_args
                        .iter()
                        .map(|arg| self.lower_generic_arg(arg, handler_scope, item_id))
                        .collect(),
                    patterns,
                    continuation,
                    body: self.lower_handler_arm_body(&arm.body, handler_scope, item_id),
                    scope: handler_scope,
                    span: arm.span,
                };
                let id = self.hir.handler_arms.alloc(handler);
                self.source_map.map_handler_arm(id, arm.span);
                id
            })
            .collect::<Vec<_>>();
        handlers.sort_by_key(|arm| {
            let arm = &self.hir.handler_arms[*arm];
            arm.provider
                && arm
                    .patterns
                    .iter()
                    .all(|pattern| matches!(self.hir.pats[*pattern], HirPat::Wildcard { .. }))
        });
        handlers
    }

    pub(super) fn lower_handler_arg(
        &mut self,
        arg: &ast::HandlerArg,
        scope: ScopeId,
        item_id: HirItemId,
    ) -> HirExprId {
        match arg {
            ast::HandlerArg::Expr(expr) => self.lower_expr(expr, scope, item_id),
            ast::HandlerArg::Block(block) => {
                let id = self.hir.exprs.alloc(HirExpr::Error { span: block.span });
                self.source_map.map_expr(id, block.span);
                let handlers = self.lower_handler_arms(block, id, scope, item_id);
                *self.hir.exprs.get_mut(id).unwrap() = HirExpr::Handler {
                    handlers,
                    span: block.span,
                };
                id
            }
        }
    }

    pub(super) fn lower_handler_arm_body(
        &mut self,
        body: &ast::HandlerArmBody,
        scope: ScopeId,
        item_id: HirItemId,
    ) -> HirBlockId {
        let block = match body {
            ast::HandlerArmBody::Block(block) => self.lower_block(block, scope, item_id),
            ast::HandlerArmBody::Stmt(stmt) => self.lower_stmt_body_block(stmt, scope, item_id),
            ast::HandlerArmBody::Expr(expr) => self.lower_expr_body_block(expr, scope, item_id),
        };
        // Only the arm's outer tail supplies an action result. Nested blocks
        // and loops retain their ordinary expression and statement semantics.
        if let Some(value) = self.hir.blocks[block].final_expr.take() {
            let span = self.hir.exprs[value].span(&self.hir.blocks);
            let resume = self.hir.stmts.alloc(HirStmt::Resume {
                value: Some(value),
                span,
            });
            self.source_map.map_stmt(resume, span);
            self.hir.blocks[block].stmts.push(resume);
        }
        block
    }

    pub(super) fn lower_stmt_body_block(
        &mut self,
        stmt: &ast::Stmt,
        scope: ScopeId,
        item_id: HirItemId,
    ) -> HirBlockId {
        let span = stmt.span();
        let block_id = self.hir.blocks.alloc(HirBlock {
            id: HirBlockId(0),
            stmts: Vec::new(),
            final_expr: None,
            scope: ScopeId(0),
            span,
        });
        let block_scope = self
            .scopes
            .alloc(Some(scope), ScopeOwner::Block(block_id), span);
        let lowered_stmt = self.lower_stmt(stmt, block_scope, item_id);
        self.source_map.map_block(block_id, span);
        *self.hir.blocks.get_mut(block_id).unwrap() = HirBlock {
            id: block_id,
            stmts: vec![lowered_stmt],
            final_expr: None,
            scope: block_scope,
            span,
        };
        block_id
    }

    pub(super) fn lower_expr_body_block(
        &mut self,
        expr: &ast::Expr,
        scope: ScopeId,
        item_id: HirItemId,
    ) -> HirBlockId {
        let span = expr.span();
        let block_id = self.hir.blocks.alloc(HirBlock {
            id: HirBlockId(0),
            stmts: Vec::new(),
            final_expr: None,
            scope: ScopeId(0),
            span,
        });
        let block_scope = self
            .scopes
            .alloc(Some(scope), ScopeOwner::Block(block_id), span);
        let lowered_expr = self.lower_expr(expr, block_scope, item_id);
        self.source_map.map_block(block_id, span);
        *self.hir.blocks.get_mut(block_id).unwrap() = HirBlock {
            id: block_id,
            stmts: Vec::new(),
            final_expr: Some(lowered_expr),
            scope: block_scope,
            span,
        };
        block_id
    }

    fn lower_match_expr(
        &mut self,
        match_expr: &ast::MatchExpr,
        scope: ScopeId,
        item_id: HirItemId,
    ) -> HirExprId {
        let id = self.hir.exprs.alloc(HirExpr::Error {
            span: match_expr.span,
        });
        self.source_map.map_expr(id, match_expr.span);
        let scrutinee = self.lower_expr(&match_expr.scrutinee, scope, item_id);
        let arms = match_expr
            .arms
            .iter()
            .map(|arm| self.lower_match_arm(arm, scope, item_id, id))
            .collect();
        *self.hir.exprs.get_mut(id).unwrap() = HirExpr::Match {
            scrutinee,
            arms,
            span: match_expr.span,
        };
        id
    }

    fn lower_lambda_expr(
        &mut self,
        lambda: &ast::LambdaExpr,
        scope: ScopeId,
        item_id: HirItemId,
    ) -> HirExprId {
        let id = self.hir.exprs.alloc(HirExpr::Error { span: lambda.span });
        self.source_map.map_expr(id, lambda.span);
        let lambda_scope = self
            .scopes
            .alloc(Some(scope), ScopeOwner::Lambda(id), lambda.span);
        let params = match &lambda.params {
            LambdaParams::Ident(name) => vec![self.bind_symbol_with_def(
                lambda_scope,
                SymbolData {
                    name: name.text.clone(),
                    kind: SymbolKind::Param,
                    visibility: crate::Visibility::Private,
                    defining_module: self.current_module,
                    defining_item: Some(item_id),
                    def: SymbolDef::Param {
                        owner: item_id,
                        param_index: 0,
                        pattern: None,
                        ty: None,
                    },
                    declared_type: None,
                    definition_span: name.span,
                },
            )],
            LambdaParams::ParamList(params) => self.lower_params(params, lambda_scope, item_id),
        };
        let body = match &lambda.body {
            LambdaBody::Expr(expr) => {
                HirLambdaBody::Expr(self.lower_expr(expr, lambda_scope, item_id))
            }
            LambdaBody::Block(block) => {
                HirLambdaBody::Block(self.lower_block(block, lambda_scope, item_id))
            }
        };
        *self.hir.exprs.get_mut(id).unwrap() = HirExpr::Lambda {
            params,
            body,
            scope: lambda_scope,
            span: lambda.span,
        };
        id
    }

    pub(super) fn lower_stage(
        &mut self,
        stage: &ast::PipelineStage,
        scope: ScopeId,
        item_id: HirItemId,
    ) -> HirStage {
        HirStage {
            expr: self.lower_expr(&stage.expr, scope, item_id),
            span: stage.span,
        }
    }

    pub(super) fn lower_field_init(
        &mut self,
        field: &FieldInit,
        scope: ScopeId,
        item_id: HirItemId,
    ) -> HirFieldInit {
        match field {
            FieldInit::Shorthand(name) => HirFieldInit::Shorthand {
                name: name.text.as_str().into(),
                resolution: self.resolve_name(&name.text, name.span, scope, true),
                span: name.span,
            },
            FieldInit::Named { name, value } => HirFieldInit::Named {
                name: name.text.as_str().into(),
                value: self.lower_expr(value, scope, item_id),
                span: name.span.cover(value.span()),
            },
        }
    }

    pub(super) fn lower_arg(&mut self, arg: &Arg, scope: ScopeId, item_id: HirItemId) -> HirArg {
        match arg {
            Arg::Positional(expr) => HirArg::Positional(self.lower_expr(expr, scope, item_id)),
            Arg::Named { name, value } => HirArg::named(
                name.text.as_str(),
                self.lower_expr(value, scope, item_id),
                name.span.cover(value.span()),
            ),
        }
    }

    pub(super) fn lower_match_arm(
        &mut self,
        arm: &ast::MatchArm,
        parent_scope: ScopeId,
        item_id: HirItemId,
        owner: HirExprId,
    ) -> HirMatchArm {
        let scope = self
            .scopes
            .alloc(Some(parent_scope), ScopeOwner::MatchArm(owner), arm.span);
        let previous_binding = self.pattern_binding;
        self.pattern_binding = Some(super::program::PatternBindingContext {
            owner: PatternBindingOwner::MatchArm { expr: owner },
            ty: None,
            initializer: None,
        });
        let pat = self.lower_pattern(&arm.pattern, scope, item_id);
        self.pattern_binding = previous_binding;
        let body = match &arm.body {
            MatchArmBody::Expr(expr) => {
                HirMatchArmBody::Expr(self.lower_expr(expr, scope, item_id))
            }
            MatchArmBody::Block(block) => {
                HirMatchArmBody::Block(self.lower_block(block, scope, item_id))
            }
        };
        HirMatchArm {
            pat,
            body,
            scope,
            span: arm.span,
        }
    }
}

fn logical_chain_op(op: BinaryOp) -> bool {
    matches!(op, BinaryOp::AndAnd | BinaryOp::OrOr)
}
