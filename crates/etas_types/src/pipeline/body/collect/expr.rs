use etas_hir::{HirBinaryOp, HirElseBranch, HirExpr, ResolveResult};

use crate::{
    AssignabilityReason, ConstraintOrigin, FlowType, MemoryPlaceType, PrimitiveType,
    SymbolTypeFact, Type, TypeConstraint, TypeId,
    pipeline::{
        body::collect::{
            block::collect_block,
            call::collect_call,
            handler::collect_handler,
            index::{collect_index, collect_slice},
            lambda::collect_lambda,
            literal::{collect_literal, collect_negated_numeric_literal},
            method_call::collect_method_call,
            perform::collect_perform,
            record::collect_record,
            spec_method_call::{SpecMethodCallInput, collect_spec_method_call},
            std_member::{
                std_declared_field_type, std_member_value_type, std_member_value_type_for_symbol,
                std_qualified_path_value_type,
            },
        },
        context::BodyCollectContext,
    },
};

pub fn collect_expr<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    expr: etas_hir::HirExprId,
    expected: Option<TypeId>,
) -> Result<TypeId, E> {
    ctx.checkpoint()?;
    // A support constraint checks an inferred value; it is not a value type hint.
    let expected =
        expected.filter(|ty| !ctx.ctx.known_std_types().support_constraints.contains(ty));
    if let Some(ty) = ctx.state.provisional.expr_types.get(&expr).copied() {
        return Ok(ty);
    }
    let object = expected.filter(|ty| {
        matches!(
            ctx.ctx.interner.store().get(*ty),
            Some(Type::Existential { .. })
        )
    });
    let expected = if object.is_some() { None } else { expected };
    collect_method_receivers(ctx, expr)?;
    let ty = match ctx.ctx.hir.exprs[expr].clone() {
        HirExpr::Limited { bounds, body, .. } => {
            let path = ["std", "runtime", "limits", "Limit"]
                .map(str::to_owned)
                .to_vec();
            let limit = ctx
                .ctx
                .symbols
                .canonical_path(ctx.ctx.hir, &path)
                .and_then(|symbol| ctx.ctx.type_fact_as_type_id(symbol))
                .or_else(|| ctx.ctx.external_type_paths.get(&path).copied())
                .or_else(|| {
                    ctx.ctx
                        .known_std_types()
                        .runtime_type(etas_std::RuntimeTypeRole::Limit)
                })
                .or_else(|| {
                    let registry = ctx.ctx.std_registry.clone();
                    let declaration = registry.lookup_qualified(&path)?;
                    crate::lower::std::lower_std_type_symbol(ctx.ctx, &registry, declaration)
                });
            let expected_bounds = limit.map(|limit| ctx.ctx.interner.intern(Type::Array(limit)));
            for bound in bounds {
                let actual = collect_expr(ctx, bound, expected_bounds)?;
                if let Some(expected) = expected_bounds {
                    let span = ctx.ctx.hir.exprs[bound].span(&ctx.ctx.hir.blocks);
                    ctx.emit(TypeConstraint::Assignable {
                        from: actual,
                        to: expected,
                        origin: ConstraintOrigin { span },
                        reason: AssignabilityReason::Annotation,
                    });
                }
            }
            collect_block(ctx, body, expected)?
        }
        HirExpr::Literal(literal) => collect_literal(ctx, Some(expr), &literal, expected),
        HirExpr::Reflect(reflection) => {
            super::reflection::collect_reflection(ctx, expr, &reflection, expected)
        }
        HirExpr::Path(path) => {
            let ty = collect_path(ctx, expr, &path, expected);
            record_path_memory_place(ctx, expr, &path, ty);
            ty
        }
        HirExpr::Tuple { elems, .. } => {
            let elems = elems
                .into_iter()
                .map(|elem| collect_expr(ctx, elem, None))
                .collect::<Result<Vec<_>, E>>()?;
            ctx.ctx.interner.intern(Type::Tuple(elems))
        }
        HirExpr::Record(record) => collect_record(ctx, &record, expected)?,
        HirExpr::EmptyRecordOrMap { span } if ctx.ctx.hir.source_standard_types => {
            super::collection_literals::empty_record_or_map(ctx, expr, expected, span)?
        }
        HirExpr::EmptyRecordOrMap { span } => expected
            .filter(|ty| !matches!(ctx.ctx.interner.store().get(*ty), Some(Type::Var(_))))
            .map(|ty| {
                if matches!(ctx.ctx.interner.store().get(ty), Some(Type::Map { .. })) {
                    ty
                } else {
                    ctx.ctx
                        .interner
                        .intern(Type::Record(crate::RecordType { fields: Vec::new() }))
                }
            })
            .unwrap_or_else(|| {
                let ty = ctx.fresh_type_var();
                ctx.validate(crate::ValidationRequest::EmptyBrace { ty, span });
                ty
            }),
        HirExpr::Array { elems, span } => {
            collect_sequence(ctx, elems, span, SequenceKind::Array, expected)?
        }
        HirExpr::List { elems, span } => {
            collect_sequence(ctx, elems, span, SequenceKind::List, expected)?
        }
        HirExpr::EmptySequence { span } => {
            if ctx.ctx.hir.source_standard_types {
                super::collection_literals::empty_sequence(ctx, expr, expected, span)?
            } else {
                let contextual = expected.filter(|ty| {
                    matches!(ctx.ctx.interner.store().get(*ty), Some(Type::Array(_)))
                        || sequence_element(ctx, *ty, span).is_some()
                });
                contextual.unwrap_or_else(|| {
                    let ty = ctx.fresh_type_var();
                    ctx.validate(crate::ValidationRequest::EmptySequence { ty, span });
                    ty
                })
            }
        }
        HirExpr::Map { entries, span: _ } => {
            let expected_entries = expected.and_then(|ty| match ctx.ctx.interner.store().get(ty) {
                Some(Type::Map { key, value }) => Some((*key, *value)),
                _ => None,
            });
            let mut entries = entries.into_iter();
            let (key, value) = match (expected_entries, entries.next()) {
                (Some(types), first) => {
                    if let Some(first) = first {
                        collect_map_entry(ctx, &first, types.0, types.1)?;
                    }
                    types
                }
                (None, Some(first)) => {
                    let key = collect_expr(ctx, first.key, None)?;
                    let value = collect_expr(ctx, first.value, None)?;
                    (key, value)
                }
                (None, None) => (ctx.fresh_type_var(), ctx.fresh_type_var()),
            };
            for entry in entries {
                collect_map_entry(ctx, &entry, key, value)?;
            }
            ctx.ctx.interner.intern(Type::Map { key, value })
        }
        HirExpr::Set { elems, span } => {
            if elems.is_empty() {
                expected
                    .and_then(|ty| match ctx.ctx.interner.store().get(ty) {
                        Some(Type::Set(inner)) => Some(ctx.ctx.interner.intern(Type::Set(*inner))),
                        _ => None,
                    })
                    .unwrap_or_else(|| {
                        ctx.validate(crate::ValidationRequest::Diagnostic {
                            code: etas_core::TypeDiagnosticCode::IncompleteTypeFacts,
                            span,
                            message: "empty set literal requires an expected Set[T] type"
                                .to_owned(),
                        });
                        ctx.primitive(PrimitiveType::Never)
                    })
            } else {
                let expected_inner =
                    expected.and_then(|ty| match ctx.ctx.interner.store().get(ty) {
                        Some(Type::Set(inner)) => Some(*inner),
                        _ => None,
                    });
                let mut elems = elems.into_iter();
                let inner = match (expected_inner, elems.next()) {
                    (Some(inner), first) => {
                        if let Some(first) = first {
                            let actual = collect_expr(ctx, first, Some(inner))?;
                            ctx.emit(TypeConstraint::Assignable {
                                from: actual,
                                to: inner,
                                origin: ConstraintOrigin { span },
                                reason: AssignabilityReason::Other,
                            });
                        }
                        inner
                    }
                    (None, Some(first)) => collect_expr(ctx, first, None)?,
                    (None, None) => {
                        ctx.validate(crate::ValidationRequest::Diagnostic {
                            code: etas_core::TypeDiagnosticCode::IncompleteTypeFacts,
                            span,
                            message: "set literal is missing its element type".to_owned(),
                        });
                        ctx.fresh_type_var()
                    }
                };
                for elem in elems {
                    let actual = collect_expr(ctx, elem, Some(inner))?;
                    ctx.emit(TypeConstraint::Assignable {
                        from: actual,
                        to: inner,
                        origin: ConstraintOrigin { span },
                        reason: AssignabilityReason::Other,
                    });
                }
                ctx.ctx.interner.intern(Type::Set(inner))
            }
        }
        HirExpr::Range {
            start, end, span, ..
        } => {
            let expected_index = expected.and_then(|ty| match ctx.ctx.interner.store().get(ty) {
                Some(Type::Range { index }) => Some(*index),
                _ => None,
            });
            let start_ty = collect_expr(ctx, start, expected_index)?;
            let end_ty = collect_expr(ctx, end, Some(start_ty))?;
            let index_spec = ctx.ctx.std_registry.lookup_type_dependency(&["std", "core", "Index"])
                .filter(|symbol| matches!(&symbol.decl, etas_std::StdDecl::Type(decl) if decl.kind == etas_std::TypeDeclKind::Spec))
                .map(|symbol| crate::CheckedSpecRef::Std(symbol.qualified_path.clone()));
            if let Some(spec) = index_spec {
                for ty in [start_ty, end_ty] {
                    ctx.state.spec_obligations.push(crate::SpecObligation {
                        ty,
                        spec: spec.clone(),
                        args: Vec::new(),
                        span,
                    });
                }
            } else {
                ctx.validate(crate::ValidationRequest::Diagnostic {
                    code: etas_core::TypeDiagnosticCode::IncompleteTypeFacts,
                    span,
                    message: "range literal is missing the canonical Index spec".into(),
                });
            }
            ctx.emit(TypeConstraint::Assignable {
                from: end_ty,
                to: start_ty,
                origin: ConstraintOrigin { span },
                reason: AssignabilityReason::Other,
            });
            ctx.ctx.interner.intern(Type::Range { index: start_ty })
        }
        HirExpr::Block(block) => collect_block(ctx, block, expected)?,
        HirExpr::Call {
            callee,
            generic_args,
            args,
            span,
        } => collect_call(ctx, expr, callee, &generic_args, &args, span, expected)?,
        HirExpr::Field { base, field, span } => {
            if let Some(ty) = std_member_value_type(ctx, base, &field) {
                ty
            } else {
                let base_ty = collect_expr(ctx, base, None)?;
                let receiver = match ctx.ctx.hir.exprs.get(base) {
                    Some(HirExpr::Path(path)) => match path.resolution {
                        ResolveResult::Resolved(symbol) => Some(symbol),
                        _ => None,
                    },
                    _ => None,
                };
                let base_ty = super::field::agent_field_base(ctx, base_ty, receiver, &field, span);
                let hint = super::field::declared_field_hint(ctx, base_ty, &field, span);
                if hint.is_none() && super::method_call::has_bindable_method(ctx, base_ty, &field) {
                    let output = super::method_call::collect_bound_method(
                        ctx,
                        expr,
                        base_ty,
                        crate::facts::BoundMethodReceiver::Expr(base),
                        &field,
                        expected,
                    );
                    ctx.state.provisional.field_projections.insert(
                        expr,
                        vec![crate::FieldProjectionFact {
                            receiver: base_ty,
                            field,
                            output,
                        }],
                    );
                    output
                } else {
                    let output = expected.or(hint).unwrap_or_else(|| ctx.fresh_type_var());
                    record_field_memory_place(ctx, expr, base, &field);
                    if let Some(field_ty) = std_declared_field_type(ctx, base_ty, &field, span) {
                        ctx.state.provisional.field_projections.insert(
                            expr,
                            vec![crate::FieldProjectionFact {
                                receiver: base_ty,
                                field: field.clone(),
                                output: field_ty,
                            }],
                        );
                        ctx.emit(TypeConstraint::Assignable {
                            from: field_ty,
                            to: output,
                            origin: ConstraintOrigin { span },
                            reason: AssignabilityReason::Other,
                        });
                        field_ty
                    } else {
                        ctx.state.provisional.field_projections.insert(
                            expr,
                            vec![crate::FieldProjectionFact {
                                receiver: base_ty,
                                field: field.clone(),
                                output,
                            }],
                        );
                        ctx.emit(TypeConstraint::FieldAccess {
                            base: base_ty,
                            field,
                            output,
                            origin: ConstraintOrigin { span },
                        });
                        output
                    }
                }
            }
        }
        HirExpr::Index { base, index, span } => {
            collect_index(ctx, expr, base, index, span, expected)?
        }
        HirExpr::Slice {
            base,
            start,
            end,
            span,
            ..
        } => collect_slice(ctx, expr, base, start, end, span, expected)?,
        HirExpr::Try {
            expr: operand,
            span,
        } => {
            let (output, error) = expected
                .and_then(|ty| {
                    crate::value_representation::result_parameters(
                        ctx.ctx.interner.store(),
                        ctx.ctx.known_std_types(),
                        ty,
                    )
                })
                .unwrap_or_else(|| (ctx.fresh_type_var(), ctx.fresh_type_var()));
            let operand_ty = collect_expr(ctx, operand, Some(output))?;
            ctx.emit(TypeConstraint::TryOperand {
                source: operand,
                operand: operand_ty,
                output,
                error,
                origin: ConstraintOrigin { span },
            });
            let result = if ctx.ctx.hir.source_standard_types {
                match ctx.ctx.known_std_types().result_enum {
                    Some(constructor) => ctx.ctx.interner.intern(Type::Applied {
                        constructor: crate::TypeConstructorId(constructor.0),
                        args: vec![output, error],
                    }),
                    None => {
                        ctx.validate(crate::ValidationRequest::Diagnostic {
                            code: etas_core::TypeDiagnosticCode::IncompleteTypeFacts,
                            span,
                            message:
                                "try expression requires the selected std.result.Result declaration"
                                    .into(),
                        });
                        ctx.primitive(PrimitiveType::Never)
                    }
                }
            } else {
                ctx.ctx.interner.intern(Type::Result {
                    ok: output,
                    err: error,
                })
            };
            ctx.state.provisional.record_try_expr(
                expr,
                crate::TryExprTypeFact {
                    operand,
                    value_type: output,
                    result_type: result,
                    target_error: Some(error),
                },
            );
            result
        }
        HirExpr::If {
            cond,
            then_block,
            else_branch,
            span,
        } => {
            let bool_ty = ctx.primitive(PrimitiveType::Bool);
            let cond_ty = collect_expr(ctx, cond, Some(bool_ty))?;
            ctx.emit(TypeConstraint::Assignable {
                from: cond_ty,
                to: bool_ty,
                origin: ConstraintOrigin { span },
                reason: AssignabilityReason::Other,
            });
            let branch_expected = expected;
            let then_ty = collect_block(ctx, then_block, branch_expected)?;
            let else_ty = match else_branch {
                Some(HirElseBranch::If(expr)) => collect_expr(ctx, expr, branch_expected)?,
                Some(HirElseBranch::Block(block)) => collect_block(ctx, block, branch_expected)?,
                None => ctx.primitive(PrimitiveType::Unit),
            };
            let result = branch_result_type(ctx, expected, [then_ty, else_ty]);
            emit_branch_assignability(ctx, then_ty, result, span);
            emit_branch_assignability(ctx, else_ty, result, span);
            result
        }
        HirExpr::Binary { op, lhs, rhs, span } => collect_binary(ctx, op, lhs, rhs, span)?,
        HirExpr::Unary { op, expr, span } => {
            let operand_expected = match op {
                etas_hir::HirUnaryOp::Not => Some(ctx.primitive(PrimitiveType::Bool)),
                etas_hir::HirUnaryOp::Neg => expected,
            };
            let operand = if op == etas_hir::HirUnaryOp::Neg {
                match ctx.ctx.hir.exprs[expr].clone() {
                    HirExpr::Literal(literal) => {
                        match collect_negated_numeric_literal(
                            ctx,
                            expr,
                            &literal,
                            operand_expected,
                            span,
                        ) {
                            Some(ty) => ty,
                            None => collect_expr(ctx, expr, operand_expected)?,
                        }
                    }
                    _ => collect_expr(ctx, expr, operand_expected)?,
                }
            } else {
                collect_expr(ctx, expr, operand_expected)?
            };
            let output = match op {
                etas_hir::HirUnaryOp::Not => ctx.primitive(PrimitiveType::Bool),
                _ => expected.unwrap_or(operand),
            };
            ctx.emit(TypeConstraint::Unary {
                op,
                operand,
                output,
                origin: ConstraintOrigin { span },
            });
            output
        }
        HirExpr::Handler { handlers, span } => collect_handler(ctx, &handlers, span, expected)?,
        HirExpr::Perform {
            action,
            generic_args,
            args,
            span,
        } => collect_perform(ctx, expr, &action, &generic_args, &args, span, expected)?,
        HirExpr::Infer {
            action,
            generic_args,
            args,
            span,
        } => super::inference::collect_inference(
            ctx,
            expr,
            &action,
            &generic_args,
            &args,
            span,
            expected,
        )?,
        HirExpr::MethodCall {
            receiver,
            method,
            generic_args,
            args,
            ..
        } => collect_method_call(ctx, expr, receiver, &method, &generic_args, &args, expected)?,
        HirExpr::SpecMethodCall {
            receiver,
            selection,
            method,
            args,
            span,
        } => collect_spec_method_call(
            ctx,
            SpecMethodCallInput {
                expr,
                receiver,
                spec_path: &selection.spec_path,
                spec_args: &selection.spec_args,
                method: &method,
                generic_args: &selection.generic_args,
                args: &args,
                span,
                expected,
            },
        )?,
        HirExpr::Handle {
            body,
            handler,
            span,
        } => super::handler_request::collect_handle(ctx, body, handler, span, expected)?,
        HirExpr::StageCompose { stages, span } => {
            collect_stage_composition(ctx, stages, span, expected)?
        }
        HirExpr::Pipeline {
            input,
            stages,
            span,
        } => collect_pipeline(ctx, input, stages, span, expected)?,
        HirExpr::Lambda {
            params, body, span, ..
        } => collect_lambda(ctx, expr, params, body, span, expected)?,
        HirExpr::ListCons { head, tail, span } => {
            collect_list_cons(ctx, head, tail, span, expected)?
        }
        HirExpr::Match {
            scrutinee,
            arms,
            span,
        } => collect_match(ctx, scrutinee, arms, span, expected)?,
        HirExpr::Error { span } => {
            ctx.validate(crate::ValidationRequest::Diagnostic {
                code: etas_core::TypeDiagnosticCode::IncompleteTypeFacts,
                span,
                message: "error expression cannot be typed".to_owned(),
            });
            ctx.primitive(PrimitiveType::Never)
        }
    };
    let result = if let Some(object) = object.filter(|object| *object != ty) {
        ctx.emit(TypeConstraint::ExistentialPack {
            expr,
            from: ty,
            to: object,
            origin: ConstraintOrigin {
                span: ctx.ctx.hir.exprs[expr].span(&ctx.ctx.hir.blocks),
            },
        });
        object
    } else {
        ty
    };
    Ok(ctx.record_expr_type(expr, result))
}

fn collect_method_receivers<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    expr: etas_hir::HirExprId,
) -> Result<(), E> {
    let mut cursor = expr;
    let mut receivers = Vec::new();
    while let HirExpr::MethodCall { receiver, .. } | HirExpr::SpecMethodCall { receiver, .. } =
        &ctx.ctx.hir.exprs[cursor]
    {
        ctx.checkpoint()?;
        if ctx.state.provisional.expr_types.contains_key(receiver)
            || !matches!(
                ctx.ctx.hir.exprs[*receiver],
                HirExpr::MethodCall { .. } | HirExpr::SpecMethodCall { .. }
            )
        {
            break;
        }
        cursor = *receiver;
        receivers.push(cursor);
    }
    // Inner results become provisional constraints, not recursive Rust frames.
    for receiver in receivers.into_iter().rev() {
        collect_expr(ctx, receiver, None)?;
    }
    Ok(())
}

pub fn collect_if_statement<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    cond: etas_hir::HirExprId,
    then_block: etas_hir::HirBlockId,
    else_branch: Option<HirElseBranch>,
    span: etas_core::Span,
) -> Result<(), E> {
    ctx.checkpoint()?;
    let bool_ty = ctx.primitive(PrimitiveType::Bool);
    let cond_ty = collect_expr(ctx, cond, Some(bool_ty))?;
    ctx.emit(TypeConstraint::Assignable {
        from: cond_ty,
        to: bool_ty,
        origin: ConstraintOrigin { span },
        reason: AssignabilityReason::Other,
    });
    collect_block(ctx, then_block, None)?;
    match else_branch {
        Some(HirElseBranch::If(expr)) => {
            collect_expr(ctx, expr, None)?;
        }
        Some(HirElseBranch::Block(block)) => {
            collect_block(ctx, block, None)?;
        }
        None => {}
    }
    Ok(())
}

pub fn collect_match_statement<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    scrutinee: etas_hir::HirExprId,
    arms: Vec<etas_hir::HirMatchArm>,
) -> Result<(), E> {
    ctx.checkpoint()?;
    let scrutinee_ty = collect_expr(ctx, scrutinee, None)?;
    ctx.validate(crate::ValidationRequest::MatchCoverage {
        scrutinee: scrutinee_ty,
        arms: arms.iter().map(|arm| arm.pat).collect(),
        span: ctx.ctx.hir.exprs[scrutinee].span(&ctx.ctx.hir.blocks),
    });
    let mut arm_types = Vec::new();
    for arm in arms {
        ctx.checkpoint()?;
        crate::pipeline::body::collect::pattern::collect_pattern(ctx, arm.pat, scrutinee_ty)?;
        let arm_ty = match arm.body {
            etas_hir::HirMatchArmBody::Expr(expr) => collect_expr(ctx, expr, None),
            etas_hir::HirMatchArmBody::Block(block) => collect_block(ctx, block, None),
        }?;
        arm_types.push((arm_ty, arm.span));
    }
    let result = branch_result_type(ctx, None, arm_types.iter().map(|(ty, _)| *ty));
    for (arm_ty, arm_span) in arm_types {
        ctx.checkpoint()?;
        emit_branch_assignability(ctx, arm_ty, result, arm_span);
    }
    Ok(())
}

fn collect_list_cons<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    head: etas_hir::HirExprId,
    tail: etas_hir::HirExprId,
    span: etas_core::Span,
    expected: Option<TypeId>,
) -> Result<TypeId, E> {
    ctx.checkpoint()?;
    let expected_inner = expected.and_then(|ty| sequence_element(ctx, ty, span));
    let contextual = if expected_inner.is_some() {
        expected
    } else if matches!(ctx.ctx.hir.exprs[tail], HirExpr::EmptySequence { .. }) {
        let element = ctx.fresh_type_var();
        Some(default_sequence_type(ctx, element, span))
    } else {
        None
    };
    let head_ty = collect_expr(ctx, head, expected_inner)?;
    let tail_ty = collect_expr(ctx, tail, contextual)?;
    let tail_inner = sequence_element(ctx, tail_ty, span);
    let inner = expected_inner
        .or(tail_inner)
        .unwrap_or_else(|| ctx.fresh_type_var());
    let list = expected
        .filter(|_| expected_inner.is_some())
        .or_else(|| tail_inner.map(|_| tail_ty))
        .unwrap_or_else(|| default_sequence_type(ctx, inner, span));
    ctx.emit(TypeConstraint::Assignable {
        from: head_ty,
        to: inner,
        origin: ConstraintOrigin { span },
        reason: AssignabilityReason::Other,
    });
    ctx.emit(TypeConstraint::Assignable {
        from: tail_ty,
        to: list,
        origin: ConstraintOrigin { span },
        reason: AssignabilityReason::Other,
    });
    Ok(list)
}

pub(super) fn sequence_element<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    ty: TypeId,
    span: etas_core::Span,
) -> Option<TypeId> {
    match crate::value_representation::sequence_element(&mut ctx.ctx.interner, ty) {
        Ok(element) => element,
        Err(error) => {
            ctx.validate(crate::ValidationRequest::Diagnostic {
                code: etas_core::TypeDiagnosticCode::IncompleteTypeFacts,
                span,
                message: format!("sequence constructor layout could not be instantiated: {error}"),
            });
            None
        }
    }
}

fn default_sequence_type<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    element: TypeId,
    span: etas_core::Span,
) -> TypeId {
    if !ctx.ctx.hir.source_standard_types {
        return ctx.ctx.interner.intern(Type::List(element));
    }
    // List syntax defaults to the declaration exported by the selected std
    // provider. A contextual user-defined sequence keeps its own owner instead.
    let path = ["std", "collections", "List"].map(str::to_owned).to_vec();
    let symbol = ctx.ctx.symbols.canonical_path(ctx.ctx.hir, &path);
    let constructor = symbol
        .and_then(|symbol| ctx.ctx.type_fact_as_type_id(symbol))
        .or_else(|| ctx.ctx.external_type_paths.get(&path).copied())
        .or_else(|| {
            let registry = ctx.ctx.std_registry.clone();
            let declaration = registry.lookup_qualified(&path)?;
            crate::lower::std::lower_std_type_symbol(ctx.ctx, &registry, declaration)
        });
    if let Some(constructor) = constructor
        && matches!(ctx.ctx.interner.store().get(constructor),
            Some(Type::Nominal(declaration)) if declaration.params.len() == 1)
    {
        if let Some(symbol) = symbol {
            ctx.ctx
                .type_applications
                .push(crate::lower::type_application::TypeApplication {
                    symbol,
                    arguments: vec![element],
                    span,
                });
        }
        let ty = ctx.ctx.interner.intern(Type::Applied {
            constructor: crate::TypeConstructorId(constructor.0),
            args: vec![element],
        });
        if sequence_element(ctx, ty, span).is_some() {
            return ty;
        }
    }
    ctx.validate(crate::ValidationRequest::Diagnostic {
        code: etas_core::TypeDiagnosticCode::IncompleteTypeFacts,
        span,
        message: "source list syntax requires the selected std.collections.List constructor-sum declaration".into(),
    });
    ctx.primitive(crate::PrimitiveType::Never)
}

fn collect_match<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    scrutinee: etas_hir::HirExprId,
    arms: Vec<etas_hir::HirMatchArm>,
    span: etas_core::Span,
    expected: Option<TypeId>,
) -> Result<TypeId, E> {
    ctx.checkpoint()?;
    let scrutinee_ty = collect_expr(ctx, scrutinee, None)?;
    ctx.validate(crate::ValidationRequest::MatchCoverage {
        scrutinee: scrutinee_ty,
        arms: arms.iter().map(|arm| arm.pat).collect(),
        span,
    });
    let branch_expected = expected;
    let mut arm_types = Vec::new();
    for arm in arms {
        ctx.checkpoint()?;
        crate::pipeline::body::collect::pattern::collect_pattern(ctx, arm.pat, scrutinee_ty)?;
        let arm_ty = match arm.body {
            etas_hir::HirMatchArmBody::Expr(expr) => collect_expr(ctx, expr, branch_expected),
            etas_hir::HirMatchArmBody::Block(block) => collect_block(ctx, block, branch_expected),
        }?;
        arm_types.push((arm_ty, arm.span));
    }
    let result = branch_result_type(ctx, expected, arm_types.iter().map(|(ty, _)| *ty));
    for (arm_ty, arm_span) in arm_types {
        ctx.checkpoint()?;
        emit_branch_assignability(ctx, arm_ty, result, arm_span);
    }
    if ctx.ctx.hir.exprs[scrutinee]
        .span(&ctx.ctx.hir.blocks)
        .source
        != span.source
    {
        return Ok(result);
    }
    Ok(result)
}

fn branch_result_type<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    expected: Option<TypeId>,
    branch_types: impl IntoIterator<Item = TypeId>,
) -> TypeId {
    if let Some(expected) = expected {
        return expected;
    }
    branch_types
        .into_iter()
        .find(|ty| !is_never_type(ctx, *ty))
        .unwrap_or_else(|| ctx.primitive(PrimitiveType::Never))
}

fn emit_branch_assignability<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    from: TypeId,
    to: TypeId,
    span: etas_core::Span,
) {
    ctx.emit(TypeConstraint::Assignable {
        from,
        to,
        origin: ConstraintOrigin { span },
        reason: AssignabilityReason::Branch,
    });
}

fn is_never_type<E>(ctx: &BodyCollectContext<'_, '_, E>, ty: TypeId) -> bool {
    matches!(
        ctx.ctx.interner.store().get(ty),
        Some(Type::Primitive(PrimitiveType::Never))
    )
}

fn collect_stage_composition<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    stages: Vec<etas_hir::HirStage>,
    span: etas_core::Span,
    expected: Option<TypeId>,
) -> Result<TypeId, E> {
    ctx.checkpoint()?;
    let expected_flow = expected.and_then(|ty| match ctx.ctx.interner.store().get(ty) {
        Some(Type::Function(flow)) => Some(flow.clone()),
        _ => None,
    });
    let input = expected_flow
        .as_ref()
        .and_then(|flow| flow.input.first().copied())
        .unwrap_or_else(|| ctx.fresh_type_var());
    let mut current = input;
    for stage in stages {
        ctx.checkpoint()?;
        let stage_ty = collect_expr(ctx, stage.expr, None)?;
        let output = ctx.fresh_type_var();
        ctx.emit(TypeConstraint::Callable {
            argument_slots: None,
            call: None,
            callee: stage_ty,
            generic_params: Vec::new(),
            generic_args: Vec::new(),
            selector_bindings: Vec::new(),
            arg_exprs: Vec::new(),
            args: vec![current],
            output,
            origin: ConstraintOrigin { span: stage.span },
        });
        current = output;
    }
    let output = expected_flow.map(|flow| flow.output).unwrap_or(current);
    if output != current {
        ctx.emit(TypeConstraint::Assignable {
            from: current,
            to: output,
            origin: ConstraintOrigin { span },
            reason: AssignabilityReason::Other,
        });
    }
    Ok(ctx.ctx.interner.intern(Type::Function(FlowType {
        input: vec![input],
        output,
        effects: None,
    })))
}

fn collect_pipeline<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    input: etas_hir::HirExprId,
    stages: Vec<etas_hir::HirStage>,
    span: etas_core::Span,
    expected: Option<TypeId>,
) -> Result<TypeId, E> {
    ctx.checkpoint()?;
    let mut current = collect_expr(ctx, input, None)?;
    for stage in stages {
        ctx.checkpoint()?;
        let stage_ty = collect_expr(ctx, stage.expr, None)?;
        let output = ctx.fresh_type_var();
        ctx.emit(TypeConstraint::Callable {
            argument_slots: None,
            call: None,
            callee: stage_ty,
            generic_params: Vec::new(),
            generic_args: Vec::new(),
            selector_bindings: Vec::new(),
            arg_exprs: Vec::new(),
            args: vec![current],
            output,
            origin: ConstraintOrigin { span: stage.span },
        });
        current = output;
    }
    if let Some(expected) = expected {
        ctx.emit(TypeConstraint::Assignable {
            from: current,
            to: expected,
            origin: ConstraintOrigin { span },
            reason: AssignabilityReason::Other,
        });
        Ok(expected)
    } else {
        Ok(current)
    }
}

fn collect_path<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    expr: etas_hir::HirExprId,
    path: &etas_hir::ResolvedPath,
    expected: Option<TypeId>,
) -> TypeId {
    if let Some(output) = super::enum_variant::collect_nullary(ctx, path, expected) {
        return output;
    }
    if let ResolveResult::Resolved(symbol) = path.resolution
        && let Some(etas_hir::SymbolDef::ImportAlias { path, .. }) =
            ctx.ctx.hir.symbols.get(symbol).map(|symbol| &symbol.def)
        && let Some(descriptor) = ctx.ctx.std_registry.lookup_qualified(path)
        && descriptor.kind == etas_std::StdSymbolKind::Constructor
        && let Some(SymbolTypeFact::Flow { signature }) = ctx.ctx.symbol_type(symbol)
        && signature.params.is_empty()
    {
        return instantiate_callable_signature(ctx, signature.clone())
            .map(|signature| signature.output)
            .unwrap_or_else(|| ctx.primitive(PrimitiveType::Never));
    }
    if let ResolveResult::Resolved(symbol) = path.resolution
        && let Some(ty) =
            super::callable_reference::collect(ctx, expr, symbol, path.span(), expected)
    {
        return ty;
    }
    match path.resolution {
        ResolveResult::Resolved(symbol) => symbol_value_type(ctx, symbol).unwrap_or_else(|| {
            if let Some(ty) = std_qualified_path_value_type(ctx, path) {
                return ty;
            }
            ctx.validate(crate::ValidationRequest::Diagnostic {
                code: etas_core::TypeDiagnosticCode::UnknownType,
                span: path.span(),
                message: "resolved symbol has no type fact".to_owned(),
            });
            ctx.primitive(PrimitiveType::Never)
        }),
        ResolveResult::PartiallyResolved(ref partial) if partial.resolved_prefix.is_some() => {
            let symbol = partial.resolved_prefix.expect("checked is_some");
            if partial.remaining.len() == 1
                && let Some(ty) =
                    std_member_value_type_for_symbol(ctx, symbol, &partial.remaining[0])
            {
                return ty;
            }
            if let Some(mut current) = symbol_value_type(ctx, symbol) {
                let mut projections = Vec::with_capacity(partial.remaining.len());
                for (member_index, member) in partial.remaining.iter().enumerate() {
                    if member_index == 0 {
                        current = super::field::agent_field_base(
                            ctx,
                            current,
                            Some(symbol),
                            member,
                            path.span(),
                        );
                    }
                    if let Some(field_ty) =
                        std_declared_field_type(ctx, current, member, path.span())
                    {
                        projections.push(crate::FieldProjectionFact {
                            receiver: current,
                            field: member.clone(),
                            output: field_ty,
                        });
                        current = field_ty;
                        continue;
                    }
                    let hint = super::field::declared_field_hint(ctx, current, member, path.span());
                    if member_index + 1 == partial.remaining.len()
                        && hint.is_none()
                        && super::method_call::has_bindable_method(ctx, current, member)
                    {
                        let output = super::method_call::collect_bound_method(
                            ctx,
                            expr,
                            current,
                            crate::facts::BoundMethodReceiver::Path {
                                symbol,
                                fields: partial.remaining[..member_index].to_vec(),
                            },
                            member,
                            expected,
                        );
                        projections.push(crate::FieldProjectionFact {
                            receiver: current,
                            field: member.clone(),
                            output,
                        });
                        current = output;
                        continue;
                    }
                    let output = hint.unwrap_or_else(|| ctx.fresh_type_var());
                    ctx.emit(TypeConstraint::FieldAccess {
                        base: current,
                        field: member.clone(),
                        output,
                        origin: ConstraintOrigin { span: path.span() },
                    });
                    projections.push(crate::FieldProjectionFact {
                        receiver: current,
                        field: member.clone(),
                        output,
                    });
                    current = output;
                }
                ctx.state
                    .provisional
                    .field_projections
                    .insert(expr, projections);
                current
            } else {
                let never = ctx.primitive(PrimitiveType::Never);
                ctx.emit(TypeConstraint::FieldAccess {
                    base: never,
                    field: partial.remaining.join("."),
                    output: never,
                    origin: ConstraintOrigin { span: path.span() },
                });
                ctx.validate(crate::ValidationRequest::Diagnostic {
                    code: etas_core::TypeDiagnosticCode::UnknownType,
                    span: path.span(),
                    message: "path could not be resolved to a typed value".to_owned(),
                });
                ctx.primitive(PrimitiveType::Never)
            }
        }
        _ => {
            if let Some(ty) = std_qualified_path_value_type(ctx, path) {
                return ty;
            }
            ctx.validate(crate::ValidationRequest::Diagnostic {
                code: etas_core::TypeDiagnosticCode::UnknownType,
                span: path.span(),
                message: "path could not be resolved to a typed value".to_owned(),
            });
            ctx.primitive(PrimitiveType::Never)
        }
    }
}

fn record_path_memory_place<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    expr: etas_hir::HirExprId,
    path: &etas_hir::ResolvedPath,
    ty: TypeId,
) {
    match &path.resolution {
        ResolveResult::Resolved(symbol) => {
            if !is_memory_place_root_type(ctx, ty) {
                return;
            }
            let Some(segments) = canonical_symbol_path(ctx, *symbol) else {
                return;
            };
            let place = ctx
                .ctx
                .interner
                .intern(Type::MemoryPlace(MemoryPlaceType { segments }));
            ctx.record_expr_memory_place(expr, place);
        }
        ResolveResult::PartiallyResolved(partial) => {
            let Some(symbol) = partial.resolved_prefix else {
                return;
            };
            let Some(base_ty) = symbol_value_type(ctx, symbol) else {
                return;
            };
            if !is_memory_place_root_type(ctx, base_ty) {
                return;
            }
            let Some(mut segments) = canonical_symbol_path(ctx, symbol) else {
                return;
            };
            segments.extend(partial.remaining.iter().cloned());
            let place = ctx
                .ctx
                .interner
                .intern(Type::MemoryPlace(MemoryPlaceType { segments }));
            ctx.record_expr_memory_place(expr, place);
        }
        _ => {}
    }
}

fn canonical_symbol_path<E>(
    ctx: &BodyCollectContext<'_, '_, E>,
    symbol: etas_hir::SymbolId,
) -> Option<Vec<String>> {
    let symbol = ctx.ctx.hir.symbols.get(symbol)?;
    if let etas_hir::SymbolDef::ImportAlias { path, .. } = &symbol.def {
        return Some(path.clone());
    }
    let module = ctx.ctx.hir.modules_arena.get(symbol.defining_module)?;
    let mut segments = module
        .name
        .as_ref()
        .map(|module_name| {
            module_name
                .segments
                .iter()
                .map(|segment| segment.name.to_string())
                .collect::<Vec<_>>()
        })
        .unwrap_or_default();
    segments.push(symbol.name.to_string());
    Some(segments)
}

fn record_field_memory_place<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    expr: etas_hir::HirExprId,
    base: etas_hir::HirExprId,
    field: &str,
) {
    let Some(base_place) = ctx
        .state
        .provisional
        .expr_memory_places
        .get(&base)
        .or_else(|| ctx.ctx.expr_memory_place(base))
        .copied()
    else {
        return;
    };
    let Some(Type::MemoryPlace(base_place)) = ctx.ctx.interner.store().get(base_place).cloned()
    else {
        return;
    };
    let mut segments = base_place.segments;
    segments.push(field.to_owned());
    let place = ctx
        .ctx
        .interner
        .intern(Type::MemoryPlace(MemoryPlaceType { segments }));
    ctx.record_expr_memory_place(expr, place);
}

fn is_memory_place_root_type<E>(ctx: &BodyCollectContext<'_, '_, E>, ty: TypeId) -> bool {
    crate::value_representation::memory_region_schema(ctx.ctx.interner.store(), ty).is_some()
}

pub fn symbol_value_type<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    symbol: etas_hir::SymbolId,
) -> Option<TypeId> {
    let fact = ctx
        .state
        .provisional
        .symbol_types
        .get(&symbol)
        .or_else(|| ctx.ctx.symbol_fact(symbol))?
        .clone();
    value_type_from_fact(ctx, fact)
}

pub fn value_type_from_fact<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    fact: SymbolTypeFact,
) -> Option<TypeId> {
    value_type_from_fact_with_instantiation(ctx, fact, true)
}

pub fn raw_value_type_from_fact<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    fact: SymbolTypeFact,
) -> Option<TypeId> {
    value_type_from_fact_with_instantiation(ctx, fact, false)
}

pub fn callable_candidate_from_fact<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    fact: SymbolTypeFact,
    instantiate_schematics: bool,
) -> Option<crate::CallableCandidate> {
    let signature = match fact {
        SymbolTypeFact::Flow { signature } | SymbolTypeFact::Tool { signature } => signature,
        SymbolTypeFact::Agent { signature } => signature.callable()?.clone(),
        _ => return None,
    };
    callable_candidate_from_signature(ctx, signature, instantiate_schematics)
}

pub(super) fn callable_candidate_from_signature<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    signature: crate::CallableSignature,
    instantiate_schematics: bool,
) -> Option<crate::CallableCandidate> {
    let signature = if instantiate_schematics {
        instantiate_callable_signature(ctx, signature)?
    } else {
        signature
    };
    let ty = ctx.ctx.interner.intern(Type::Function(FlowType {
        input: signature.params.clone(),
        output: signature.output,
        effects: signature.effects.clone(),
    }));
    Some(crate::CallableCandidate {
        ty,
        signature,
        operation: crate::CallableCandidateOperation::Call,
    })
}

pub(super) use super::callable_instantiation::instantiate_signature as instantiate_callable_signature;

fn value_type_from_fact_with_instantiation<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    fact: SymbolTypeFact,
    instantiate_schematics: bool,
) -> Option<TypeId> {
    match fact {
        SymbolTypeFact::Param { ty }
        | SymbolTypeFact::Local { ty, .. }
        | SymbolTypeFact::Field { ty }
        | SymbolTypeFact::Value { ty }
        | SymbolTypeFact::TopLevelLet { ty, .. } => Some(ty),
        SymbolTypeFact::Agent { signature } => Some(signature.component),
        SymbolTypeFact::Flow { signature } | SymbolTypeFact::Tool { signature } => {
            callable_candidate_from_fact(
                ctx,
                SymbolTypeFact::Flow { signature },
                instantiate_schematics,
            )
            .map(|candidate| candidate.ty)
        }
        _ => None,
    }
}

#[derive(Clone, Copy)]
enum SequenceKind {
    Array,
    List,
}

fn collect_sequence<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    elems: Vec<etas_hir::HirExprId>,
    span: etas_core::Span,
    kind: SequenceKind,
    expected: Option<TypeId>,
) -> Result<TypeId, E> {
    ctx.checkpoint()?;
    let expected_inner = expected.and_then(|ty| match ctx.ctx.interner.store().get(ty) {
        Some(Type::Array(inner)) => Some(*inner),
        _ => sequence_element(ctx, ty, span),
    });
    let mut elems = elems.into_iter();
    let inner = match (expected_inner, elems.next()) {
        (Some(inner), first) => {
            if let Some(first) = first {
                let actual = collect_expr(ctx, first, Some(inner))?;
                ctx.emit(TypeConstraint::Assignable {
                    from: actual,
                    to: inner,
                    origin: ConstraintOrigin { span },
                    reason: AssignabilityReason::Other,
                });
            }
            inner
        }
        (None, Some(first)) => collect_expr(ctx, first, None)?,
        (None, None) => {
            let ty = ctx.fresh_type_var();
            ctx.validate(crate::ValidationRequest::SequenceElement { ty, span });
            ty
        }
    };
    for elem in elems {
        let actual = collect_expr(ctx, elem, Some(inner))?;
        ctx.emit(TypeConstraint::Assignable {
            from: actual,
            to: inner,
            origin: ConstraintOrigin { span },
            reason: AssignabilityReason::Other,
        });
    }
    Ok(match kind {
        SequenceKind::Array => ctx.ctx.interner.intern(Type::Array(inner)),
        SequenceKind::List => expected
            .filter(|ty| sequence_element(ctx, *ty, span).is_some())
            .unwrap_or_else(|| default_sequence_type(ctx, inner, span)),
    })
}

fn collect_map_entry<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    entry: &etas_hir::HirMapEntry,
    key: TypeId,
    value: TypeId,
) -> Result<(), E> {
    ctx.checkpoint()?;
    let actual_key = collect_expr(ctx, entry.key, Some(key))?;
    let actual_value = collect_expr(ctx, entry.value, Some(value))?;
    ctx.emit(TypeConstraint::Assignable {
        from: actual_key,
        to: key,
        origin: ConstraintOrigin { span: entry.span },
        reason: AssignabilityReason::Other,
    });
    ctx.emit(TypeConstraint::Assignable {
        from: actual_value,
        to: value,
        origin: ConstraintOrigin { span: entry.span },
        reason: AssignabilityReason::Other,
    });
    Ok(())
}

fn collect_binary<E>(
    ctx: &mut BodyCollectContext<'_, '_, E>,
    op: HirBinaryOp,
    lhs: etas_hir::HirExprId,
    rhs: etas_hir::HirExprId,
    span: etas_core::Span,
) -> Result<TypeId, E> {
    ctx.checkpoint()?;
    let lhs_ty = collect_expr(ctx, lhs, None)?;
    let rhs_ty = collect_expr(ctx, rhs, Some(lhs_ty))?;
    if matches!(op, HirBinaryOp::EqEq | HirBinaryOp::BangEq) {
        ctx.validate(crate::ValidationRequest::EqualityOperands {
            left: lhs_ty,
            right: rhs_ty,
            span,
        });
    }
    if matches!(
        op,
        HirBinaryOp::Add
            | HirBinaryOp::Sub
            | HirBinaryOp::Mul
            | HirBinaryOp::Div
            | HirBinaryOp::Rem
            | HirBinaryOp::Lt
            | HirBinaryOp::LtEq
            | HirBinaryOp::Gt
            | HirBinaryOp::GtEq
    ) {
        ctx.emit(TypeConstraint::NumericFamilyOperation {
            family: crate::numeric_family::Family::Number,
            operand: lhs_ty,
            origin: ConstraintOrigin { span },
        });
    }
    ctx.emit(TypeConstraint::Assignable {
        from: rhs_ty,
        to: lhs_ty,
        origin: ConstraintOrigin { span },
        reason: AssignabilityReason::Other,
    });
    if op == HirBinaryOp::BitXor {
        ctx.emit(TypeConstraint::NumericFamilyOperation {
            family: crate::numeric_family::Family::Integer,
            operand: lhs_ty,
            origin: ConstraintOrigin { span },
        });
    }
    Ok(match op {
        HirBinaryOp::AndAnd
        | HirBinaryOp::OrOr
        | HirBinaryOp::EqEq
        | HirBinaryOp::BangEq
        | HirBinaryOp::Lt
        | HirBinaryOp::LtEq
        | HirBinaryOp::Gt
        | HirBinaryOp::GtEq => ctx.primitive(PrimitiveType::Bool),
        _ => lhs_ty,
    })
}
