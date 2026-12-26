//! A closed escaping row alone does not establish that a codec is pure.
//! Check the callback itself when it enters the standard JsonCodec record.
use super::super::lexical_capture;
use etas_core::{Diagnostic, TypeDiagnosticCode};
use etas_effects::{Determinism, EffectFacts, EffectSummary, EffectUnit, InterpreterSupport};
use etas_hir::{HirExpr, HirExprId, HirFieldInit, HirRevision, HirStmt, ResolveResult, SymbolDef};
use etas_types::{SymbolTypeFact, Type, TypeId, TypeOutput};

pub(super) fn validate(
    hir: &HirRevision,
    types: &TypeOutput,
    effects: &EffectFacts,
) -> Result<Vec<Diagnostic>, String> {
    let mut layouts = None;
    let mut diagnostics = vec![];
    for (expr, node) in hir.exprs.iter() {
        let HirExpr::Record(record) = node else {
            continue;
        };
        let Some(Type::Applied { constructor, .. }) = types
            .facts
            .expr_types
            .get(&expr)
            .and_then(|ty| types.store.get(*ty))
        else {
            continue;
        };
        if !matches!(types.store.get(TypeId(constructor.0)), Some(Type::Nominal(owner)) if owner.name == "std.json.JsonCodec")
        {
            continue;
        }
        if layouts.is_none() {
            layouts = Some(etas_hir_analysis::closures::analyze_runtime_captures(
                &hir.view(),
            )?);
        }
        let captured = lexical_capture::retained_bindings(
            hir,
            layouts.as_ref().unwrap(),
            expr,
            |_| None,
            |symbol| {
                matches!(
                    types.facts.symbol_types.get(&symbol),
                    Some(SymbolTypeFact::Local { mutable: true, .. })
                )
            },
        );
        if !captured.is_empty() {
            diagnostics.push(Diagnostic::type_check(
                TypeDiagnosticCode::TypeMismatch,
                record.span,
                "JsonCodec callbacks cannot capture mutable bindings",
            ));
        }
        for field in &record.fields {
            let (unit, span) = match field {
                HirFieldInit::Named { value, span, .. } => {
                    (callback(hir, effects, Some(*value), None), *span)
                }
                HirFieldInit::Shorthand {
                    resolution, span, ..
                } => (callback(hir, effects, None, Some(resolution)), *span),
            };
            let pure = unit.is_some_and(|unit| {
                effects.unit_summary(&unit).is_some_and(pure_summary)
                    && effects
                        .suspension
                        .get(&unit)
                        .is_none_or(|summary| summary.proven_non_suspending())
            });
            if !pure {
                diagnostics.push(Diagnostic::type_check(TypeDiagnosticCode::TypeMismatch,
                    span, "JsonCodec callback must be deterministic, non-suspending and request no actions, including handled actions"));
            }
        }
    }
    Ok(diagnostics)
}

fn pure_summary(summary: &EffectSummary) -> bool {
    summary.determinism == Determinism::Deterministic
        && matches!(summary.support, InterpreterSupport::LocalOnly)
        && summary.escaping_effects.is_empty()
        && summary.requested_actions.is_empty()
        && summary.handled_actions.is_empty()
        && summary.default_actions.is_empty()
        && summary.action_trace.action_set().is_empty()
        && !summary.action_trace.has_parameter_calls()
}

fn callback<'a>(
    hir: &'a HirRevision,
    effects: &EffectFacts,
    mut value: Option<HirExprId>,
    mut reference: Option<&'a ResolveResult>,
) -> Option<EffectUnit> {
    // Follow immutable aliases only. A reassigned callback cannot be proven
    // safe by inspecting the initializer it happened to have at declaration.
    let mut visited = std::collections::HashSet::new();
    loop {
        if let Some(expr) = value.take() {
            match hir.exprs.get(expr)? {
                HirExpr::Lambda { .. } => return effects.unit_effects.keys().find(|unit|
                    matches!(unit, EffectUnit::AnonymousFlow { value, .. } if *value == expr)
                ).copied(),
                HirExpr::Path(path) => reference = Some(&path.resolution),
                _ => return None,
            }
        }
        let ResolveResult::Resolved(symbol) = reference.take()? else {
            return None;
        };
        let symbol = hir.canonical_source_symbol(*symbol)?;
        if !visited.insert(symbol) {
            return None;
        }
        match &hir.symbols.get(symbol)?.def {
            SymbolDef::Item { item } => return Some(EffectUnit::Item(*item)),
            SymbolDef::Local {
                binding,
                initializer,
                ..
            } if matches!(hir.stmts[*binding], HirStmt::Let { .. }) => {
                value = *initializer;
            }
            _ => return None,
        }
    }
}
