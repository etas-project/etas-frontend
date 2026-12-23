use std::collections::HashMap;

use etas_core::{Diagnostic, TypeDiagnosticCode};
use etas_hir::{HirItem, HirModuleId, HirRevision, HirType, HirTypeDeclBody};
use etas_types::{SymbolTypeFact, Type, TypeId, TypeOutput};

use crate::StandardLibraryMode;

/// Check materialized projections, after inference has resolved the receiver of
/// each path segment and removed bound methods from the field projection list.
pub(super) fn check(
    hir: &HirRevision,
    types: &TypeOutput,
    mode: StandardLibraryMode,
) -> Vec<Diagnostic> {
    if types.facts.field_projections.is_empty() {
        return Vec::new();
    }
    let mut source = HashMap::new();
    for (item, declaration) in hir.items.iter() {
        let HirItem::Type(decl) = declaration else {
            continue;
        };
        let HirTypeDeclBody::Representation(repr) = decl.body else {
            continue;
        };
        let HirType::Record { fields, .. } = &hir.types[repr] else {
            continue;
        };
        let Some(
            SymbolTypeFact::NominalType { constructor, .. } | SymbolTypeFact::Type { constructor },
        ) = types.facts.symbol_types.get(&decl.symbol)
        else {
            continue;
        };
        source.insert(TypeId(constructor.0), (hir.item_module(item), fields));
    }
    // Imported contracts use canonical nominal paths, independent of local aliases.
    let external = hir
        .private_record_fields
        .iter()
        .map(|(path, fields)| (path.join("."), fields))
        .collect::<HashMap<_, _>>();
    let mut errors = Vec::new();
    for (&expr, projections) in &types.facts.field_projections {
        for projection in projections {
            let owner = match types.store.get(projection.receiver) {
                Some(Type::Applied { constructor, .. }) => TypeId(constructor.0),
                _ => projection.receiver,
            };
            let Some(Type::Nominal(nominal)) = types.store.get(owner) else {
                continue;
            };
            let field = &projection.field;
            let private = if let Some((module, fields)) = source.get(&owner) {
                let caller = hir
                    .index()
                    .expr_item
                    .get(&expr)
                    .and_then(|&item| hir.item_module(item));
                (caller.is_none() || caller != *module)
                    && !(mode == StandardLibraryMode::SourceBootstrap
                        && sdk_module(hir, caller)
                        && sdk_module(hir, *module))
                    && fields.iter().any(|decl| {
                        !decl.is_public()
                            && hir
                                .symbols
                                .get(decl.symbol)
                                .is_some_and(|s| s.name == *field)
                    })
            } else {
                external
                    .get(&nominal.name)
                    .is_some_and(|fields| fields.contains(field))
            };
            if private {
                errors.push((
                    expr,
                    Diagnostic::type_check(
                        TypeDiagnosticCode::UnknownField,
                        hir.exprs[expr].span(&hir.blocks),
                        format!(
                            "field `{field}` of `{}` is private to its defining module",
                            nominal.name
                        ),
                    ),
                ));
                break;
            }
        }
    }
    errors.sort_by_key(|(expr, _)| *expr);
    errors
        .into_iter()
        .map(|(_, diagnostic)| diagnostic)
        .collect()
}

// Only the SDK bootstrap compiles cooperating std implementation modules
// together. Ordinary projects always use the SDK's published field contracts.
fn sdk_module(hir: &HirRevision, module: Option<HirModuleId>) -> bool {
    module
        .and_then(|id| hir.modules_arena[id].name.as_ref())
        .and_then(|path| path.segments.first())
        .is_some_and(|root| root.name == "std")
}
