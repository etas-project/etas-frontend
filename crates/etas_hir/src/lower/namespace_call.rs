use etas_syntax::ast;

use super::program::LowerCtx;
use crate::{HirExpr, HirExprId, ResolveResult, SymbolDef};

impl LowerCtx {
    pub(super) fn lower_std_namespace_callee(
        &mut self,
        receiver: HirExprId,
        member: &ast::Name,
        associated: bool,
    ) -> bool {
        let HirExpr::Path(path) = &self.hir.exprs[receiver] else {
            return false;
        };
        if let ResolveResult::Resolved(owner) = path.resolution {
            let resolution = self.symbols.resolve_member(owner, &member.text);
            if !matches!(resolution, ResolveResult::Unresolved) {
                let mut path = path.clone();
                path.push_segment(member, path.span().cover(member.span));
                path.resolution = resolution;
                self.source_map.map_expr(receiver, path.span());
                *self.hir.exprs.get_mut(receiver).expect("lowered receiver") = HirExpr::Path(path);
                return true;
            }
        }
        let mut qualified = match &path.resolution {
            ResolveResult::Resolved(symbol) => {
                let Some(symbol) = self.symbols.get(*symbol) else {
                    return false;
                };
                let SymbolDef::ImportAlias { path, .. } = &symbol.def else {
                    return false;
                };
                path.clone()
            }
            ResolveResult::PartiallyResolved(partial) => {
                if let Some(prefix) = partial.resolved_prefix {
                    let Some(symbol) = self.symbols.get(prefix) else {
                        return false;
                    };
                    let SymbolDef::ImportAlias { path, .. } = &symbol.def else {
                        return false;
                    };
                    let mut qualified = path.clone();
                    qualified.extend(partial.remaining.iter().cloned());
                    qualified
                } else {
                    path.segments
                        .iter()
                        .map(|segment| segment.name.to_string())
                        .collect()
                }
            }
            ResolveResult::Unresolved | ResolveResult::Ambiguous(_) => return false,
        };
        // Associated enum constructors are static namespace members, not methods.
        let enum_constructor = self
            .std_registry
            .lookup_qualified(&qualified)
            .and_then(|owner| self.std_registry.enum_constructor(owner.id, &member.text))
            .is_some();
        if !self
            .std_registry
            .modules()
            .any(|module| module.path == qualified)
            && !enum_constructor
        {
            return false;
        }
        if associated && !enum_constructor {
            self.diagnostics.push(etas_core::Diagnostic::syntax(
                etas_core::SyntaxDiagnosticCode::InvalidExpression,
                member.span,
                "use `.` to select a module item, reserving `::` for members",
            ));
        }
        qualified.push(member.text.clone());
        let mut path = path.clone();
        let mut span = path.span();
        span.range.end = member.span.range.end;
        let Some(symbol) = self.resolve_std_qualified_path(&qualified, span) else {
            return false;
        };
        path.push_segment(member, span);
        path.resolution = ResolveResult::Resolved(symbol);
        self.source_map.map_expr(receiver, path.span());
        // Reuse the receiver slot so the namespace path does not become an
        // orphan expression when the call is normalized.
        *self
            .hir
            .exprs
            .get_mut(receiver)
            .expect("lowered namespace receiver exists") = HirExpr::Path(path);
        true
    }
}
