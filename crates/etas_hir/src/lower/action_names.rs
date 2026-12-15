//! Only a request or an action arm can omit the effect. Resolve its owner
//! before lowering arguments, patterns or any surrounding effect contracts.
use super::program::LowerCtx;
use crate::*;
use etas_core::Span;
use etas_std::{StdDecl, StdSymbolId};
use etas_syntax::ast;
use std::cell::OnceCell;
use std::collections::HashMap;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Owner {
    Source(SymbolId),
    Standard(StdSymbolId),
    External(Vec<String>),
}

#[derive(Default)]
pub(super) struct ActionNames {
    // Some SDKs store action declarations in a separate actions module.
    // Build the fallback only once, using the same uniqueness rule as a
    // qualified request.
    standard: OnceCell<HashMap<String, HashMap<String, Option<StdSymbolId>>>>,
    pub(super) prelude: Vec<(String, Owner)>,
    scoped: HashMap<ScopeId, Vec<(String, Owner)>>,
    pub(super) external: HashMap<Vec<String>, Vec<String>>,
}

impl ActionNames {
    pub(super) fn expose(&mut self, scope: ScopeId, name: &str, owner: Owner) {
        let bindings = self.scoped.entry(scope).or_default();
        if !bindings.iter().any(|(_, bound)| *bound == owner) {
            bindings.push((name.to_owned(), owner));
        }
    }

    pub(super) fn standard_action(
        &self,
        registry: &etas_std::StdRegistry,
        owner: &etas_std::StdSymbol,
        name: &str,
    ) -> Option<StdSymbolId> {
        let StdDecl::Effect(effect) = &owner.decl else {
            return None;
        };
        let mut path = owner.qualified_path.clone();
        path.push(name.to_owned());
        if let Some(symbol) = registry.lookup_qualified(&path)
            && matches!(symbol.decl, StdDecl::EffectAction(_))
        {
            return Some(symbol.id);
        }
        let actions = self.standard.get_or_init(|| {
            let mut actions = HashMap::<String, HashMap<String, Option<StdSymbolId>>>::new();
            for symbol in registry.symbols() {
                if let StdDecl::EffectAction(decl) = &symbol.decl {
                    actions
                        .entry(decl.owner.clone())
                        .or_default()
                        .entry(decl.name.clone())
                        .and_modify(|entry| *entry = None)
                        .or_insert(Some(symbol.id));
                }
            }
            actions
        });
        *actions.get(&effect.name)?.get(name)?
    }

    pub(super) fn with_standard_prelude(registry: &etas_std::StdRegistry) -> Self {
        let prelude = registry
            .prelude()
            .symbols()
            .filter_map(|binding| {
                matches!(registry.symbol(binding.id)?.decl, StdDecl::Effect(_))
                    .then(|| (binding.name.clone(), Owner::Standard(binding.id)))
            })
            .collect();
        Self {
            prelude,
            ..Self::default()
        }
    }
}

pub enum ImportedEffect<'a> {
    Source(&'a ast::Item),
    Standard(StdSymbolId),
    External(Vec<String>, Vec<String>),
}

impl LowerCtx {
    pub(super) fn lower_action_ref(
        &mut self,
        effect: &ast::EffectRef,
        action: &ast::Name,
        scope: ScopeId,
        item: HirItemId,
    ) -> ResolvedActionRef {
        if !effect.path.segments.is_empty() {
            let effect = self.lower_effect_ref(effect, scope, item);
            return self.resolve_action(effect, action);
        }

        let mut candidates = Vec::new();
        let mut current = Some(scope);
        while let Some(id) = current {
            if let Some(bindings) = self.action_names.scoped.get(&id) {
                self.collect_actions(bindings, &action.text, &mut candidates);
            }
            current = self.scopes.get(id).unwrap().parent;
        }
        // As for ordinary names, implicit prelude bindings are a fallback.
        if candidates.is_empty() {
            self.collect_actions(&self.action_names.prelude, &action.text, &mut candidates);
        }
        let span = action.span;
        let [(name, owner)] = candidates.as_slice() else {
            if candidates.is_empty() {
                self.diagnostics
                    .unresolved_effect_action(&action.text, span);
            } else {
                let mut choices = candidates
                    .iter()
                    .map(|(owner, _)| format!("{owner}.{}", action.text))
                    .collect::<Vec<_>>();
                choices.sort();
                choices.dedup();
                self.diagnostics
                    .ambiguous_action(&action.text, &choices, span);
            }
            return ResolvedActionRef {
                effect: HirEffectRef {
                    path: crate::unresolved_path_from_segments(&[], span),
                    args: Vec::new(),
                    span,
                },
                action: action.text.clone(),
                action_symbol: ResolveResult::Unresolved,
                span,
            };
        };
        let owner = match owner {
            Owner::Source(owner) => *owner,
            Owner::Standard(id) => {
                let path = self
                    .std_registry
                    .symbol(*id)
                    .unwrap()
                    .qualified_path
                    .clone();
                self.resolve_std_qualified_path(&path, span).unwrap()
            }
            Owner::External(path) => self.external_effect_owner(scope, name, path, span),
        };
        let mut path = crate::unresolved_path_from_segments(&[name], span);
        path.resolution = ResolveResult::Resolved(owner);
        self.resolve_action(
            HirEffectRef {
                path,
                args: Vec::new(),
                span,
            },
            action,
        )
    }

    fn collect_actions(
        &self,
        bindings: &[(String, Owner)],
        action: &str,
        candidates: &mut Vec<(String, Owner)>,
    ) {
        for (name, owner) in bindings {
            if candidates.iter().any(|(_, seen)| seen == owner) {
                continue;
            }
            let count = match owner {
                Owner::Source(symbol) => self.symbols.member_symbols(*symbol, action).len(),
                Owner::Standard(id) => {
                    let symbol = self.std_registry.symbol(*id).unwrap();
                    self.action_names
                        .standard_action(&self.std_registry, symbol, action)
                        .map_or(0, |id| self.std_registry.action_declarations(id).count())
                }
                Owner::External(path) => self.action_names.external[path]
                    .iter()
                    .filter(|member| *member == action)
                    .count(),
            };
            // Overloads have distinct declarations, even on the same owner.
            for _ in 0..count {
                candidates.push((name.clone(), owner.clone()));
            }
        }
    }

    fn external_effect_owner(
        &mut self,
        scope: ScopeId,
        name: &str,
        path: &[String],
        span: Span,
    ) -> SymbolId {
        if let ResolveResult::Resolved(symbol) = self.scopes.lookup(scope, name) {
            return symbol;
        }
        // A wildcard import receives its lexical binding in the import pass.
        self.alloc_symbol_with_def(SymbolData {
            name: name.into(),
            kind: SymbolKind::Import,
            visibility: Visibility::Private,
            defining_module: self.current_module,
            defining_item: None,
            def: SymbolDef::ImportAlias {
                path: path.to_vec(),
                origin: ImportAliasOrigin::SourceImport,
            },
            declared_type: None,
            definition_span: span,
        })
    }
}
