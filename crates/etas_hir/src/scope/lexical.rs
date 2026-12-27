//! Canonical lexical scope storage for name resolution.
//!
//! `ScopeTree` owns lexical scope records, parent links, and per-namespace symbol
//! bindings. It is the source of truth for lookup. Structural HIR traversal lives
//! in `crate::view`; `HirTreeIndex` may derive scope-owner and scope-child indexes
//! from this storage, but passes must not treat those indexes as a second scope
//! store.

use std::collections::HashMap;

use etas_core::Span;

use crate::{HirBlockId, HirExprId, HirItemId, HirModuleId, ResolveResult, ScopeId, SymbolId};

#[derive(Clone, Debug, Default, etas_core::RetainedSize, serde::Serialize, serde::Deserialize)]
pub struct ScopeTree {
    #[serde(serialize_with = "serialize_scopes")]
    pub(crate) scopes: crate::Arena<ScopeId, Scope>,
}

fn serialize_scopes<S: serde::Serializer>(
    scopes: &crate::Arena<ScopeId, Scope>,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    use serde::Serialize;
    if crate::image::compiler_indexes() {
        return scopes.serialize(serializer);
    }
    // Frame and checkpoint operations use checked symbol IDs. Select their
    // fields here, before the page encoder switches to its flat row format.
    scopes
        .map_rows(|scope| Scope {
            id: scope.id,
            parent: scope.parent,
            owner: scope.owner,
            symbols: scope.symbols.clone(),
            names: None,
            span: scope.span,
        })
        .serialize(serializer)
}

impl ScopeTree {
    pub fn alloc(&mut self, parent: Option<ScopeId>, owner: ScopeOwner, span: Span) -> ScopeId {
        let id = ScopeId(self.scopes.len().min(u32::MAX as usize) as u32);
        self.scopes.alloc(Scope {
            id,
            parent,
            owner,
            symbols: Default::default(),
            names: None,
            span,
        });
        id
    }

    pub fn insert(&mut self, scope: ScopeId, name: String, symbol: SymbolId) -> Option<SymbolId> {
        self.insert_in_namespace(scope, ScopeNamespace::Item, name, symbol)
    }

    pub fn insert_module(
        &mut self,
        scope: ScopeId,
        name: String,
        symbol: SymbolId,
    ) -> Option<SymbolId> {
        self.insert_in_namespace(scope, ScopeNamespace::Module, name, symbol)
    }

    pub fn insert_in_namespace(
        &mut self,
        scope: ScopeId,
        namespace: ScopeNamespace,
        name: String,
        symbol: SymbolId,
    ) -> Option<SymbolId> {
        let scope = &mut self.scopes[scope];
        let entry = scope
            .names
            .get_or_insert_with(Default::default)
            .entry((namespace, name))
            .or_default();
        let previous = entry.first().copied();
        entry.push(symbol);
        if !scope.symbols.contains(&symbol) {
            scope.symbols.push(symbol);
        }
        previous
    }

    pub fn lookup_local(&self, scope: ScopeId, name: &str) -> Option<SymbolId> {
        self.lookup_local_in_namespace(scope, ScopeNamespace::Item, name)
    }

    pub fn lookup_local_in_namespace(
        &self,
        scope: ScopeId,
        namespace: ScopeNamespace,
        name: &str,
    ) -> Option<SymbolId> {
        self.scopes[scope]
            .names
            .as_ref()?
            .get(&(namespace, name.to_owned()))
            .and_then(|symbols| match symbols.as_slice() {
                [symbol] => Some(*symbol),
                _ => None,
            })
    }

    pub fn lookup(&self, scope: ScopeId, name: &str) -> ResolveResult {
        self.lookup_in_namespace(scope, ScopeNamespace::Item, name)
    }

    pub fn lookup_module(&self, scope: ScopeId, name: &str) -> ResolveResult {
        self.lookup_in_namespace(scope, ScopeNamespace::Module, name)
    }

    pub fn lookup_in_namespace(
        &self,
        scope: ScopeId,
        namespace: ScopeNamespace,
        name: &str,
    ) -> ResolveResult {
        let mut current = Some(scope);
        while let Some(scope_id) = current {
            let scope = &self.scopes[scope_id];
            if let Some(symbols) = scope
                .names
                .as_ref()
                .and_then(|names| names.get(&(namespace, name.to_owned())))
            {
                return match symbols.as_slice() {
                    [symbol] => ResolveResult::Resolved(*symbol),
                    [] => ResolveResult::Unresolved,
                    many => ResolveResult::Ambiguous(many.into()),
                };
            }
            current = scope.parent;
        }
        ResolveResult::Unresolved
    }

    pub fn get(&self, id: ScopeId) -> Option<&Scope> {
        self.scopes.get(id)
    }

    /// Exclusive ID bound; linked scopes can leave holes below this limit.
    pub fn id_limit(&self) -> usize {
        self.scopes.len()
    }

    pub fn retain(&mut self, mut keep: impl FnMut(&Scope) -> bool) {
        self.scopes.retain(|_, scope| keep(scope));
    }

    pub fn extend_linked(&mut self, scopes: impl IntoIterator<Item = Scope>) {
        self.scopes
            .extend_linked(scopes.into_iter().map(|scope| (scope.id, scope)));
    }

    pub fn iter(&self) -> impl Iterator<Item = &Scope> {
        self.scopes.iter().map(|(_, scope)| scope)
    }
}

type ScopeNames = HashMap<(ScopeNamespace, String), Vec<SymbolId>>;

// Installed frames keep the declared IDs. Name lookup is a compiler operation.
mod scope_names {
    use super::ScopeNames;
    use serde::{Deserialize, Deserializer, Serializer, ser::SerializeMap};

    pub(super) fn serialize<S: Serializer>(
        names: &Option<Box<ScopeNames>>,
        s: S,
    ) -> Result<S::Ok, S::Error> {
        match names {
            Some(names) => crate::serde_ordered::map(names, s),
            None => s.serialize_map(Some(0))?.end(),
        }
    }
    pub(super) fn deserialize<'de, D: Deserializer<'de>>(
        d: D,
    ) -> Result<Option<Box<ScopeNames>>, D::Error> {
        let names = ScopeNames::deserialize(d)?;
        Ok((!names.is_empty()).then(|| Box::new(names)))
    }
}

#[derive(Clone, Debug, etas_core::RetainedSize, serde::Serialize, serde::Deserialize)]
pub struct Scope {
    pub id: ScopeId,
    pub parent: Option<ScopeId>,
    pub owner: ScopeOwner,
    pub symbols: crate::SymbolIds,
    #[serde(with = "scope_names")]
    names: Option<Box<ScopeNames>>,
    pub span: Span,
}

#[derive(
    Clone,
    Copy,
    Debug,
    PartialEq,
    Eq,
    Hash,
    etas_core::RetainedSize,
    serde::Serialize,
    serde::Deserialize,
    PartialOrd,
    Ord,
)]
pub enum ScopeNamespace {
    Item,
    Module,
}

#[derive(
    Clone, Copy, Debug, PartialEq, Eq, etas_core::RetainedSize, serde::Serialize, serde::Deserialize,
)]
pub enum ScopeOwner {
    Module(HirModuleId),
    Item(HirItemId),
    Block(HirBlockId),
    Lambda(HirExprId),
    Handler(HirExprId),
    MatchArm(HirExprId),
}
