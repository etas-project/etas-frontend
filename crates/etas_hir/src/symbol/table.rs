use super::SymbolIds;
use crate::{HirText, Symbol, SymbolData, SymbolId};

#[derive(Clone, Debug, Default, etas_core::RetainedSize, serde::Serialize, serde::Deserialize)]
pub struct SymbolTable {
    pub(crate) symbols: crate::ImageRows<Symbol>,
    members: crate::ImageMap<(SymbolId, HirText), SymbolIds>,
    // Positional IDs into immutable symbol rows. Keep the source order of
    // aliases for descriptor projection without traversing every local.
    #[serde(skip)]
    alias_slots: Option<Box<[usize]>>,
}

impl SymbolTable {
    pub fn insert_member(&mut self, owner: SymbolId, name: String, member: SymbolId) {
        self.members
            .editable()
            .entry((owner, name.into()))
            .or_default()
            .insert_sorted(member);
    }

    pub fn rebind_member_owner(&mut self, from: SymbolId, to: SymbolId) {
        if from == to {
            return;
        }
        let names = self
            .members
            .editable()
            .keys()
            .filter_map(|(owner, name)| (*owner == from).then_some(name.clone()))
            .collect::<Vec<_>>();
        for name in names {
            if let Some(members) = self.members.editable().remove(&(from, name.clone())) {
                for &member in members.iter() {
                    self.insert_member(to, name.to_string(), member);
                }
            }
        }
    }

    pub(crate) fn member_symbols(&self, owner: SymbolId, name: &str) -> &[SymbolId] {
        self.members
            .get(&(owner, name.into()))
            .map(|members| &**members)
            .unwrap_or_default()
    }

    pub fn resolve_member(&self, owner: SymbolId, name: &str) -> crate::ResolveResult {
        match self.member_symbols(owner, name) {
            [symbol] => crate::ResolveResult::Resolved(*symbol),
            symbols if !symbols.is_empty() => self
                .effect_action_overload_root(symbols)
                .map(crate::ResolveResult::Resolved)
                .unwrap_or_else(|| crate::ResolveResult::Ambiguous(symbols.into())),
            _ => crate::ResolveResult::Unresolved,
        }
    }

    /// Action declarations with the same effect owner share a request name.
    /// Each declaration remains a separate symbol for checked overload inputs.
    pub fn effect_action_overload_root(&self, candidates: &[SymbolId]) -> Option<SymbolId> {
        let first = *candidates.first()?;
        self.members.iter().find_map(|((owner, _), members)| {
            (self.get(*owner)?.kind == crate::SymbolKind::Effect
                && members.contains(&first)
                && candidates
                    .iter()
                    .all(|candidate| members.contains(candidate))
                && members.iter().all(|member| {
                    self.get(*member)
                        .is_some_and(|symbol| symbol.kind == crate::SymbolKind::EffectAction)
                }))
            .then(|| members[0])
        })
    }

    pub(crate) fn freeze_rows(&mut self, budget: &etas_utils::MemoryBudget) -> Result<(), String> {
        if let crate::ImageRows::Editable(rows) = &self.symbols {
            self.alias_slots = Some(
                rows.iter()
                    .enumerate()
                    .filter_map(|(slot, symbol)| {
                        matches!(symbol.def, crate::SymbolDef::ImportAlias { .. }).then_some(slot)
                    })
                    .collect(),
            );
        }
        self.symbols.freeze_body(budget)
    }

    pub fn import_aliases(&self) -> Box<dyn Iterator<Item = &Symbol> + '_> {
        if let Some(slots) = &self.alias_slots {
            Box::new(
                slots
                    .iter()
                    .map(|&i| self.symbols.get(i).expect("frozen alias slot")),
            )
        } else {
            Box::new(
                self.iter()
                    .filter(|s| matches!(s.def, crate::SymbolDef::ImportAlias { .. })),
            )
        }
    }

    pub(crate) fn is_import_alias(&self, id: SymbolId) -> bool {
        if let Some(slots) = &self.alias_slots {
            slots.binary_search(&id.index()).is_ok()
        } else {
            self.get(id)
                .is_some_and(|s| matches!(s.def, crate::SymbolDef::ImportAlias { .. }))
        }
    }

    pub fn alloc(&mut self, data: SymbolData) -> SymbolId {
        self.alias_slots = None;
        let id = SymbolId(self.symbols.len().min(u32::MAX as usize) as u32);
        self.symbols.editable().push(Symbol {
            id,
            name: data.name.into(),
            kind: data.kind,
            visibility: data.visibility,
            defining_module: data.defining_module,
            defining_item: data.defining_item,
            def: data.def,
            declared_type: data.declared_type,
            definition_span: data.definition_span,
        });
        id
    }

    pub fn get(&self, id: SymbolId) -> Option<&Symbol> {
        self.symbols.get(id.index())
    }

    pub fn get_mut(&mut self, id: SymbolId) -> Option<&mut Symbol> {
        self.alias_slots = None;
        self.symbols.editable().get_mut(id.index())
    }

    pub fn find_by_name(&self, name: &str) -> Vec<SymbolId> {
        self.symbols
            .iter()
            .filter(|symbol| symbol.name == name)
            .map(|symbol| symbol.id)
            .collect()
    }

    pub fn iter(&self) -> impl Iterator<Item = &Symbol> {
        self.symbols.iter()
    }

    pub fn len(&self) -> usize {
        self.symbols.len()
    }

    pub fn is_empty(&self) -> bool {
        self.symbols.len() == 0
    }
}
