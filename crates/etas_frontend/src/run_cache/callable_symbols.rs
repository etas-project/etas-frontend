//! Authored declaration signatures are compiler input. Executable calls carry
//! the selected interface in the interpreter layout.
use crate::CheckedProgramData;
use etas_hir::SymbolId;
use etas_types::{SymbolTypeFact, TypeFacts};
use etas_utils::ProfileHandle;
use std::{
    collections::{BTreeMap, HashMap},
    sync::{Arc, OnceLock},
};

type Symbols = HashMap<SymbolId, SymbolTypeFact>;

#[derive(Debug)]
pub(crate) struct ArchivedCallableSymbols {
    packed: Box<[u8]>,
    decoded: OnceLock<Result<Symbols, &'static str>>,
    profile: ProfileHandle,
}

impl ArchivedCallableSymbols {
    pub(super) fn separate(types: &mut TypeFacts, profile: &ProfileHandle) -> Option<Vec<u8>> {
        let mut declarations = BTreeMap::new();
        types.symbol_types.retain(|symbol, fact| {
            if matches!(
                fact,
                SymbolTypeFact::Flow { .. }
                    | SymbolTypeFact::Tool { .. }
                    | SymbolTypeFact::EffectAction { .. }
            ) {
                declarations.insert(*symbol, std::mem::replace(fact, SymbolTypeFact::Error));
                false
            } else {
                true
            }
        });
        if declarations.is_empty() {
            return Some(Vec::new());
        }
        types.symbol_types.shrink_to_fit();
        let raw = crate::library_hir::encode_prepared_value(&declarations).ok()?;
        super::entry::pack(&raw, "callable_symbols", profile)
    }

    pub(super) fn attach(program: &mut CheckedProgramData, packed: &[u8], profile: &ProfileHandle) {
        if !packed.is_empty() {
            profile.counter("run.skipped_callable_symbol_bytes", packed.len() as u64);
            program.archived_callable_symbols = Some(Arc::new(Self {
                packed: packed.into(),
                decoded: OnceLock::new(),
                profile: profile.clone(),
            }));
        }
    }

    pub(super) fn decode(packed: &[u8]) -> Option<Symbols> {
        if packed.is_empty() {
            return Some(HashMap::new());
        }
        crate::library_hir::decode_prepared_value(&super::entry::unpack(packed)?).ok()
    }

    pub(crate) fn symbol(&self, symbol: &SymbolId) -> Option<&SymbolTypeFact> {
        self.get().ok()?.get(symbol)
    }

    fn get(&self) -> Result<&Symbols, &'static str> {
        self.decoded
            .get_or_init(|| {
                self.profile
                    .counter("compiler.open_archived_callable_symbols", 1);
                Self::decode(&self.packed).ok_or("invalid compiler callable declarations")
            })
            .as_ref()
            .map_err(|reason| *reason)
    }
}

impl CheckedProgramData {
    /// Read authored signature evidence while constructing a compiler or reflection view.
    pub(crate) fn compiler_symbol_type(&self, symbol: &SymbolId) -> Option<&SymbolTypeFact> {
        self.types.symbol_types.get(symbol).or_else(|| {
            self.archived_callable_symbols
                .as_ref()?
                .get()
                .ok()?
                .get(symbol)
        })
    }

    pub(crate) fn compiler_symbol_types(
        &self,
    ) -> Result<impl Iterator<Item = (&SymbolId, &SymbolTypeFact)>, &'static str> {
        let archived = self
            .archived_callable_symbols
            .as_ref()
            .map(|symbols| symbols.get())
            .transpose()?;
        Ok(self
            .types
            .symbol_types
            .iter()
            .chain(archived.into_iter().flatten()))
    }

    pub(crate) fn compiler_types_with_callable_symbols(
        &self,
    ) -> Result<Arc<TypeFacts>, &'static str> {
        let Some(archive) = &self.archived_callable_symbols else {
            return Ok(self.types.clone());
        };
        let mut types = self.types.as_ref().clone();
        types.symbol_types.extend(
            archive
                .get()?
                .iter()
                .map(|(symbol, fact)| (*symbol, fact.clone())),
        );
        Ok(Arc::new(types))
    }
}

impl etas_core::memory::RetainedSize for ArchivedCallableSymbols {
    fn visit_retained<'a>(&'a self, visitor: &mut etas_core::memory::MemoryVisitor<'a>) {
        self.packed.visit_retained(visitor);
        if let Some(Ok(symbols)) = self.decoded.get() {
            symbols.visit_retained(visitor);
        }
    }
}
