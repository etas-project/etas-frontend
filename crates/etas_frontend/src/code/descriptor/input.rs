use crate::{CheckedProgramData, ResolvedImports};

/// Inputs already produced by the signature and registry stages. This view is
/// not a checked-program permit; it can only project descriptive identities.
#[derive(Clone, Copy, etas_core::RetainedSize)]
pub(crate) struct DescriptorInput<'a> {
    pub hir: &'a etas_hir::HirRevision,
    pub sources: Option<&'a crate::SourceBundle>,
    pub types: &'a etas_types::TypeFacts,
    pub type_store: &'a etas_types::TypeStore,
    pub std_registry: &'a etas_std::StdRegistry,
    pub standard_library_mode: crate::StandardLibraryMode,
    pub resolved_imports: &'a ResolvedImports,
    pub module_index: &'a crate::ModuleIndex,
    pub effect_registry: &'a etas_effects::EffectRegistry,
    pub analysis: Option<&'a etas_effects::EffectFacts>,
    pub archived_effects: Option<&'a crate::run_cache::ArchivedEffects>,
    pub archived_callable_symbols: Option<&'a crate::run_cache::ArchivedCallableSymbols>,
    pub archived_items: Option<&'a crate::run_cache::ArchivedItemSummaries>,
    pub foreign_type_bindings: Option<&'a crate::code::definition::ForeignTypeBindings>,
}

impl<'a> From<&'a CheckedProgramData> for DescriptorInput<'a> {
    fn from(checked: &'a CheckedProgramData) -> Self {
        Self {
            hir: &checked.hir,
            sources: Some(&checked.sources),
            types: &checked.types,
            type_store: &checked.type_store,
            std_registry: &checked.std_registry,
            standard_library_mode: checked.compile_options.standard_library_mode,
            resolved_imports: &checked.resolved_imports,
            module_index: &checked.module_index,
            effect_registry: &checked.effect_registry,
            analysis: Some(&checked.effects),
            archived_effects: checked.archived_effects.as_deref(),
            archived_items: checked.archived_item_summaries.as_deref(),
            archived_callable_symbols: checked.archived_callable_symbols.as_deref(),
            foreign_type_bindings: Some(&checked.foreign_type_bindings),
        }
    }
}

impl<'a> DescriptorInput<'a> {
    pub(crate) fn without_effects(self) -> Self {
        Self {
            analysis: None,
            archived_effects: None,
            archived_items: None,
            ..self
        }
    }

    pub(crate) fn compiler_symbol_type(
        &self,
        symbol: &etas_hir::SymbolId,
    ) -> Option<&'a etas_types::SymbolTypeFact> {
        self.types
            .symbol_types
            .get(symbol)
            .or_else(|| self.archived_callable_symbols?.symbol(symbol))
    }

    pub(crate) fn effects(
        &self,
    ) -> Result<Option<&'a etas_effects::EffectFacts>, super::ProjectionError> {
        match self.archived_effects {
            Some(archive) => {
                Ok(Some(archive.get().map_err(|reason| {
                    super::ProjectionError::Invalid(reason.into())
                })?))
            }
            None => Ok(self.analysis),
        }
    }
    pub(super) fn item_summary(
        &self,
        item: etas_hir::HirItemId,
    ) -> Result<Option<&'a etas_effects::EffectSummary>, super::ProjectionError> {
        match self.archived_items {
            Some(rows) => Ok(rows
                .get()
                .map_err(|e| super::ProjectionError::Invalid(e.into()))?
                .get(&item)),
            None => Ok(self.effects()?.and_then(|e| e.item_effects.get(&item))),
        }
    }
}

impl std::ops::Deref for DescriptorInput<'_> {
    type Target = etas_hir::HirProgram;
    fn deref(&self) -> &Self::Target {
        self.hir
    }
}
