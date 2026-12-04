//! Function bodies have lowered execution contracts. Detailed solved summaries
//! are opened by the compiler when projecting or comparing source definitions.
use etas_effects::{EffectSummary, EffectUnit};
use etas_hir::HirItemId;
use std::{collections::HashMap, sync::OnceLock};

pub type ItemSummaries = HashMap<HirItemId, EffectSummary>;

#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub(crate) struct ArchivedItemSummaries {
    packed: Vec<u8>,
    #[serde(skip)]
    decoded: OnceLock<Result<ItemSummaries, &'static str>>,
}

impl ArchivedItemSummaries {
    pub(super) fn capture(
        program: &crate::CheckedProgramData,
        profile: &etas_utils::ProfileHandle,
    ) -> Option<std::sync::Arc<Self>> {
        if let Some(archive) = &program.archived_item_summaries {
            return Some(archive.clone());
        }
        let ordered = program
            .effects
            .item_effects
            .iter()
            .collect::<std::collections::BTreeMap<_, _>>();
        let raw = crate::library_hir::encode_prepared_value(&ordered).ok()?;
        Some(std::sync::Arc::new(Self {
            packed: super::entry::pack(&raw, "compiler_item_summaries", profile)?,
            decoded: OnceLock::new(),
        }))
    }
    fn decode(&self) -> Result<ItemSummaries, &'static str> {
        let raw =
            super::entry::unpack(&self.packed).ok_or("invalid compiler item summary section")?;
        crate::library_hir::decode_prepared_value(&raw)
            .map_err(|_| "invalid compiled item summaries")
    }

    pub(crate) fn get(&self) -> Result<&ItemSummaries, &'static str> {
        self.decoded
            .get_or_init(|| self.decode())
            .as_ref()
            .map_err(|e| *e)
    }
}
impl crate::CheckedProgramData {
    pub(super) fn restore_public_summaries(&mut self) -> Option<()> {
        if let Some(archive) = self.archived_item_summaries.take() {
            std::sync::Arc::make_mut(&mut self.effects).item_effects = archive.decode().ok()?;
        }
        Some(())
    }

    /// Solved source behavior for compiler and reflection queries.
    pub fn compiler_item_summaries(&self) -> Result<&ItemSummaries, &'static str> {
        match &self.archived_item_summaries {
            Some(archive) => archive.get(),
            None => Ok(&self.compiler_effects()?.item_effects),
        }
    }
    pub(crate) fn compiler_unit_summary(
        &self,
        unit: &EffectUnit,
    ) -> Result<Option<&EffectSummary>, &'static str> {
        if let Some(s) = self.compiler_effects()?.unit_effects.get(unit) {
            return Ok(Some(s));
        }
        match unit {
            EffectUnit::Item(item) => Ok(self.compiler_item_summaries()?.get(item)),
            _ => Ok(None),
        }
    }
}

impl etas_core::memory::RetainedSize for ArchivedItemSummaries {
    fn visit_retained<'a>(&'a self, visitor: &mut etas_core::memory::MemoryVisitor<'a>) {
        self.packed.visit_retained(visitor);
        if let Some(Ok(rows)) = self.decoded.get() {
            rows.visit_retained(visitor);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Frontend, ProjectInput, SourceInput};
    use std::sync::Arc;

    #[test]
    fn entry_abi_works_with_an_unopened_compiler_section() {
        let input = ProjectInput::single_source(SourceInput::anonymous(
            "module app.main; flow main(args: Array<string>) -> i32 ![] { return 0; }",
        ));
        let output = Frontend.check_project(input);
        assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
        let mut checked = output.checked.unwrap();
        let entry = checked.entry.unwrap();
        let archive = ArchivedItemSummaries::capture(&checked, &Default::default()).unwrap();
        let program = Arc::make_mut(&mut checked);
        program.archived_item_summaries = Some(archive.clone());
        let original = std::mem::take(&mut Arc::make_mut(&mut program.effects).item_effects);
        assert!(original.contains_key(&entry));
        assert!(program.entry_accepts_string_array(entry));
        assert!(!program.entry_uses_console(entry));
        assert!(program.entry_trace_clauses(entry).is_empty());
        assert!(archive.decoded.get().is_none());
        assert_eq!(program.compiler_item_summaries().unwrap(), &original);
    }
}
