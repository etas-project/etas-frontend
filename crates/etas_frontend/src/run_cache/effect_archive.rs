//! Separate compiler-service input. A prepared entry carries executable action ABI,
//! handler sites and callable contracts in its interpreter layouts.
use crate::{CheckedProgram, CheckedProgramData};
use etas_effects::EffectFacts;
use etas_utils::ProfileHandle;
use std::{
    collections::HashMap,
    sync::{Arc, OnceLock},
};

pub(super) const MAGIC: &[u8] = b"ETASEFX1";

#[derive(Debug)]
pub(crate) struct ArchivedEffects {
    packed: Box<[u8]>,
    decoded: OnceLock<Result<Arc<EffectFacts>, &'static str>>,
    profile: ProfileHandle,
    external_implementations: bool,
}

impl ArchivedEffects {
    pub(super) fn capture(p: &CheckedProgram, profile: &ProfileHandle) -> Option<Vec<u8>> {
        if let Some(archive) = &p.archived_effects {
            let closures = p
                .archived_callable_proofs
                .as_ref()
                .map_or(&[][..], |p| p.section());
            return Self::encode(closures, archive.external_implementations, &archive.packed);
        }
        let source = &p.effects;
        // The checked graph and its callable contracts are already solved.
        // Execution reachability consults an expression trace for a deferred
        // spec method. SDK linking reads the request types at library calls.
        let mut effects = source.for_execution();
        effects.stmt_effects = HashMap::new();
        effects.expr_effects.retain(|site, summary| {
            let library_requests = p.types.library_flow_calls.contains_key(site)
                && matches!(&summary.handler_requests,
                    etas_effects::RequestInstantiationSummary::Available { actions, .. } if !actions.is_empty());
            library_requests || (p.types.checked_method_calls.get(site).is_some_and(|method|
                matches!(method.target, etas_types::method::MethodTarget::BoundSpec { .. }
                                      | etas_types::method::MethodTarget::External { .. }))
                && !source.contract_method_calls.contains_key(site)
                && crate::project::trace_defers_method(*site, summary))
        });
        effects.expr_effects.shrink_to_fit();
        profile.counter(
            "run.image.omitted_item_unit_summaries",
            (source.unit_effects.len() - effects.unit_effects.len()) as u64,
        );
        profile.counter(
            "run.image.omitted_symbol_summaries",
            source.symbol_effects.len() as u64,
        );
        profile.counter(
            "run.image.omitted_call_input_sites",
            source.source_call_arguments.len() as u64,
        );
        profile.counter(
            "run.image.omitted_stmt_summaries",
            source.stmt_effects.len() as u64,
        );
        profile.counter(
            "run.image.omitted_expr_summaries",
            (source.expr_effects.len() - effects.expr_effects.len()) as u64,
        );
        effects.item_effects = HashMap::new();
        let closures = super::ArchivedCallableProofs::capture(p, &mut effects, profile)?;
        let raw = crate::library_hir::encode_prepared_value(&effects).ok()?;
        let packed = super::entry::pack(&raw, "compiler_effects", profile)?;
        Self::encode(
            &closures,
            p.has_external_callable_implementations(),
            &packed,
        )
    }

    fn encode(closures: &[u8], external_implementations: bool, analysis: &[u8]) -> Option<Vec<u8>> {
        let mut section = MAGIC.to_vec();
        bincode::serde::encode_into_std_write(
            (closures, external_implementations, analysis),
            &mut section,
            bincode::config::standard(),
        )
        .ok()?;
        Some(section)
    }

    pub(super) fn attach(
        program: &mut CheckedProgramData,
        section: &[u8],
        profile: &ProfileHandle,
    ) -> Option<()> {
        let closures = if let Some(data) = section.strip_prefix(MAGIC) {
            let ((closures, external_implementations, packed), used): (
                (&[u8], bool, &[u8]),
                usize,
            ) = bincode::serde::borrow_decode_from_slice(data, bincode::config::standard()).ok()?;
            if used != data.len() || packed.is_empty() {
                return None;
            }
            program.archived_effects = Some(Arc::new(Self {
                packed: packed.into(),
                external_implementations,
                profile: profile.clone(),
                decoded: OnceLock::new(),
            }));
            closures
        } else {
            section
        };
        program.archived_callable_proofs = super::ArchivedCallableProofs::from_section(closures);
        Some(())
    }

    pub(crate) fn get(&self) -> Result<&Arc<EffectFacts>, &'static str> {
        self.decoded
            .get_or_init(|| {
                let _span = self
                    .profile
                    .span("compiler.open_archived_effects", "frontend");
                self.profile.counter("compiler.open_archived_effects", 1);
                let bytes = super::entry::unpack(&self.packed)
                    .ok_or("invalid archived compiler effects")?;
                crate::library_hir::decode_prepared_value(&bytes)
                    .map(Arc::new)
                    .map_err(|_| "invalid checked compiler effects")
            })
            .as_ref()
            .map_err(|e| *e)
    }
}

impl CheckedProgramData {
    pub(crate) fn has_external_callable_implementations(&self) -> bool {
        match &self.archived_effects {
            Some(archive) => archive.external_implementations,
            None => self
                .effects
                .metadata_callable_graphs
                .values()
                .any(|g| g.implementation.is_some()),
        }
    }

    /// Detailed analysis for compiler, reflection and plan construction. Prepared execution
    /// reads its action and callable contracts directly from the lowered layouts.
    pub fn compiler_effects(&self) -> Result<&Arc<EffectFacts>, &'static str> {
        match &self.archived_effects {
            Some(archive) => archive.get(),
            None => Ok(&self.effects),
        }
    }
    /// Retained storage for resident and archived effect analysis, including compiler queries
    /// that have materialized archived data in this process.
    pub fn effect_analysis_memory(&self) -> etas_core::memory::MemoryFootprint {
        let mut visitor = etas_core::memory::MemoryVisitor::default();
        visitor.enqueue(&self.effects);
        visitor.enqueue(&self.archived_effects);
        visitor.enqueue(&self.archived_item_summaries);
        visitor.enqueue(&self.archived_callable_proofs);
        visitor.finish()
    }

    pub(super) fn restore_public_effects(&mut self) -> Option<()> {
        if let Some(archive) = self.archived_effects.take() {
            self.effects = archive.get().ok()?.clone();
        }
        self.restore_public_summaries()
    }
}

impl etas_core::memory::RetainedSize for ArchivedEffects {
    fn visit_retained<'a>(&'a self, visitor: &mut etas_core::memory::MemoryVisitor<'a>) {
        self.packed.visit_retained(visitor);
        if let Some(Ok(facts)) = self.decoded.get() {
            visitor.visit_shared_arc(facts);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Frontend, ProjectInput, SourceInput};

    #[test]
    fn prepared_entry_abi_does_not_open_compiler_effects() {
        let input = ProjectInput::single_source(SourceInput::anonymous(
            "module app.main; effect Gate { action tick() -> unit; } flow main(args: Array<string>) -> i32 ![Gate::tick] { perform Gate::tick(); return 1; }",
        ));
        let output = Frontend.check_project(input);
        assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
        let mut checked = output.checked.unwrap();
        let entry = checked.entry.unwrap();
        let profile = ProfileHandle::default();
        let section = ArchivedEffects::capture(&checked, &profile).unwrap();
        let original = std::mem::take(&mut Arc::make_mut(&mut checked).effects);
        let actions = &original.performed_actions;
        assert!(!actions.is_empty());
        ArchivedEffects::attach(Arc::make_mut(&mut checked), &section, &profile).unwrap();
        assert!(checked.entry_accepts_string_array(entry));
        assert!(
            checked
                .archived_effects
                .as_ref()
                .unwrap()
                .decoded
                .get()
                .is_none()
        );
        assert_eq!(
            &checked.compiler_effects().unwrap().performed_actions,
            actions
        );
    }
}
