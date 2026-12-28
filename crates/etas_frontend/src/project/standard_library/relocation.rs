//! Request-local indexing for the two directions of SDK relocation.
//! A scope owns only row positions, never a checked body, witness or layout.
use etas_code::descriptor::GenericOwner;
use std::collections::HashMap;

pub(super) struct Scopes<'a, T> {
    rows: &'a [T],
    positions: HashMap<&'a GenericOwner, Vec<usize>>,
}

impl<'a, T> Scopes<'a, T> {
    pub fn new(rows: &'a [T], key: impl Fn(&T) -> &GenericOwner) -> Self {
        let mut positions = HashMap::<_, Vec<_>>::new();
        for (index, row) in rows.iter().enumerate() {
            positions.entry(key(row)).or_default().push(index);
        }
        Self { rows, positions }
    }

    /// Two sorted runs, merged in the original descriptor order. This keeps
    /// parameter shadowing and the first diagnostic identical to a full scan.
    pub fn for_callable(
        &self,
        scope: &GenericOwner,
        implementation: Option<&GenericOwner>,
    ) -> impl Iterator<Item = &'a T> + '_ {
        let mut own = self.positions.get(scope).into_iter().flatten().peekable();
        let mut outer = implementation
            .and_then(|id| self.positions.get(id))
            .into_iter()
            .flatten()
            .peekable();
        std::iter::from_fn(move || {
            let index = match (own.peek(), outer.peek()) {
                (Some(x), Some(y)) if x < y => own.next(),
                (_, Some(_)) => outer.next(),
                _ => own.next(),
            }?;
            Some(&self.rows[*index])
        })
    }
}

use super::{CheckedProgramData, instantiation};
use etas_utils::ProfileHandle;

/// Only a fully checked caller closure can supply the next forward wave.
/// All growth work is local to the current SDK/caller pair. In particular,
/// feedback is never carried over to another compilation or handler context.
pub(super) struct Worklist<'a> {
    profile: &'a ProfileHandle,
    pub next: Option<instantiation::PreparedInstantiations>,
    pub effect_image: Option<crate::CheckedProgram>,
    pub controls: super::requests::ControlRoots,
    rounds: usize,
    seen_sdk: std::collections::HashSet<etas_hir::HirItemId>,
}

impl<'a> Worklist<'a> {
    pub fn new(profile: &'a ProfileHandle) -> Self {
        Self {
            profile,
            next: None,
            effect_image: None,
            rounds: 0,
            controls: Default::default(),
            seen_sdk: Default::default(),
        }
    }

    pub fn forward(
        &mut self,
        caller: &mut CheckedProgramData,
    ) -> Result<instantiation::PreparedInstantiations, String> {
        self.rounds += 1;
        self.profile
            .counter("std.relocation.round", self.rounds as u64);
        if let Some(checked) = self.next.take() {
            // The reverse pass just closed this exact revision, including its
            // callbacks. Preserve canonical instance order and solved rows.
            self.profile
                .counter("std.relocation.reused_caller_plans", 1);
            return Ok(checked);
        }
        let prepared = instantiation::prepare(
            instantiation::PreparationInput {
                hir: &caller.hir,
                types: &etas_types::TypeOutput {
                    store: caller.type_store.clone(),
                    facts: caller.types.clone(),
                    diagnostics: vec![],
                },
                effects: caller.compiler_effects()?,
                limits: Default::default(),
                control: None,
            },
            caller.native_instantiations.instances(),
            None,
        )
        .map_err(|error| match error {
            instantiation::InstantiationError::Invalid(reason)
            | instantiation::InstantiationError::Source { reason, .. }
            | instantiation::InstantiationError::Resource { reason, .. } => reason,
            instantiation::InstantiationError::Interrupted(error) => error.reason,
        })?;
        crate::code::definition::DefinitionCatalogCache::install_materialized(
            caller,
            prepared.store.clone(),
            "invocation_types",
        );
        caller.native_instantiations = prepared.plan.clone();
        Ok(prepared)
    }

    pub fn record_sdk(&mut self, sdk: &CheckedProgramData) {
        if !self.profile.is_enabled() {
            return;
        }
        let instances = sdk.native_instantiations.instances();
        let owners = instances
            .iter()
            .map(|instance| instance.owner)
            .collect::<std::collections::HashSet<_>>();
        self.profile
            .counter("std.relocation.sdk_instances", instances.len() as u64);
        self.profile
            .counter("std.relocation.sdk_definitions", owners.len() as u64);
        let before = self.seen_sdk.len();
        self.seen_sdk.extend(owners);
        self.profile.counter(
            "std.relocation.new_sdk_definitions",
            (self.seen_sdk.len() - before) as u64,
        );
        self.profile.counter(
            "std.relocation.sdk_proofs",
            sdk.foreign_type_bindings.proof_count() as u64,
        );
    }

    pub fn feedback(
        &mut self,
        previous: &instantiation::PreparedInstantiations,
        checked: instantiation::PreparedInstantiations,
        same_declarations: bool,
    ) {
        // Same length alone cannot distinguish another binder, witness or row.
        // Requests have stable first-occurrence order. A different declaration
        // graph needs conservative relocation even when all call sites agree.
        let unchanged = same_declarations
            && checked.plan.instances() == previous.plan.instances()
            && checked.foreign_methods == previous.foreign_methods
            && checked.foreign_flows == previous.foreign_flows;
        if self.profile.is_enabled() {
            let prior = previous
                .plan
                .instances()
                .iter()
                .collect::<std::collections::HashSet<_>>();
            let delta = checked
                .plan
                .instances()
                .iter()
                .filter(|i| !prior.contains(i))
                .count();
            self.profile
                .counter("std.relocation.new_caller_instances", delta as u64);
            self.profile
                .counter("std.relocation.unchanged_demands", u64::from(unchanged));
        }
        if !unchanged {
            self.next = Some(checked);
        }
    }
}
