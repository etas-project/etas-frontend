//! Ordered commit of deltas against one immutable signature base. A builder
//! lives for one reachability round. Layouts are checked at its barrier,
//! before any newly inferred facts become visible to reachability analysis.
use std::{borrow::Cow, sync::Arc};

use crate::{BodyTypeOutput, SignatureEnvironment, TypeFacts, TypeInterner, TypeOutput, TypeStore};

pub struct BodyCommit {
    facts: Arc<TypeFacts>,
    types: TypeInterner,
    diagnostics: Vec<etas_core::Diagnostic>,
    retain_dependencies: bool,
}

impl BodyCommit {
    pub fn start(base: &SignatureEnvironment) -> Self {
        Self {
            facts: base.facts.clone(),
            types: TypeInterner::from_store(TypeStore::with_base(base.types.clone())),
            diagnostics: base.diagnostics.to_vec(),
            retain_dependencies: true,
        }
    }

    pub fn resume(base: &SignatureEnvironment, previous: TypeOutput) -> Result<Self, String> {
        if !previous
            .store
            .base()
            .is_some_and(|owner| owner.ptr_eq(&base.types))
        {
            return Err("type facts belong to a different signature type base".into());
        }
        Ok(Self {
            facts: previous.facts,
            types: TypeInterner::from_store(Arc::unwrap_or_clone(previous.store)),
            diagnostics: previous.diagnostics,
            retain_dependencies: true,
        })
    }

    /// The one-shot application cache captures these summaries with local
    /// IDs. SDK packaging and full checking still require the merged columns.
    pub fn retire_body_dependencies(&mut self) {
        self.retain_dependencies = false;
    }

    /// Published snapshots remain independently readable. A one-shot body
    /// hands its column storage directly to the remapper.
    pub fn consume(
        &mut self,
        base: &SignatureEnvironment,
        body: Arc<BodyTypeOutput>,
    ) -> Result<(), String> {
        match Arc::try_unwrap(body) {
            Ok(body) => self.append(base, Cow::Owned(body)),
            Err(shared) => self.append(base, Cow::Borrowed(&shared)),
        }
    }

    pub(super) fn append(
        &mut self,
        base: &SignatureEnvironment,
        body: Cow<'_, BodyTypeOutput>,
    ) -> Result<(), String> {
        if !self
            .types
            .store()
            .base()
            .is_some_and(|owner| owner.ptr_eq(&base.types))
        {
            return Err("type facts belong to a different signature type base".into());
        }
        self.diagnostics.extend(body.diagnostics.iter().cloned());
        let mut facts = super::remap::remap_body_delta(body, base, &mut self.types)?;
        if !self.retain_dependencies {
            // Remap first so all references still receive validation.
            facts.body_spec_dependencies = Default::default();
            facts.body_type_dependencies = Default::default();
        }
        super::merge::merge_facts(Arc::make_mut(&mut self.facts), facts)
    }

    pub fn finish(mut self) -> Result<TypeOutput, String> {
        super::runtime_layouts::materialize(&self.facts, &mut self.types)
            .map_err(|error| error.to_string())?;
        Ok(TypeOutput {
            facts: self.facts,
            store: Arc::new(self.types.into_store()),
            diagnostics: self.diagnostics,
        })
    }
}
