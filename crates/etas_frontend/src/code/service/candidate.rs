use std::sync::Arc;

use etas_code::{CodeFingerprint, DefinitionKey, RevisionInfo};
use etas_hir::HirItemId;

use crate::{CheckedProgram, code::definition::FrozenDefinitionEnvironment};

/// Native compiler evidence, not a serialized artifact or an execution grant.
/// Its fields and constructor are inaccessible to external callers. Only the
/// candidate emit pass constructs this after all required artifacts are valid.
#[derive(Clone, etas_core::RetainedSize)]
pub struct CheckedCandidate {
    pub(crate) descriptors: Arc<crate::code::definition::DefinitionCatalog>,
    pub(crate) descriptor_limits: etas_code::descriptor::DescriptorLimits,
    pub(crate) program: CheckedProgram,
    pub(crate) frozen_application_program: CheckedProgram,
    pub(crate) frozen: Arc<FrozenDefinitionEnvironment>,
    pub(crate) revision: RevisionInfo,
    pub(crate) snapshot: CodeFingerprint,
    pub(crate) entry: HirItemId,
    pub(crate) external_restoration:
        Option<Arc<crate::code::definition::ExternalRestorationReceipt>>,
    /// The candidate's residual plans bound to its frozen-contract revision.
    pub(crate) residual_binding: Option<crate::residual::CheckedResidualBinding>,
}

#[derive(serde::Serialize, serde::Deserialize)]
pub(crate) struct CandidateCompilerImage {
    descriptors: crate::run_cache::compiler::CatalogImage,
    limits: etas_code::descriptor::DescriptorLimits,
    program: usize,
    application_program: usize,
    frozen: usize,
    revision: RevisionInfo,
    snapshot: CodeFingerprint,
    entry: HirItemId,
    external_restoration: Option<crate::code::definition::RestorationReceiptImage>,
    residual_revisions: Option<std::collections::BTreeMap<HirItemId, RevisionInfo>>,
}
impl CheckedCandidate {
    pub(crate) fn compiler_image(
        &self,
        writer: &mut crate::run_cache::compiler::CompilerContextWriter,
    ) -> Result<CandidateCompilerImage, String> {
        let origins = self
            .frozen
            .origins_for(&self.frozen_application_program)
            .map_err(|error| error.to_string())?;
        writer.register_origins(&self.frozen_application_program, &origins);
        Ok(CandidateCompilerImage {
            descriptors: writer.catalog(&self.descriptors)?,
            limits: self.descriptor_limits,
            program: writer.program(&self.program)?,
            application_program: writer.program(&self.frozen_application_program)?,
            frozen: writer.environment(&self.frozen)?,
            revision: self.revision.clone(),
            snapshot: self.snapshot,
            entry: self.entry,
            external_restoration: self
                .external_restoration
                .as_ref()
                .map(|receipt| receipt.compiler_image(writer))
                .transpose()?,
            residual_revisions: self
                .residual_binding
                .as_ref()
                .map(|binding| binding.compiler_revisions().clone()),
        })
    }
}
impl CandidateCompilerImage {
    pub(crate) fn restore(
        self,
        reader: &mut crate::run_cache::compiler::CompilerContextReader,
    ) -> Result<CheckedCandidate, String> {
        let program = reader.program(self.program)?;
        let residual_binding = self
            .residual_revisions
            .map(|revisions| {
                program
                    .residual_plans()
                    .bind_revisions(revisions)
                    .map_err(|error| format!("{error:?}"))
            })
            .transpose()?;
        Ok(CheckedCandidate {
            descriptors: reader.catalog(self.descriptors)?,
            descriptor_limits: self.limits,
            program,
            frozen_application_program: reader.program(self.application_program)?,
            frozen: reader.environment(self.frozen)?,
            revision: self.revision,
            snapshot: self.snapshot,
            entry: self.entry,
            external_restoration: self
                .external_restoration
                .map(|receipt| receipt.restore(reader).map(Arc::new))
                .transpose()?,
            residual_binding,
        })
    }
}

pub(crate) enum CandidateEmission {
    Rejected,
    Ready(Box<CheckedCandidate>),
}

impl CheckedCandidate {
    pub fn matches_external_definition(
        &self,
        store: &crate::code::definition::NativeDefinitionStore,
        definition: &etas_code::definition::DefinitionRef,
    ) -> bool {
        self.external_restoration.as_ref().is_some_and(|receipt| {
            store.matches_external_restoration(definition, receipt, &self.frozen)
        })
    }
    pub fn program(&self) -> &CheckedProgram {
        &self.program
    }
    /// Binding of the program's residual plans to this candidate's revision;
    /// `None` exactly when the program requires no residual plans.
    pub fn residual_binding(&self) -> Option<&crate::residual::CheckedResidualBinding> {
        self.residual_binding.as_ref()
    }
    pub(crate) fn frozen_application_program(&self) -> &CheckedProgram {
        &self.frozen_application_program
    }
    pub fn frozen(&self) -> &Arc<FrozenDefinitionEnvironment> {
        &self.frozen
    }
    pub fn identity(&self) -> &DefinitionKey {
        self.frozen.identity()
    }
    pub fn revision(&self) -> &RevisionInfo {
        &self.revision
    }
    pub fn snapshot_fingerprint(&self) -> CodeFingerprint {
        self.snapshot
    }
    pub fn entry(&self) -> HirItemId {
        self.entry
    }

    pub fn definition_catalog(
        &self,
        limits: etas_code::descriptor::DescriptorLimits,
    ) -> Result<
        Arc<crate::code::definition::DefinitionCatalog>,
        crate::code::descriptor::ProjectionError,
    > {
        if limits == self.descriptor_limits {
            return Ok(self.descriptors.clone());
        }
        let origins = self.frozen.origins_for(&self.program)?;
        crate::code::definition::DefinitionCatalog::build(self.program.clone(), &origins, limits)
            .map(Arc::new)
    }

    pub fn revision_catalogs(
        &self,
        limits: etas_code::descriptor::DescriptorLimits,
    ) -> Result<
        (
            Arc<crate::code::definition::DefinitionCatalog>,
            Arc<crate::code::definition::DefinitionCatalog>,
        ),
        crate::code::descriptor::ProjectionError,
    > {
        use crate::code::definition::DefinitionCatalog;
        let original = self.frozen.checked();
        let original_origins = self.frozen.origins_for(original)?;
        Ok((
            Arc::new(DefinitionCatalog::build(
                original.clone(),
                &original_origins,
                limits,
            )?),
            self.definition_catalog(limits)?,
        ))
    }
}

/// Runs on the engine's owning executor. Publication prepares an immutable
/// implementation; it must not evaluate it or replace a caller's binding.
pub trait CandidatePublisher {
    type Artifact;
    type Error;
    fn publish(&mut self, candidate: CheckedCandidate) -> Result<Self::Artifact, Self::Error>;
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CandidateResolutionError {
    UnownedReference,
    Unavailable(String),
}

impl std::fmt::Display for CandidateResolutionError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "native checked candidate resolution failed: {self:?}")
    }
}
impl std::error::Error for CandidateResolutionError {}

/// Native composition port. A portable fingerprint is not evidence that the
/// service owns a candidate; the resolver must validate the actual lease.
pub trait CheckedCandidateResolver: Send + Sync {
    /// Register a native reflection context for the request's exact lease.
    /// This supplies compiler data, never authority to perform Code actions.
    fn register_definition_context(
        &self,
        _definitions: Arc<crate::code::definition::NativeDefinitionStore>,
        _reference: &etas_code::definition::DefinitionRef,
    ) -> Result<(), CandidateResolutionError> {
        Ok(())
    }

    fn resolve_checked_candidate(
        &self,
        reference: &etas_code::artifact::CheckedCodeRef,
    ) -> Result<CheckedCandidate, CandidateResolutionError>;
}
