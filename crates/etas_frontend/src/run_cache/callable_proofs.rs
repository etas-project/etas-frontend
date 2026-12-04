//! Compiler evidence for projecting or recompiling captured callables. Executable
//! closures use their HIR and capture slots. Only compiler queries open this section.
use etas_effects::facts::{
    CallableEnvironment, CallableEnvironmentId, CapturedCallableAnalysis, CapturedCallableId,
};
use std::{collections::BTreeMap, sync::OnceLock};

type Environments = BTreeMap<CallableEnvironmentId, CallableEnvironment>;
type References =
    BTreeMap<etas_effects::CallableReturnReference, etas_effects::facts::CallableReferenceAnalysis>;
type Metadata =
    BTreeMap<etas_effects::MetadataCallableSource, etas_effects::facts::MetadataCallableAnalysis>;
const WITH_REFERENCES: &[u8] = b"ETASCP02";
type Captures = BTreeMap<CapturedCallableId, CapturedCallableAnalysis>;

#[derive(Debug, serde::Serialize, serde::Deserialize, etas_core::RetainedSize)]
struct ClosureProofs {
    environments: Environments,
    captures: Captures,
}

#[derive(Debug, serde::Serialize, serde::Deserialize, etas_core::RetainedSize)]
struct ReferenceProofs {
    references: References,
    metadata: Metadata,
}

#[derive(Debug, etas_core::RetainedSize)]
struct Proofs {
    closures: ClosureProofs,
    references: Option<ReferenceProofs>,
}

pub(crate) struct CallableProofs<'a> {
    pub environments: &'a Environments,
    pub captures: &'a Captures,
    pub references: &'a References,
    pub metadata: &'a Metadata,
}

#[derive(Debug)]
pub(crate) struct ArchivedCallableProofs {
    packed: Box<[u8]>,
    decoded: OnceLock<Result<Proofs, &'static str>>,
}

impl ArchivedCallableProofs {
    pub(super) fn section(&self) -> &[u8] {
        &self.packed
    }
    pub(super) fn from_section(bytes: &[u8]) -> Option<std::sync::Arc<Self>> {
        (!bytes.is_empty()).then(|| {
            std::sync::Arc::new(Self {
                packed: bytes.into(),
                decoded: OnceLock::new(),
            })
        })
    }

    pub(super) fn capture(
        program: &crate::CheckedProgramData,
        effects: &mut etas_effects::EffectFacts,
        profile: &etas_utils::ProfileHandle,
    ) -> Option<Vec<u8>> {
        if let Some(archive) = &program.archived_callable_proofs {
            return Some(archive.packed.to_vec());
        }
        let closures = ClosureProofs {
            environments: std::mem::take(&mut effects.callable_environments),
            captures: std::mem::take(&mut effects.captured_callables),
        };
        let references = ReferenceProofs {
            references: std::mem::take(&mut effects.callable_references),
            metadata: std::mem::take(&mut effects.metadata_callables),
        };
        if closures.environments.is_empty()
            && closures.captures.is_empty()
            && references.references.is_empty()
            && references.metadata.is_empty()
        {
            return Some(Vec::new());
        }
        let bytes = crate::library_hir::encode_prepared_value(&(closures, references)).ok()?;
        let mut section = WITH_REFERENCES.to_vec();
        section.extend(super::entry::pack(
            &bytes,
            "compiler_callable_proofs",
            profile,
        )?);
        Some(section)
    }
}

impl crate::CheckedProgramData {
    pub(crate) fn compiler_callable_proofs(&self) -> Result<CallableProofs<'_>, &'static str> {
        if let Some(archive) = &self.archived_callable_proofs {
            let proofs = archive
                .decoded
                .get_or_init(|| {
                    let read = |packed| {
                        super::entry::unpack(packed)
                            .ok_or("invalid archived callable proof section")
                    };
                    if let Some(packed) = archive.packed.strip_prefix(WITH_REFERENCES) {
                        let (closures, references) =
                            crate::library_hir::decode_prepared_value(&read(packed)?)
                                .map_err(|_| "invalid archived callable proofs")?;
                        Ok(Proofs {
                            closures,
                            references: Some(references),
                        })
                    } else {
                        let closures =
                            crate::library_hir::decode_prepared_value(&read(&archive.packed)?)
                                .map_err(|_| "invalid archived closure proofs")?;
                        Ok(Proofs {
                            closures,
                            references: None,
                        })
                    }
                })
                .as_ref()
                .map_err(|e| *e)?;
            let (references, metadata) = match &proofs.references {
                Some(saved) => (&saved.references, &saved.metadata),
                None => {
                    let facts = self.compiler_effects()?;
                    (&facts.callable_references, &facts.metadata_callables)
                }
            };
            return Ok(CallableProofs {
                environments: &proofs.closures.environments,
                captures: &proofs.closures.captures,
                references,
                metadata,
            });
        }
        let facts = self.compiler_effects()?;
        Ok(CallableProofs {
            environments: &facts.callable_environments,
            captures: &facts.captured_callables,
            references: &facts.callable_references,
            metadata: &facts.metadata_callables,
        })
    }
}

impl etas_core::memory::RetainedSize for ArchivedCallableProofs {
    fn visit_retained<'a>(&'a self, visitor: &mut etas_core::memory::MemoryVisitor<'a>) {
        self.packed.visit_retained(visitor);
        if let Some(Ok(proofs)) = self.decoded.get() {
            proofs.visit_retained(visitor);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Frontend, ProjectInput, SourceInput};

    #[test]
    fn archived_closure_proofs_open_only_for_compiler_queries() {
        let input = ProjectInput::single_source(SourceInput::anonymous(
            "module app.main; alias Callback = () -> i32 ![];
             flow bind(callback: Callback) -> Callback { return () => callback(); }
             flow one() -> i32 { return 1; }
             flow main() -> i32 { let f = bind(one); return f(); }",
        ));
        let output = Frontend.check_project(input);
        assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
        let mut checked = output.checked.unwrap();
        let expected = checked.effects.for_execution();
        assert!(!expected.callable_environments.is_empty());
        assert!(!expected.captured_callables.is_empty());
        let mut hot = expected.clone();
        let bytes =
            ArchivedCallableProofs::capture(&checked, &mut hot, &Default::default()).unwrap();
        let archive = ArchivedCallableProofs::from_section(&bytes).unwrap();
        let program = std::sync::Arc::make_mut(&mut checked);
        program.archived_callable_proofs = Some(archive.clone());
        program.effects = std::sync::Arc::new(hot);
        assert!(
            program.effects.callable_environments.is_empty()
                && program.effects.captured_callables.is_empty()
        );
        assert!(
            program.effects.callable_references.is_empty()
                && program.effects.metadata_callables.is_empty()
        );
        assert!(archive.decoded.get().is_none());
        let proofs = program.compiler_callable_proofs().unwrap();
        assert_eq!(proofs.environments, &expected.callable_environments);
        assert_eq!(proofs.captures, &expected.captured_callables);
        assert_eq!(proofs.references, &expected.callable_references);
        assert_eq!(proofs.metadata, &expected.metadata_callables);
    }
}
