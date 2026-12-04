//! Compiler evidence for projecting or recompiling captured callables. Executable
//! closures use their HIR and capture slots. Only compiler queries open this section.
use etas_effects::facts::{
    CallableEnvironment, CallableEnvironmentId, CapturedCallableAnalysis, CapturedCallableId,
};
use std::{collections::BTreeMap, sync::OnceLock};

type Environments = BTreeMap<CallableEnvironmentId, CallableEnvironment>;
type Captures = BTreeMap<CapturedCallableId, CapturedCallableAnalysis>;

#[derive(Debug, serde::Serialize, serde::Deserialize, etas_core::RetainedSize)]
struct Proofs {
    environments: Environments,
    captures: Captures,
}

pub(crate) struct CallableProofs<'a> {
    pub environments: &'a Environments,
    pub captures: &'a Captures,
}

#[derive(Debug)]
pub(crate) struct ArchivedCallableProofs {
    packed: Box<[u8]>,
    decoded: OnceLock<Result<Proofs, &'static str>>,
}

impl ArchivedCallableProofs {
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
        let proofs = Proofs {
            environments: std::mem::take(&mut effects.callable_environments),
            captures: std::mem::take(&mut effects.captured_callables),
        };
        if proofs.environments.is_empty() && proofs.captures.is_empty() {
            return Some(Vec::new());
        }
        let bytes = crate::library_hir::encode_prepared_value(&proofs).ok()?;
        super::entry::pack(&bytes, "compiler_callable_proofs", profile)
    }
}

impl crate::CheckedProgramData {
    pub(crate) fn compiler_callable_proofs(&self) -> Result<CallableProofs<'_>, &'static str> {
        if let Some(archive) = &self.archived_callable_proofs {
            let proofs = archive
                .decoded
                .get_or_init(|| {
                    let raw = super::entry::unpack(&archive.packed)
                        .ok_or("invalid archived callable proof section")?;
                    crate::library_hir::decode_prepared_value(&raw)
                        .map_err(|_| "invalid archived callable proofs")
                })
                .as_ref()
                .map_err(|e| *e)?;
            return Ok(CallableProofs {
                environments: &proofs.environments,
                captures: &proofs.captures,
            });
        }
        Ok(CallableProofs {
            environments: &self.effects.callable_environments,
            captures: &self.effects.captured_callables,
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
        assert!(archive.decoded.get().is_none());
        let proofs = program.compiler_callable_proofs().unwrap();
        assert_eq!(proofs.environments, &expected.callable_environments);
        assert_eq!(proofs.captures, &expected.captured_callables);
    }
}
