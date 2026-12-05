//! Native compiler-service snapshots, separate from executable ownership.
use super::*;
use crate::run_cache::compiler::{
    CatalogImage, CompilerContextReader, CompilerContextWriter, CompilerGraphImage,
};
use etas_code::{
    definition::{BaseRevisionInput, FrozenDefinition, FrozenDefinitionInput},
    descriptor::{DescriptorGraph, DescriptorGraphInput, TypeInfoRef},
};
use serde::{Deserialize, Serialize};

#[derive(Serialize, Deserialize)]
pub(crate) struct DefinitionBaseImage {
    identity: etas_code::DefinitionKey,
    graph: DescriptorGraphInput,
    signature: Option<TypeInfoRef>,
    callable: Option<CallableId>,
    environment: CodeFingerprint,
    contract_fingerprint: CodeFingerprint,
    contract: super::super::contract::FrozenContractImage,
    compilation: CodeFingerprint,
}
impl DefinitionBaseImage {
    pub(crate) fn capture(
        base: &FrozenDefinition<FrozenDefinitionContract>,
        writer: &mut CompilerContextWriter,
    ) -> Result<Self, String> {
        Ok(Self {
            identity: base.identity().clone(),
            graph: base.descriptors().data().clone(),
            signature: base.signature_type(),
            callable: base.default_callable().cloned(),
            environment: base.environment(),
            contract_fingerprint: base.contract_fingerprint(),
            contract: base.contract().compiler_image(writer)?,
            compilation: base.compilation_fingerprint(),
        })
    }
    pub(crate) fn restore(
        self,
        reader: &mut CompilerContextReader,
    ) -> Result<Arc<FrozenDefinition<FrozenDefinitionContract>>, String> {
        FrozenDefinition::new(FrozenDefinitionInput {
            identity: self.identity,
            descriptors: DescriptorGraph::new(self.graph, Default::default())
                .map_err(|error| error.to_string())?,
            default_entry: self.signature,
            default_callable: self.callable,
            environment: self.environment,
            contract_fingerprint: self.contract_fingerprint,
            contract: self.contract.restore(reader)?,
            compilation: self.compilation,
        })
        .map_err(|error| error.to_string())
    }
}
#[derive(Serialize, Deserialize)]
pub(crate) struct RestorationReceiptImage {
    base: usize,
    environment: usize,
}
impl ExternalRestorationReceipt {
    pub(crate) fn compiler_image(
        &self,
        writer: &mut CompilerContextWriter,
    ) -> Result<RestorationReceiptImage, String> {
        Ok(RestorationReceiptImage {
            base: writer.definition_base(&self.metadata_base)?,
            environment: writer.environment(&self.native_environment)?,
        })
    }
}
impl RestorationReceiptImage {
    pub(crate) fn restore(
        self,
        reader: &mut CompilerContextReader,
    ) -> Result<ExternalRestorationReceipt, String> {
        Ok(ExternalRestorationReceipt {
            metadata_base: reader.definition_base(self.base)?,
            native_environment: reader.environment(self.environment)?,
        })
    }
}
#[derive(Serialize, Deserialize)]
enum EnvironmentImage {
    Native(usize),
    Metadata(Arc<etas_code::report::DependencyInfo>),
}
#[derive(Serialize, Deserialize)]
pub(crate) struct NativeDefinitionImage {
    base: usize,
    environment: EnvironmentImage,
    body: Option<crate::code::service::NativeSyntaxImage>,
    revision: etas_code::RevisionInfo,
    summaries: Option<Arc<CallableAnalysisInfo>>,
    auxiliary: DefinitionAnalysisState<BTreeMap<CallableId, CallableAnalysisInfo>>,
    method_snapshots: BTreeMap<CallableId, Arc<etas_code::descriptor::DefinitionSnapshotInfo>>,
    configuration: CodeFingerprint,
    graph: DescriptorGraphInput,
    body_access: bool,
    access: Option<etas_hir::HirModuleId>,
    provenance: DefinitionProvenance,
    implementation: Option<Box<crate::code::service::candidate::CandidateCompilerImage>>,
    external_application: Option<(
        super::external_application::ExternalApplicationImage,
        CatalogImage,
    )>,
    external_restoration: Option<RestorationReceiptImage>,
}
impl NativeDefinitionImage {
    fn capture(
        store: &NativeDefinitionStore,
        reference: &etas_code::definition::DefinitionRef,
        writer: &mut CompilerContextWriter,
    ) -> Result<Self, String> {
        let view = store
            .resolve(reference)
            .map_err(|error| error.to_string())?;
        let native = &view.0;
        Ok(Self {
            base: writer.definition_base(&native.data.shared_base())?,
            environment: match &native.environment {
                DefinitionEnvironment::Native(environment) => {
                    EnvironmentImage::Native(writer.environment(environment)?)
                }
                DefinitionEnvironment::Metadata(dependencies) => {
                    EnvironmentImage::Metadata(dependencies.clone())
                }
            },
            body: native
                .data
                .body()
                .map(|body| {
                    store
                        .syntax
                        .archive_body(body)
                        .map_err(|error| error.to_string())
                })
                .transpose()?,
            revision: native.data.revision().clone(),
            summaries: native.data.current_analysis().ok().cloned().map(Arc::new),
            auxiliary: native.auxiliary.clone(),
            method_snapshots: native.method_snapshots.clone(),
            configuration: native.analysis_configuration,
            graph: native.analysis_graph.data().clone(),
            body_access: native.reflection_body_access,
            access: native.reflection_access,
            provenance: native.provenance,
            implementation: native
                .implementation
                .as_ref()
                .map(|candidate| candidate.compiler_image(writer).map(Box::new))
                .transpose()?,
            external_application: native
                .external_application
                .as_ref()
                .map(|external| {
                    Ok::<_, String>((
                        external.application.compiler_image(writer)?,
                        writer.catalog(&external.catalog)?,
                    ))
                })
                .transpose()?,
            external_restoration: native
                .external_restoration
                .as_ref()
                .map(|receipt| receipt.compiler_image(writer))
                .transpose()?,
        })
    }
    fn restore(
        self,
        store: &NativeDefinitionStore,
        reader: &mut CompilerContextReader,
    ) -> Result<etas_code::definition::DefinitionRef, String> {
        let base = reader.definition_base(self.base)?;
        let body = self
            .body
            .map(|body| {
                store
                    .syntax
                    .restore_body_image(body)
                    .map_err(|error| error.to_string())
            })
            .transpose()?;
        let data = DefinitionSnapshot::from_base(
            base,
            BaseRevisionInput {
                body,
                content: self.revision.inputs().content,
                parent: self.revision.inputs().parent,
                analysis_configuration: self.configuration,
                summaries: self.summaries,
            },
        )
        .map_err(|error| error.to_string())?;
        if data.revision() != &self.revision {
            return Err("compiler definition snapshot has a different revision".into());
        }
        let environment = match self.environment {
            EnvironmentImage::Native(environment) => {
                DefinitionEnvironment::Native(reader.environment(environment)?)
            }
            EnvironmentImage::Metadata(dependencies) => {
                DefinitionEnvironment::Metadata(dependencies)
            }
        };
        let implementation = self
            .implementation
            .map(|candidate| candidate.restore(reader).map(Arc::new))
            .transpose()?;
        let external_application = self
            .external_application
            .map(|(application, catalog)| {
                Ok::<_, String>(Arc::new(ExternalApplicationEvidence {
                    application: application.restore(reader)?,
                    catalog: reader.catalog(catalog)?,
                }))
            })
            .transpose()?;
        let external_restoration = self
            .external_restoration
            .map(|receipt| receipt.restore(reader).map(Arc::new))
            .transpose()?;
        store
            .publish(NativeDefinition {
                data,
                environment,
                auxiliary: self.auxiliary,
                method_snapshots: self.method_snapshots,
                analysis_configuration: self.configuration,
                analysis_graph: DescriptorGraph::new(self.graph, Default::default())
                    .map_err(|error| error.to_string())?,
                reflection_body_access: self.body_access,
                reflection_access: self.access,
                provenance: self.provenance,
                implementation,
                external_application,
                external_restoration,
            })
            .map_err(|error| error.to_string())
    }
}

#[derive(Serialize, Deserialize)]
struct ReflectionImage {
    graph: CompilerGraphImage,
    candidate: crate::code::service::candidate::CandidateCompilerImage,
    candidate_catalog: CatalogImage,
    bindings: super::bindings::ReflectionBindingsImage,
    reflected: Option<(CatalogImage, NativeDefinitionImage)>,
}
pub struct RestoredRevisionReflection {
    pub candidate: crate::code::service::CheckedCandidate,
    pub definitions: Arc<NativeDefinitionStore>,
    pub bindings: FrozenReflectionBindings,
    pub reflected: Option<(
        Arc<NativeDefinitionStore>,
        etas_code::definition::DefinitionRef,
    )>,
}
pub struct RevisionReflectionImage;
impl RevisionReflectionImage {
    pub fn encode(
        candidate: &crate::code::service::CheckedCandidate,
        definitions: &NativeDefinitionStore,
        bindings: &FrozenReflectionBindings,
        reflected: Option<(
            &NativeDefinitionStore,
            &etas_code::definition::DefinitionRef,
        )>,
    ) -> Result<Vec<u8>, String> {
        let mut writer = CompilerContextWriter::default();
        let candidate = candidate.compiler_image(&mut writer)?;
        let candidate_catalog = writer.catalog(&definitions.catalog)?;
        let bindings = bindings.compiler_image(&mut writer)?;
        let reflected = reflected
            .map(|(store, reference)| {
                Ok::<_, String>((
                    writer.catalog(&store.catalog)?,
                    NativeDefinitionImage::capture(store, reference, &mut writer)?,
                ))
            })
            .transpose()?;
        let image = ReflectionImage {
            graph: writer.finish()?,
            candidate,
            candidate_catalog,
            bindings,
            reflected,
        };
        let mut bytes = Vec::new();
        etas_hir::with_hir_image_mode(etas_hir::HirImageMode::Compiler, || {
            let _trace = etas_effects::infer::domain::trace_codec::TraceCodecScope::enter();
            ciborium::ser::into_writer(&image, &mut bytes)
        })
        .map_err(|error| error.to_string())?;
        crate::run_cache::entry::pack(
            &bytes,
            "revision_reflection",
            &etas_utils::ProfileHandle::disabled(),
        )
        .ok_or_else(|| {
            format!(
                "cannot compress revision reflection context ({} decoded bytes)",
                bytes.len()
            )
        })
    }
    pub fn decode(
        bytes: &[u8],
        syntax: Arc<crate::code::service::NativeCodeSyntaxOperations>,
    ) -> Result<RestoredRevisionReflection, String> {
        let bytes = crate::run_cache::entry::unpack(bytes)
            .ok_or("cannot decode revision reflection context")?;
        let image: ReflectionImage = etas_code::DefinitionKey::with_shared_decoding(|| {
            let _trace = etas_effects::infer::domain::trace_codec::TraceCodecScope::enter();
            ciborium::de::from_reader(bytes.as_slice())
        })
        .map_err(|error| error.to_string())?;
        let mut reader = image.graph.reader(syntax.clone());
        let candidate = image.candidate.restore(&mut reader)?;
        let definitions = Arc::new(NativeDefinitionStore::new(
            reader.catalog(image.candidate_catalog)?,
            syntax.clone(),
            Default::default(),
        ));
        let bindings = image.bindings.restore(&mut reader)?;
        let reflected = image
            .reflected
            .map(|(catalog, definition)| {
                let backend = Arc::new(NativeDefinitionStore::new(
                    reader.catalog(catalog)?,
                    syntax.clone(),
                    Default::default(),
                ));
                let reference = definition.restore(&backend, &mut reader)?;
                Ok::<_, String>((backend, reference))
            })
            .transpose()?;
        Ok(RestoredRevisionReflection {
            candidate,
            definitions,
            bindings,
            reflected,
        })
    }
}
