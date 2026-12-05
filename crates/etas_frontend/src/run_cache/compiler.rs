//! Separate, lazy compiler-service state. Executable images never decode this
//! graph unless reflection or dynamic compilation actually requests it.
use super::{
    entry::{RevisionContracts, RuntimeInterface},
    revision::Revision,
};
use crate::{
    CheckedProgram,
    code::{
        definition::{
            DefinitionBaseImage, DefinitionCatalog, FrozenDefinitionContract,
            FrozenDefinitionEnvironment, FrozenEnvironmentImage, SourceRevisionImage,
            SourceRevisionsImage,
        },
        service::NativeCodeSyntaxOperations,
    },
};
use etas_utils::ProfileHandle;
use serde::{Deserialize, Serialize};
use std::{collections::HashMap, sync::Arc};

#[derive(Serialize, Deserialize)]
struct ProgramImage {
    revision: Revision,
    contracts: RevisionContracts,
    registry: Vec<u8>,
    interface: Option<RuntimeInterface>,
    sdk: Option<usize>,
    toolchain_base: Option<usize>,
    links: Option<crate::project::LinkImage>,
    sources: SourceRevisionsImage,
}

impl ProgramImage {
    fn encode(&self) -> Result<Vec<u8>, String> {
        let bytes = etas_hir::with_hir_image_mode(etas_hir::HirImageMode::Compiler, || {
            crate::library_hir::encode_prepared_value(self)
        })
        .map_err(|error| error.to_string())?;
        super::entry::pack(&bytes, "compiler_program", &ProfileHandle::disabled()).ok_or_else(
            || {
                format!(
                    "cannot pack compiler program ({} decoded bytes)",
                    bytes.len()
                )
            },
        )
    }

    fn decode(packed: &[u8]) -> Result<Self, String> {
        let bytes = super::entry::unpack(packed).ok_or("cannot unpack compiler program")?;
        crate::library_hir::decode_prepared_value(&bytes).map_err(|error| error.to_string())
    }
}

#[derive(Serialize, Deserialize)]
pub(crate) struct CompilerGraphImage {
    programs: Vec<Vec<u8>>,
    environments: Vec<FrozenEnvironmentImage>,
    bases: Vec<DefinitionBaseImage>,
    bodies: Vec<SourceRevisionImage>,
}

#[derive(Default)]
pub(crate) struct CompilerContextWriter {
    programs: Vec<Option<ProgramImage>>,
    origins:
        HashMap<usize, HashMap<etas_hir::HirModuleId, crate::code::identity::SourceModuleOrigin>>,
    indexes: HashMap<usize, usize>,
    environments: Vec<Option<FrozenEnvironmentImage>>,
    environment_indexes: HashMap<usize, usize>,
    bases: Vec<Option<DefinitionBaseImage>>,
    base_indexes: HashMap<usize, usize>,
    bodies: Vec<SourceRevisionImage>,
    body_indexes: HashMap<usize, usize>,
}

impl CompilerContextWriter {
    pub(crate) fn register_origins(
        &mut self,
        program: &CheckedProgram,
        origins: &crate::code::identity::DefinitionOrigins,
    ) {
        self.origins.insert(
            Arc::as_ptr(program) as usize,
            origins.source_modules.clone(),
        );
    }
    pub(crate) fn program(&mut self, program: &CheckedProgram) -> Result<usize, String> {
        let key = Arc::as_ptr(program) as usize;
        if let Some(index) = self.indexes.get(&key) {
            return Ok(*index);
        }
        let index = self.programs.len();
        self.indexes.insert(key, index);
        self.programs.push(None);
        let profile = ProfileHandle::disabled();
        let revision = Revision::capture_compiler(program, &profile, self.origins.get(&key))?;
        let contracts = RevisionContracts {
            interfaces: program.entry_interfaces.clone(),
            summaries: super::ArchivedItemSummaries::capture(program, &profile)
                .ok_or("cannot archive checked callable summaries")?,
        };
        let registry = serde_json::to_vec(
            &etas_std::StdRegistryImage::capture_compiler(&program.std_registry)
                .map_err(|error| error.to_string())?,
        )
        .map_err(|error| error.to_string())?;
        let interface = program
            .standard_library_interface
            .as_deref()
            .map(|interface| {
                RuntimeInterface::capture_compiler(interface)
                    .ok_or_else(|| "cannot archive compiler SDK interface".to_owned())
            })
            .transpose()?;
        let sdk = program
            .standard_library
            .as_ref()
            .map(|library| self.program(&library.program))
            .transpose()?;
        let toolchain_base = program
            .toolchain_base
            .as_ref()
            .map(|base| self.program(base))
            .transpose()?;
        let links = program
            .standard_library
            .as_ref()
            .map(|library| {
                crate::project::LinkImage::capture(
                    program,
                    &library.program,
                    program,
                    &library.program,
                    Some(&profile),
                )
                .ok_or_else(|| "cannot archive compiler source links".to_owned())
            })
            .transpose()?;
        self.programs[index] = Some(ProgramImage {
            revision,
            contracts,
            registry,
            interface,
            sdk,
            toolchain_base,
            links,
            sources: program.definition_sources.compiler_revisions(self),
        });
        Ok(index)
    }
    pub(crate) fn catalog(&mut self, catalog: &DefinitionCatalog) -> Result<CatalogImage, String> {
        self.register_origins(catalog.checked_program(), catalog.checked_origins());
        Ok(CatalogImage {
            program: self.program(catalog.checked_program())?,
            data: catalog
                .run_image()
                .ok_or("cannot archive compiler definition catalog")?,
        })
    }
    pub(crate) fn environment(
        &mut self,
        environment: &Arc<FrozenDefinitionEnvironment>,
    ) -> Result<usize, String> {
        let key = Arc::as_ptr(environment) as usize;
        if let Some(index) = self.environment_indexes.get(&key) {
            return Ok(*index);
        }
        let index = self.environments.len();
        self.environment_indexes.insert(key, index);
        self.environments.push(None);
        self.environments[index] = Some(environment.compiler_image(self)?);
        Ok(index)
    }
    pub(crate) fn definition_base(
        &mut self,
        base: &Arc<etas_code::definition::FrozenDefinition<FrozenDefinitionContract>>,
    ) -> Result<usize, String> {
        let key = Arc::as_ptr(base) as usize;
        if let Some(index) = self.base_indexes.get(&key) {
            return Ok(*index);
        }
        let index = self.bases.len();
        self.base_indexes.insert(key, index);
        self.bases.push(None);
        self.bases[index] = Some(DefinitionBaseImage::capture(base, self)?);
        Ok(index)
    }
    pub(crate) fn body_revision(
        &mut self,
        body: &Arc<crate::code::draft::NativeBodyRevision>,
    ) -> usize {
        let key = Arc::as_ptr(body) as usize;
        *self.body_indexes.entry(key).or_insert_with(|| {
            self.bodies.push(SourceRevisionImage::capture(body));
            self.bodies.len() - 1
        })
    }
    pub(crate) fn finish(self) -> Result<CompilerGraphImage, String> {
        Ok(CompilerGraphImage {
            bodies: self.bodies,
            bases: self
                .bases
                .into_iter()
                .map(|base| base.expect("definition base was emitted"))
                .collect(),
            environments: self
                .environments
                .into_iter()
                .map(|environment| environment.expect("compiler environment was emitted"))
                .collect(),
            programs: self
                .programs
                .into_iter()
                .map(|program| program.expect("compiler graph node was emitted").encode())
                .collect::<Result<_, _>>()?,
        })
    }
}

pub(crate) struct CompilerContextReader {
    programs: Vec<Option<Vec<u8>>>,
    restored: HashMap<usize, CheckedProgram>,
    environments: Vec<Option<FrozenEnvironmentImage>>,
    restored_environments: HashMap<usize, Arc<FrozenDefinitionEnvironment>>,
    bases: Vec<Option<DefinitionBaseImage>>,
    restored_bases:
        HashMap<usize, Arc<etas_code::definition::FrozenDefinition<FrozenDefinitionContract>>>,
    bodies: Vec<Option<SourceRevisionImage>>,
    restored_bodies: HashMap<usize, Arc<crate::code::draft::NativeBodyRevision>>,
    pub(crate) syntax: Arc<NativeCodeSyntaxOperations>,
}
impl CompilerGraphImage {
    pub(crate) fn reader(self, syntax: Arc<NativeCodeSyntaxOperations>) -> CompilerContextReader {
        CompilerContextReader {
            programs: self.programs.into_iter().map(Some).collect(),
            restored: HashMap::new(),
            environments: self.environments.into_iter().map(Some).collect(),
            restored_environments: HashMap::new(),
            bases: self.bases.into_iter().map(Some).collect(),
            restored_bases: HashMap::new(),
            bodies: self.bodies.into_iter().map(Some).collect(),
            restored_bodies: HashMap::new(),
            syntax,
        }
    }
}
impl CompilerContextReader {
    pub(crate) fn body_revision(
        &mut self,
        index: usize,
    ) -> Result<Arc<crate::code::draft::NativeBodyRevision>, String> {
        if let Some(body) = self.restored_bodies.get(&index) {
            return Ok(body.clone());
        }
        let image = self
            .bodies
            .get_mut(index)
            .and_then(Option::take)
            .ok_or("body revision has an invalid ownership edge")?;
        let body = image.restore(&self.syntax)?;
        self.restored_bodies.insert(index, body.clone());
        Ok(body)
    }

    pub(crate) fn definition_base(
        &mut self,
        index: usize,
    ) -> Result<Arc<etas_code::definition::FrozenDefinition<FrozenDefinitionContract>>, String>
    {
        if let Some(base) = self.restored_bases.get(&index) {
            return Ok(base.clone());
        }
        let image = self
            .bases
            .get_mut(index)
            .and_then(Option::take)
            .ok_or("definition base has an invalid ownership edge")?;
        let base = image.restore(self)?;
        self.restored_bases.insert(index, base.clone());
        Ok(base)
    }

    pub(crate) fn environment(
        &mut self,
        index: usize,
    ) -> Result<Arc<FrozenDefinitionEnvironment>, String> {
        if let Some(environment) = self.restored_environments.get(&index) {
            return Ok(environment.clone());
        }
        let image = self
            .environments
            .get_mut(index)
            .and_then(Option::take)
            .ok_or("compiler environment graph has an invalid ownership edge")?;
        let environment = image.restore(self)?;
        self.restored_environments
            .insert(index, environment.clone());
        Ok(environment)
    }

    pub(crate) fn program(&mut self, index: usize) -> Result<CheckedProgram, String> {
        if let Some(program) = self.restored.get(&index) {
            return Ok(program.clone());
        }
        let packed = self
            .programs
            .get_mut(index)
            .and_then(Option::take)
            .ok_or("compiler program graph has an invalid ownership edge")?;
        let image = ProgramImage::decode(&packed)?;
        drop(packed);
        let profile = ProfileHandle::disabled();
        let registry: etas_std::StdRegistryImage =
            serde_json::from_slice(&image.registry).map_err(|error| error.to_string())?;
        let registry = Arc::new(
            registry
                .into_compiler_registry()
                .map_err(|error| error.to_string())?,
        );
        let interface = image
            .interface
            .map(|interface| {
                interface
                    .restore()
                    .ok_or_else(|| "cannot restore compiler SDK interface".to_owned())
            })
            .transpose()?;
        if let Some(interface) = &interface {
            interface.restore_installed_validation(&registry);
        }
        let mut revision = image
            .revision
            .restore(
                registry,
                &profile,
                interface.as_deref(),
                Some(image.contracts),
            )
            .ok_or("cannot restore compiler revision")?;
        image.sources.restore(
            Arc::get_mut(&mut revision.definition_sources)
                .expect("restored compiler owns its source archive"),
            self,
        )?;
        revision.standard_library_interface = interface.clone();
        revision.toolchain_base = image
            .toolchain_base
            .map(|base| self.program(base))
            .transpose()?;
        if let Some(sdk) = image.sdk {
            let program = self.program(sdk)?;
            let interface = interface.ok_or("compiler SDK owner has no interface")?;
            let base = Arc::new(crate::StandardLibrary {
                run_cache: None,
                profile: profile.clone(),
                installed_layouts: None,
                program,
                interface,
            });
            let (mut owner, program) = image
                .links
                .ok_or("compiler SDK has no source links")?
                .restore(&revision, &base.program, false, &profile)
                .ok_or("cannot restore compiler source links")?;
            owner.standard_library = Some(Arc::new(crate::StandardLibrary {
                program,
                ..base.as_ref().clone()
            }));
            revision = owner;
        }
        let program = Arc::new(revision);
        self.restored.insert(index, program.clone());
        Ok(program)
    }
    pub(crate) fn catalog(
        &mut self,
        image: CatalogImage,
    ) -> Result<Arc<DefinitionCatalog>, String> {
        let program = self.program(image.program)?;
        let data = DefinitionCatalog::decode_run_image(&image.data)
            .ok_or("cannot restore compiler definition catalog")?;
        Ok(Arc::new(DefinitionCatalog::with_run_data(program, data)))
    }
}

#[derive(Serialize, Deserialize)]
pub(crate) struct CatalogImage {
    program: usize,
    data: Vec<u8>,
}

/// Encoded analysis belongs to a compiler service. Merely retaining these
/// bytes does not retain TypeStore, TypeFacts, EffectFacts or a checked session.
pub struct CompilerContextImage;
#[derive(Serialize, Deserialize)]
struct ContextImage {
    graph: CompilerGraphImage,
    catalog: CatalogImage,
}
impl CompilerContextImage {
    pub fn for_program(program: &CheckedProgram) -> Result<Vec<u8>, String> {
        let catalog =
            crate::project::catalog(program.clone()).map_err(|error| error.to_string())?;
        Self::encode(&catalog)
    }

    pub fn encode(catalog: &DefinitionCatalog) -> Result<Vec<u8>, String> {
        let mut writer = CompilerContextWriter::default();
        let catalog = writer.catalog(catalog)?;
        let image = ContextImage {
            graph: writer.finish()?,
            catalog,
        };
        let mut bytes = Vec::new();
        etas_hir::with_hir_image_mode(etas_hir::HirImageMode::Compiler, || {
            let _trace = etas_effects::infer::domain::trace_codec::TraceCodecScope::enter();
            ciborium::ser::into_writer(&image, &mut bytes)
        })
        .map_err(|error| error.to_string())?;
        super::entry::pack(&bytes, "compiler_context", &ProfileHandle::disabled()).ok_or_else(
            || {
                format!(
                    "cannot compress compiler context ({} decoded bytes)",
                    bytes.len()
                )
            },
        )
    }
    pub fn decode(
        bytes: &[u8],
        syntax: Arc<NativeCodeSyntaxOperations>,
    ) -> Result<Arc<DefinitionCatalog>, String> {
        let bytes = super::entry::unpack(bytes).ok_or("cannot decode compiler context")?;
        let image: ContextImage = etas_code::DefinitionKey::with_shared_decoding(|| {
            let _trace = etas_effects::infer::domain::trace_codec::TraceCodecScope::enter();
            ciborium::de::from_reader(bytes.as_slice())
        })
        .map_err(|error| error.to_string())?;
        image.graph.reader(syntax).catalog(image.catalog)
    }
}
