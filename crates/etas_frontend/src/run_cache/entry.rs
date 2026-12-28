//! Process-independent inputs for the interpreter. The driver validates the
//! project and locked dependency snapshots before giving this revision to run.
use super::{RunPreparationCache, method_sites::LayoutCoverage, revision::Revision};
use crate::{
    CheckedProgram, CheckedProgramData, DiskCacheAccess, ProjectInput, StandardLibrary,
    StandardLibraryInterface,
    library_hir::{decode_prepared_value, encode_prepared_value},
};
use etas_utils::ProfileHandle;
use serde::{Deserialize, Serialize};
use std::{
    collections::BTreeSet,
    path::{Path, PathBuf},
    sync::Arc,
};

pub struct RunEntryCache(RunPreparationCache);

#[derive(Clone, Copy)]
enum EntryUse {
    Inspect,
    Execute(Option<([u8; 8], LayoutCoverage)>),
}

#[derive(Serialize, Deserialize)]
struct Entry {
    // Use the published registry wire format, including optional declaration fields.
    registry: Vec<u8>,
    interface: RuntimeInterface,
    caller: Revision,
    diagnostics: Vec<etas_core::Diagnostic>,
}

// Checking-only imported signatures and behavior tables live in the SDK. Keep
// the declaration coordinates needed for linked method proofs in the entry.
#[derive(Serialize, Deserialize)]
pub(super) struct RuntimeInterface {
    descriptors: Arc<etas_code::descriptor::DefinitionDescriptorSet>,
    origins: Arc<etas_code::identity::PackageDefinitionOrigins>,
    package: crate::ProjectExternalPackageInput,
    modules: Arc<Vec<crate::ProjectExternalModuleInput>>,
    // Public metadata has tagged variants with a self-describing wire format.
    metadata: Vec<u8>,
}

impl RuntimeInterface {
    pub(super) fn capture(
        interface: &StandardLibraryInterface,
        checked: &CheckedProgramData,
    ) -> Option<Self> {
        let mut descriptors = interface.descriptors.clone();
        if !checked.requires_definition_catalog()
            && checked.standard_library.as_ref().is_none_or(|sdk| {
                !sdk.program.requires_definition_catalog() && eligible(&sdk.program)
            })
            && descriptors.headers.as_ref().is_some_and(|headers| {
                headers
                    .bodies
                    .as_ref()
                    .is_none_or(|bodies| bodies.entries.is_empty())
            })
        {
            // Execution catalogs bind callable headers. Snapshot coordinates
            // describe definitions for reflection and dynamic compilation.
            let headers = Arc::make_mut(&mut descriptors).headers.as_mut()?;
            headers.snapshots = None;
            headers.bodies = None;
        }
        Some(Self {
            descriptors,
            origins: interface.origins.clone(),
            package: interface.package.clone(),
            modules: interface.modules.clone(),
            metadata: serde_json::to_vec(&interface.metadata).ok()?,
        })
    }

    pub(super) fn capture_compiler(interface: &StandardLibraryInterface) -> Option<Self> {
        Some(Self {
            descriptors: interface.descriptors.clone(),
            origins: interface.origins.clone(),
            package: interface.package.clone(),
            modules: interface.modules.clone(),
            metadata: serde_json::to_vec(&interface.metadata).ok()?,
        })
    }
    pub(super) fn restore(self) -> Option<Arc<StandardLibraryInterface>> {
        Some(Arc::new(StandardLibraryInterface {
            descriptors: self.descriptors,
            origins: self.origins,
            package: self.package,
            modules: self.modules,
            metadata: serde_json::from_slice(&self.metadata).ok()?,
            prepared_external: None,
            prepared_signatures: None,
            signature_fallback: None,
            validation: Default::default(),
        }))
    }
}

#[derive(Serialize, Deserialize)]
struct LinkedSdk {
    program: Revision,
    owners: crate::project::LinkImage,
    registry: etas_std::StdRegistryImage,
}

pub struct CachedRunEntry {
    pub program: CheckedProgram,
    pub catalog: Option<Arc<crate::code::definition::DefinitionCatalog>>,
    pub diagnostics: Vec<etas_core::Diagnostic>,
    pub dependencies: BTreeSet<crate::ExternalPackageId>,
}

const REVISION_WITH_INTERFACES: &[u8] = b"ETASREV1";

#[derive(Serialize, Deserialize)]
pub(super) struct RevisionContracts {
    pub interfaces: Arc<crate::project::EntryInterfaces>,
    pub summaries: Arc<super::ArchivedItemSummaries>,
}

fn encode_revision<T: Serialize>(
    program: &crate::CheckedProgram,
    profile: &ProfileHandle,
    owner: &T,
) -> Option<Vec<u8>> {
    let contracts = RevisionContracts {
        interfaces: program.entry_interfaces.clone(),
        summaries: super::ArchivedItemSummaries::capture(program, profile)?,
    };
    let mut bytes = REVISION_WITH_INTERFACES.to_vec();
    bytes.extend(encode_prepared_value(&(contracts, owner)).ok()?);
    Some(bytes)
}
fn decode_revision<T: serde::de::DeserializeOwned>(
    bytes: &[u8],
) -> Option<(T, Option<RevisionContracts>)> {
    if let Some(payload) = bytes.strip_prefix(REVISION_WITH_INTERFACES) {
        let (contracts, owner) = decode_prepared_value(payload).ok()?;
        Some((owner, Some(contracts)))
    } else {
        Some((decode_prepared_value(bytes).ok()?, None))
    }
}
impl Entry {
    fn decode(bytes: &[u8], profile: &ProfileHandle) -> Option<CachedRunEntry> {
        let (owner, interfaces) = decode_revision::<Self>(bytes)?;
        owner.restore(profile, interfaces)
    }

    fn restore(
        self,
        profile: &ProfileHandle,
        interfaces: Option<RevisionContracts>,
    ) -> Option<CachedRunEntry> {
        let dependencies = self
            .caller
            .sources
            .iter()
            .filter_map(|source| match &source.kind {
                crate::SourceKind::DependencySourceOverlay { package, .. } => Some(*package),
                _ => None,
            })
            .collect();
        let registry: etas_std::StdRegistryImage = serde_json::from_slice(&self.registry).ok()?;
        let registry = Arc::new(registry.into_registry().ok()?);
        let interface = self.interface.restore()?;
        interface.restore_installed_validation(&registry);
        let mut caller = self
            .caller
            .restore(registry, profile, Some(&interface), interfaces)?;
        caller.standard_library_interface = Some(interface);
        Some(CachedRunEntry {
            catalog: None,
            program: Arc::new(caller),
            dependencies,
            diagnostics: self.diagnostics,
        })
    }
}

impl LinkedSdk {
    fn decode(
        bytes: &[u8],
        profile: &ProfileHandle,
    ) -> Option<(CheckedProgram, crate::project::LinkImage)> {
        let (sdk, interfaces) = decode_revision::<Self>(bytes)?;
        let registry = Arc::new(sdk.registry.into_registry().ok()?);
        let program = sdk.program.restore(registry, profile, None, interfaces)?;
        Some((Arc::new(program), sdk.owners))
    }
}

/// Backend-owned execution payload plus the dependency revisions needed to
/// validate the cache before opening any SDK or compiler tables.
#[derive(Serialize, Deserialize)]
pub struct RuntimeEntryPayload {
    pub dependencies: BTreeSet<crate::ExternalPackageId>,
    pub payload: Vec<u8>,
}

impl RunEntryCache {
    pub fn load_execution_image(&self, profile: &ProfileHandle) -> Option<RuntimeEntryPayload> {
        let _span = profile.span("run.load_execution_image", "driver");
        let bytes = self.0.read("execution", self.0.inputs)?;
        let (image, used) =
            bincode::serde::decode_from_slice(&bytes, bincode::config::standard()).ok()?;
        (used == bytes.len()).then_some(image)
    }

    pub fn new(
        directory: PathBuf,
        build: &str,
        sdk: &str,
        sdk_root: &Path,
        input: &ProjectInput,
        lock: &[u8],
        access: DiskCacheAccess,
    ) -> Option<Self> {
        let config = bincode::config::standard();
        let mut slot = blake3::Hasher::new_derive_key("etas.run-entry.slot.v1");
        bincode::serde::encode_into_std_write(
            (
                &input.project_root,
                &input.source_root,
                &input.entry,
                input.options.optimization_level,
                input.sources.iter().map(|s| &s.path).collect::<Vec<_>>(),
            ),
            &mut slot,
            config,
        )
        .ok()?;
        let mut inputs = blake3::Hasher::new_derive_key("etas.run-entry.v9");
        bincode::serde::encode_into_std_write(
            (
                slot.finalize().as_bytes(),
                build,
                sdk,
                sdk_root,
                lock,
                &input.options,
                &input.sources,
                &input.environment,
                &input.environment.external_effect_metadata.source_bindings,
            ),
            &mut inputs,
            config,
        )
        .ok()?;
        Some(Self(RunPreparationCache::from_slot(
            directory.join(slot.finalize().to_hex().as_str()),
            inputs.finalize(),
            access,
        )))
    }

    pub fn stage(
        &self,
        checked: &mut CheckedProgram,
        interface: &StandardLibraryInterface,
        diagnostics: &[etas_core::Diagnostic],
        profile: &ProfileHandle,
    ) -> Option<()> {
        if !self.0.can_write() {
            return None;
        }
        let _span = profile.span("run.store_entry", "driver");
        let _ = interface;
        let cache = RunPreparationCache {
            entry: None,
            diagnostics: Arc::new(diagnostics.to_vec()),
            owner: Default::default(),
            ..self.0.clone()
        };
        Arc::make_mut(checked).entry_run_cache = Some(cache.clone());
        cache.set_owner(checked);
        Some(())
    }

    fn attach(&self, checked: &mut CheckedProgram, entry: EntryPlans) {
        let cache = RunPreparationCache {
            entry: Some(Arc::new(entry)),
            owner: Default::default(),
            ..self.0.clone()
        };
        Arc::make_mut(checked).entry_run_cache = Some(cache.clone());
        cache.set_owner(checked);
    }

    pub fn load(&self, profile: &ProfileHandle) -> Option<CachedRunEntry> {
        self.load_as(profile, EntryUse::Inspect)
    }

    pub fn load_for_execution(&self, profile: &ProfileHandle) -> Option<CachedRunEntry> {
        self.load_as(profile, EntryUse::Execute(None))
    }

    /// Load ordinary execution data for an interpreter that implements this method layout.
    pub fn load_with_method_layout(
        &self,
        profile: &ProfileHandle,
        format: [u8; 8],
    ) -> Option<CachedRunEntry> {
        self.load_as(
            profile,
            EntryUse::Execute(Some((format, LayoutCoverage::Methods))),
        )
    }

    /// Load a layout that also carries the types of lexical frame slots.
    pub fn load_with_binding_layout(
        &self,
        profile: &ProfileHandle,
        format: [u8; 8],
    ) -> Option<CachedRunEntry> {
        self.load_as(
            profile,
            EntryUse::Execute(Some((format, LayoutCoverage::Bindings))),
        )
    }

    /// Load a layout with checked method, lexical, index, slice and iteration instructions.
    pub fn load_with_execution_layout(
        &self,
        profile: &ProfileHandle,
        format: [u8; 8],
    ) -> Option<CachedRunEntry> {
        self.load_as(
            profile,
            EntryUse::Execute(Some((format, LayoutCoverage::Accesses))),
        )
    }

    /// Load an executable layout with independent callable declaration operands.
    pub fn load_with_declaration_layout(
        &self,
        profile: &ProfileHandle,
        format: [u8; 8],
    ) -> Option<CachedRunEntry> {
        self.load_as(
            profile,
            EntryUse::Execute(Some((format, LayoutCoverage::Declarations))),
        )
    }

    fn load_as(&self, profile: &ProfileHandle, purpose: EntryUse) -> Option<CachedRunEntry> {
        let _span = profile.span("run.load_entry", "driver");
        let bytes = self.0.read("run", self.0.inputs)?;
        self.decode(bytes, profile, purpose)
    }

    pub fn fingerprint(&self) -> String {
        self.0.inputs.to_hex().to_string()
    }

    fn decode(
        &self,
        bytes: Vec<u8>,
        profile: &ProfileHandle,
        purpose: EntryUse,
    ) -> Option<CachedRunEntry> {
        let config = bincode::config::standard();
        let accepted = match purpose {
            EntryUse::Inspect => None,
            EntryUse::Execute(format) => format,
        };
        let (image, proofs, methods) = if let Some(payload) = bytes
            .strip_prefix(ENTRY_WITH_ACCESSES)
            .or_else(|| bytes.strip_prefix(ENTRY_WITH_BINDINGS))
            .or_else(|| bytes.strip_prefix(ENTRY_WITH_METHOD_SITES))
        {
            type Sections<'a> = (
                EntryImage<'a>,
                CompilerProofSections<'a>,
                [super::method_sites::Section<'a>; 2],
            );
            let ((image, proofs, methods), used): (Sections<'_>, _) =
                bincode::serde::borrow_decode_from_slice(payload, config).ok()?;
            if used != payload.len()
                || !proofs.caller.starts_with(super::effect_archive::MAGIC)
                || (image.sdk_revision.is_empty()
                    && (!proofs.sdk.is_empty() || !methods[1].data.is_empty()))
                || (!image.sdk_revision.is_empty()
                    && !proofs.sdk.starts_with(super::effect_archive::MAGIC))
            {
                return None;
            }
            (image, Some(proofs), Some(methods))
        } else if let Some(payload) = bytes
            .strip_prefix(ENTRY_WITH_ARCHIVED_EFFECTS)
            .or_else(|| bytes.strip_prefix(ENTRY_WITH_PROOFS))
        {
            let ((image, proofs), used): ((EntryImage<'_>, CompilerProofSections<'_>), _) =
                bincode::serde::borrow_decode_from_slice(payload, config).ok()?;
            if used != payload.len() || (image.sdk_revision.is_empty() && !proofs.sdk.is_empty()) {
                return None;
            }
            if bytes.starts_with(ENTRY_WITH_ARCHIVED_EFFECTS)
                && (!proofs.caller.starts_with(super::effect_archive::MAGIC)
                    || (!image.sdk_revision.is_empty()
                        && !proofs.sdk.starts_with(super::effect_archive::MAGIC)))
            {
                return None;
            }
            (image, Some(proofs), None)
        } else {
            // Earlier entries carry these proofs inside their checked revision.
            let (image, used) = bincode::serde::borrow_decode_from_slice(&bytes, config).ok()?;
            if used != bytes.len() {
                return None;
            }
            (image, None, None)
        };

        let (mut entry, sdk, definitions) = {
            let _span = profile.span("run.decode_entry", "driver");
            std::thread::scope(|scope| {
                let sdk = (!image.sdk_revision.is_empty()).then(|| {
                    scope.spawn(|| {
                        let _span = profile.span("run.decode_sdk_revision", "driver");
                        let (mut program, owners) =
                            LinkedSdk::decode(&unpack(image.sdk_revision)?, profile)?;
                        let revision = Arc::make_mut(&mut program);
                        if let Some(sections) = &methods {
                            sections[1].load(revision, accepted, profile)?;
                        }
                        if let Some(sections) = &proofs {
                            super::ArchivedEffects::attach(revision, sections.sdk, profile)?;
                        }
                        if matches!(purpose, EntryUse::Inspect) {
                            revision.restore_public_effects()?;
                        }
                        Some((program, owners))
                    })
                });
                let definitions = (!image.catalog.is_empty()).then(|| {
                    scope.spawn(|| {
                        let _span = profile.span("run.restore_definitions", "driver");
                        crate::code::definition::DefinitionCatalog::decode_run_image(&unpack(
                            image.catalog,
                        )?)
                    })
                });
                let entry = {
                    let _span = profile.span("run.decode_caller_revision", "driver");
                    let mut entry = Entry::decode(&unpack(image.caller_revision)?, profile)?;
                    let revision = Arc::make_mut(&mut entry.program);
                    if let Some(sections) = &methods {
                        sections[0].load(revision, accepted, profile)?;
                    }
                    if let Some(sections) = &proofs {
                        super::ArchivedEffects::attach(revision, sections.caller, profile)?;
                    }
                    if matches!(purpose, EntryUse::Inspect) {
                        revision.restore_public_effects()?;
                    }
                    entry
                };
                let sdk = match sdk {
                    Some(job) => Some(job.join().expect("SDK revision decoder")?),
                    None => None,
                };
                let definitions = match definitions {
                    Some(job) => Some(job.join().expect("definition catalog decoder")?),
                    None => None,
                };
                Some((entry, sdk, definitions))
            })?
        };
        if let Some((program, owners)) = sdk {
            let _span = profile.span("run.restore_link_owners", "driver");
            let caller = Arc::make_mut(&mut entry.program);
            let interface = caller.standard_library_interface.clone()?;
            let base = Arc::new(StandardLibrary {
                run_cache: None,
                profile: profile.clone(),
                installed_layouts: None,
                program,
                interface,
            });
            caller.standard_library = Some(base.clone());
            let omit_method_indexes = methods.as_ref().is_some_and(|sections| {
                sections
                    .iter()
                    .all(|section| section.omits_method_index(accepted))
            });
            let (owner, program) =
                owners.restore(caller, &base.program, omit_method_indexes, profile)?;
            *caller = owner;
            caller.standard_library = Some(Arc::new(StandardLibrary {
                program,
                ..base.as_ref().clone()
            }));
        }
        self.attach(
            &mut entry.program,
            EntryPlans::Ready {
                sdk: image.sdk_layout.to_vec(),
                caller: image.caller_layout.to_vec(),
            },
        );
        if entry.program.requires_definition_catalog() != definitions.is_some() {
            return None;
        }
        entry.catalog = definitions.map(|data| {
            Arc::new(crate::code::definition::DefinitionCatalog::with_run_data(
                entry.program.clone(),
                data,
            ))
        });
        Some(entry)
    }
}

fn eligible(program: &CheckedProgramData) -> bool {
    program.types.definition_operations.is_empty()
}

/// The interpreter prepares SDK layouts before it publishes the caller layout.
/// Neither a failed preparation nor an interrupted write can publish a partial entry.
#[derive(Debug)]
pub(super) enum EntryPlans {
    Building(std::sync::Mutex<Option<PendingEntry>>),
    Ready { sdk: Vec<u8>, caller: Vec<u8> },
}

#[derive(Debug)]
pub(super) struct PendingEntry {
    caller_revision: Vec<u8>,
    sdk_revision: Vec<u8>,
    catalog: Vec<u8>,
    caller_methods: Vec<u8>,
    sdk_methods: Vec<u8>,
    needs_std: [bool; 2],
    caller_proofs: Vec<u8>,
    sdk_proofs: Vec<u8>,
    needs_sdk: bool,
    sdk: Option<Vec<u8>>,
}

impl PendingEntry {
    fn capture(
        checked: &CheckedProgram,
        interface: &StandardLibraryInterface,
        diagnostics: &[etas_core::Diagnostic],
        profile: &ProfileHandle,
    ) -> Option<Self> {
        let (caller, caller_proofs, caller_methods) = Revision::capture(checked, profile)?;
        let (sdk, sdk_proofs, sdk_methods) = if let Some(library) = &checked.standard_library {
            let (program, proofs, methods) = Revision::capture(&library.program, profile)?;
            (
                encode_revision(
                    &library.program,
                    profile,
                    &LinkedSdk {
                        program,
                        owners: crate::project::LinkImage::capture(
                            checked,
                            &library.program,
                            checked,
                            &library.program,
                            Some(profile),
                        )?,
                        registry: etas_std::StdRegistryImage::capture(
                            &library.program.std_registry,
                        )
                        .ok()?,
                    },
                )?,
                proofs,
                methods,
            )
        } else {
            (Vec::new(), Vec::new(), Vec::new())
        };
        let bytes = encode_revision(
            checked,
            profile,
            &Entry {
                registry: serde_json::to_vec(
                    &etas_std::StdRegistryImage::capture(&checked.std_registry).ok()?,
                )
                .ok()?,
                interface: RuntimeInterface::capture(interface, checked)?,
                caller,
                diagnostics: diagnostics.to_vec(),
            },
        )?;
        profile.counter("run.entry_bytes", (bytes.len() + sdk.len()) as u64);
        let needs_sdk = checked
            .standard_library
            .as_ref()
            .is_some_and(|lib| !lib.program.reachability.analysis_items.is_empty());
        let catalog = if checked.requires_definition_catalog() {
            crate::project::catalog(checked.clone()).ok()?.run_image()?
        } else {
            Vec::new()
        };
        Some(PendingEntry {
            caller_revision: pack(&bytes, "caller_revision", profile)?,
            sdk_revision: pack(&sdk, "sdk_revision", profile)?,
            catalog: pack(&catalog, "definitions", profile)?,
            caller_proofs,
            sdk_proofs,
            caller_methods,
            sdk_methods,
            needs_std: [
                checked.requires_executable_standard_library(),
                checked
                    .standard_library
                    .as_ref()
                    .is_some_and(|s| s.program.requires_executable_standard_library()),
            ],
            needs_sdk,
            sdk: None,
        })
    }

    fn finish(&self, sdk: &[u8], caller: &[u8], profile: &ProfileHandle) -> Option<Vec<u8>> {
        let sdk_layout = pack(sdk, "sdk_layout", profile)?;
        let caller_layout = pack(caller, "caller_layout", profile)?;
        let image = EntryImage {
            sdk_layout: &sdk_layout,
            caller_layout: &caller_layout,
            caller_revision: &self.caller_revision,
            sdk_revision: &self.sdk_revision,
            catalog: &self.catalog,
        };
        let proofs = CompilerProofSections {
            caller: &self.caller_proofs,
            sdk: &self.sdk_proofs,
        };
        let methods = [
            super::method_sites::Section {
                layout_format: caller.first_chunk().copied(),
                sdk_required: self.needs_std[0],
                data: &self.caller_methods,
            },
            super::method_sites::Section {
                layout_format: sdk.first_chunk().copied(),
                sdk_required: self.needs_std[1],
                data: &self.sdk_methods,
            },
        ];
        let mut bytes = ENTRY_WITH_ACCESSES.to_vec();
        bincode::serde::encode_into_std_write(
            (image, proofs, methods),
            &mut bytes,
            bincode::config::standard(),
        )
        .ok()?;
        Some(bytes)
    }
}

// Section boundaries keep revision-local trace codecs independent and let the
// interpreter consume each layout only when it prepares that program.
#[derive(Serialize, Deserialize)]
struct EntryImage<'a> {
    sdk_layout: &'a [u8],
    caller_layout: &'a [u8],
    caller_revision: &'a [u8],
    sdk_revision: &'a [u8],
    catalog: &'a [u8],
}

const ENTRY_WITH_ACCESSES: &[u8] = b"ETASRN12";
const ENTRY_WITH_BINDINGS: &[u8] = b"ETASRN11";
const ENTRY_WITH_METHOD_SITES: &[u8] = b"ETASRN10";
const ENTRY_WITH_ARCHIVED_EFFECTS: &[u8] = b"ETASRUN9";
const ENTRY_WITH_PROOFS: &[u8] = b"ETASRUN8";
#[derive(Serialize, Deserialize)]
struct CompilerProofSections<'a> {
    caller: &'a [u8],
    sdk: &'a [u8],
}

const MAX_SECTION_BYTES: usize = 512 * 1024 * 1024;

pub(crate) fn pack(bytes: &[u8], section: &str, profile: &ProfileHandle) -> Option<Vec<u8>> {
    if bytes.len() > MAX_SECTION_BYTES {
        return None;
    }
    let packed = if bytes.is_empty() {
        Vec::new()
    } else {
        zstd::bulk::compress(bytes, 3).ok()?
    };
    if profile.is_enabled() {
        profile.counter(format!("run.image.{section}.raw_bytes"), bytes.len() as u64);
        profile.counter(
            format!("run.image.{section}.stored_bytes"),
            packed.len() as u64,
        );
    }
    Some(packed)
}

pub(crate) fn unpack(bytes: &[u8]) -> Option<Vec<u8>> {
    let size = usize::try_from(zstd::zstd_safe::get_frame_content_size(bytes).ok()??).ok()?;
    if size > MAX_SECTION_BYTES {
        return None;
    }
    zstd::bulk::decompress(bytes, size).ok()
}

impl CachedRunEntry {
    pub fn dependency_sources(program: &CheckedProgramData) -> BTreeSet<crate::ExternalPackageId> {
        program
            .definition_sources
            .source_set()
            .files
            .iter()
            .filter_map(|source| match &source.kind {
                crate::SourceKind::DependencySourceOverlay { package, .. } => Some(*package),
                _ => None,
            })
            .collect()
    }

    /// Package checked caller and SDK revisions with the layouts of those exact revisions.
    pub fn encode(
        program: &CheckedProgram,
        diagnostics: &[etas_core::Diagnostic],
        sdk_plan: &[u8],
        caller_plan: &[u8],
        profile: &ProfileHandle,
    ) -> Result<Vec<u8>, String> {
        if !eligible(program) {
            return Err(
                "entry uses definition operations whose execution contracts cannot yet be archived"
                    .into(),
            );
        }
        let interface = program
            .standard_library_interface
            .as_deref()
            .ok_or("checked entry has no installed SDK interface")?;
        let pending = PendingEntry::capture(program, interface, diagnostics, profile)
            .ok_or("cannot archive checked entry or linked SDK revision")?;
        if pending.needs_sdk && sdk_plan.is_empty() || caller_plan.is_empty() {
            return Err("missing prepared layouts for archived entry".into());
        }
        pending
            .finish(sdk_plan, caller_plan, profile)
            .ok_or_else(|| "cannot encode prepared entry sections".into())
    }

    pub fn decode(bytes: Vec<u8>, profile: &ProfileHandle) -> Option<Self> {
        Self::decode_as(bytes, profile, EntryUse::Inspect)
    }

    pub fn decode_for_execution(bytes: Vec<u8>, profile: &ProfileHandle) -> Option<Self> {
        Self::decode_as(bytes, profile, EntryUse::Execute(None))
    }

    pub fn decode_with_method_layout(
        bytes: Vec<u8>,
        profile: &ProfileHandle,
        format: [u8; 8],
    ) -> Option<Self> {
        Self::decode_as(
            bytes,
            profile,
            EntryUse::Execute(Some((format, LayoutCoverage::Methods))),
        )
    }

    pub fn decode_with_binding_layout(
        bytes: Vec<u8>,
        profile: &ProfileHandle,
        format: [u8; 8],
    ) -> Option<Self> {
        Self::decode_as(
            bytes,
            profile,
            EntryUse::Execute(Some((format, LayoutCoverage::Bindings))),
        )
    }

    /// Load a layout with checked method, lexical, index, slice and iteration instructions.
    pub fn decode_with_execution_layout(
        bytes: Vec<u8>,
        profile: &ProfileHandle,
        format: [u8; 8],
    ) -> Option<Self> {
        Self::decode_as(
            bytes,
            profile,
            EntryUse::Execute(Some((format, LayoutCoverage::Accesses))),
        )
    }

    /// Load an executable layout with independent callable declaration operands.
    pub fn decode_with_declaration_layout(
        bytes: Vec<u8>,
        profile: &ProfileHandle,
        format: [u8; 8],
    ) -> Option<Self> {
        Self::decode_as(
            bytes,
            profile,
            EntryUse::Execute(Some((format, LayoutCoverage::Declarations))),
        )
    }

    fn decode_as(bytes: Vec<u8>, profile: &ProfileHandle, purpose: EntryUse) -> Option<Self> {
        // Ready entries only expose the layouts embedded in the image.
        RunEntryCache(RunPreparationCache::from_slot(
            PathBuf::new(),
            blake3::Hash::from([0; 32]),
            DiskCacheAccess::ReadOnly,
        ))
        .decode(bytes, profile, purpose)
    }
}

impl EntryPlans {
    pub(super) fn plan(&self, sdk_plan: bool) -> Option<Vec<u8>> {
        let Self::Ready { sdk, caller } = self else {
            return None;
        };
        unpack(if sdk_plan { sdk } else { caller })
    }
    pub(super) fn publish_plan(&self, cache: &RunPreparationCache, sdk: bool, bytes: &[u8]) {
        let Self::Building(pending) = self else {
            return;
        };
        let mut guard = pending.lock().expect("entry publication");
        if sdk {
            if let Some(pending) = guard.as_mut() {
                pending.sdk = Some(bytes.to_vec());
            }
            return;
        }
        let Some(pending) = guard.take() else {
            return;
        };
        drop(guard);
        if pending.needs_sdk && pending.sdk.is_none() {
            return;
        }
        let sdk = pending.sdk.as_deref().unwrap_or_default();
        if let Some(image) = pending.finish(sdk, bytes, &ProfileHandle::default()) {
            cache.write_parts("run", cache.inputs, &[&image]);
        }
    }
}

impl etas_core::memory::RetainedSize for EntryPlans {
    fn visit_retained<'a>(&'a self, visitor: &mut etas_core::memory::MemoryVisitor<'a>) {
        if let Self::Ready { sdk, caller } = self {
            sdk.visit_retained(visitor);
            caller.visit_retained(visitor);
        }
    }
}

impl RunPreparationCache {
    pub fn write_execution_image(
        &self,
        dependencies: &BTreeSet<crate::ExternalPackageId>,
        payload: &[u8],
    ) {
        if !self.can_write() {
            return;
        }
        if let Ok(bytes) =
            bincode::serde::encode_to_vec((dependencies, payload), bincode::config::standard())
        {
            self.write("execution", self.inputs, &bytes);
        }
    }
}
