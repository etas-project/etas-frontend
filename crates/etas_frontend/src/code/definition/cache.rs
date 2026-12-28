//! Revision-owned memoization. Entries contain immutable indices and weak owner
//! keys, so retaining an index never retains its checked program or a revision
//! that has been superseded. An appended type arena is a distinct owner.

use super::{DefinitionCatalog, store::DefinitionCatalogData};
use crate::code::{descriptor::ProjectionError, identity::DefinitionOrigins};
use crate::{CheckedProgram, CheckedProgramData};
use etas_code::descriptor::DescriptorLimits;
use etas_utils::ProfileHandle;
use std::sync::{
    Arc, OnceLock, Weak,
    atomic::{AtomicU64, AtomicUsize, Ordering},
};

static REVISION: AtomicU64 = AtomicU64::new(1);

thread_local! {
    static DIRECTORY_BYTES: Arc<AtomicUsize> = Arc::default();
}

// Diagnostics belong to the immutable directory, not the first cache
// entry pointing at it. Handing off a revision neither charges a second
// copy nor releases a directory still referenced by a proof.
pub(super) struct DirectoryCapacity {
    live: Arc<AtomicUsize>,
    bytes: usize,
}

impl etas_core::memory::RetainedSize for DirectoryCapacity {
    fn visit_retained<'a>(&'a self, _: &mut etas_core::memory::MemoryVisitor<'a>) {}
}

impl DirectoryCapacity {
    fn record(data: &mut Arc<DefinitionCatalogData>) {
        use etas_utils::compiler_memory::{Owner, retained};
        retained(Owner::Directory, || {
            DIRECTORY_BYTES.with(|live| {
                let Some(data) = Arc::get_mut(data) else {
                    return live.load(Ordering::Relaxed);
                };
                let bytes = etas_core::memory::MemoryFootprint::of(data).estimated_bytes() as usize;
                data.capacity = Some(Arc::new(Self {
                    live: live.clone(),
                    bytes,
                }));
                live.fetch_add(bytes, Ordering::Relaxed) + bytes
            })
        });
    }
}

impl Drop for DirectoryCapacity {
    fn drop(&mut self) {
        use etas_utils::compiler_memory::{Owner, retained};
        self.live.fetch_sub(self.bytes, Ordering::Relaxed);
        retained(Owner::Directory, || {
            DIRECTORY_BYTES.with(|live| live.load(Ordering::Relaxed))
        });
    }
}

#[derive(Default)]
pub(crate) struct DefinitionCatalogCache {
    reason: Option<&'static str>,
    entry: OnceLock<Entry>,
    next: OnceLock<Arc<Self>>,
}

impl std::fmt::Debug for DefinitionCatalogCache {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.debug_struct("DefinitionCatalogCache")
            .finish_non_exhaustive()
    }
}

struct Owner {
    // Every HIR edit builds a fresh verified index. Key the revision by
    // that immutable index so weak keys never pin its mutable page cache.
    hir: Weak<etas_hir::HirTreeIndex>,
    types: Weak<etas_types::TypeFacts>,
    store: Weak<etas_types::TypeStore>,
    effects: Weak<etas_effects::EffectFacts>,
    modules: Weak<crate::project::ModuleIndex>,
    effect_registry: Weak<etas_effects::EffectRegistry>,
    registry: Weak<etas_std::StdRegistry>,
    foreign: Weak<super::ForeignTypeBindings>,
    sources: Weak<super::DefinitionSources>,
    environment: Weak<crate::ValidatedExternalEnvironment>,
    standard: Option<Weak<crate::StandardLibraryInterface>>,
}

impl Owner {
    fn new(program: &CheckedProgramData) -> Self {
        Self {
            hir: Arc::downgrade(program.hir.shared_index()),
            types: Arc::downgrade(&program.types),
            store: Arc::downgrade(&program.type_store),
            effects: Arc::downgrade(&program.effects),
            modules: Arc::downgrade(&program.module_index),
            effect_registry: Arc::downgrade(&program.effect_registry),
            registry: Arc::downgrade(&program.std_registry),
            foreign: Arc::downgrade(&program.foreign_type_bindings),
            sources: Arc::downgrade(&program.definition_sources),
            environment: Arc::downgrade(&program.definition_environment),
            standard: program
                .standard_library
                .as_ref()
                .map(|library| &library.interface)
                .or(program.standard_library_interface.as_ref())
                .map(Arc::downgrade),
        }
    }
    fn mismatch(&self, program: &CheckedProgramData) -> Option<&'static str> {
        let standard = program
            .standard_library
            .as_ref()
            .map(|library| &library.interface)
            .or(program.standard_library_interface.as_ref());
        if self.hir.as_ptr() != Arc::as_ptr(program.hir.shared_index()) {
            Some("hir")
        } else if self.types.as_ptr() != Arc::as_ptr(&program.types) {
            Some("type_facts")
        } else if self.store.as_ptr() != Arc::as_ptr(&program.type_store) {
            Some("types")
        } else if self.effects.as_ptr() != Arc::as_ptr(&program.effects) {
            Some("effects")
        } else if self.modules.as_ptr() != Arc::as_ptr(&program.module_index) {
            Some("modules")
        } else if self.effect_registry.as_ptr() != Arc::as_ptr(&program.effect_registry) {
            Some("effect_registry")
        } else if self.registry.as_ptr() != Arc::as_ptr(&program.std_registry) {
            Some("registry")
        } else if self.foreign.as_ptr() != Arc::as_ptr(&program.foreign_type_bindings) {
            Some("bindings")
        } else if self.sources.as_ptr() != Arc::as_ptr(&program.definition_sources) {
            Some("sources")
        } else if self.environment.as_ptr() != Arc::as_ptr(&program.definition_environment) {
            Some("environment")
        } else if self.standard.as_ref().map(Weak::as_ptr) != standard.map(Arc::as_ptr) {
            Some("interface")
        } else {
            None
        }
    }
}

struct Entry {
    revision: u64,
    execution: bool,
    owner: Owner,
    // None denotes the canonical checked origins, derived from the weak
    // owner keys above. Never equate a caller-supplied origin with this key.
    origins: Option<DefinitionOrigins>,
    limits: DescriptorLimits,
    data: Arc<DefinitionCatalogData>,
}

impl etas_core::memory::RetainedSize for DefinitionCatalogCache {
    fn visit_retained<'a>(&'a self, visitor: &mut etas_core::memory::MemoryVisitor<'a>) {
        if let Some(entry) = self.entry.get() {
            entry.origins.visit_retained(visitor);
            visitor.visit_shared_arc(&entry.data);
        }
        if let Some(next) = self.next.get() {
            visitor.visit_shared_arc(next);
        }
    }
}

pub(super) fn build(
    checked: CheckedProgram,
    origins: &DefinitionOrigins,
    limits: DescriptorLimits,
    execution: bool,
) -> Result<DefinitionCatalog, ProjectionError> {
    query(
        &checked,
        Some(origins),
        limits,
        execution,
        &ProfileHandle::disabled(),
        "explicit_origins",
    )
}

impl DefinitionCatalog {
    /// The canonical execution query shared by the linker, interpreter and
    /// FIR lowering. A cache hit does not reconstruct the package origin maps.
    pub fn for_execution(program: &CheckedProgram) -> Result<Self, String> {
        if let Some(library) = &program.standard_library {
            return Self::for_execution_profiled(program, &library.profile);
        }
        Self::for_execution_profiled(program, &ProfileHandle::disabled())
    }

    pub fn for_execution_profiled(
        program: &CheckedProgram,
        profile: &ProfileHandle,
    ) -> Result<Self, String> {
        Self::for_consumer(program, profile, "execution")
    }

    pub(crate) fn for_consumer(
        program: &CheckedProgram,
        profile: &ProfileHandle,
        consumer: &'static str,
    ) -> Result<Self, String> {
        query(
            program,
            None,
            Default::default(),
            !program.requires_definition_catalog(),
            profile,
            consumer,
        )
        .map_err(|error| error.to_string())
    }
}

impl DefinitionCatalogCache {
    pub(crate) fn has_entries(&self) -> bool {
        self.entry.get().is_some()
    }

    pub(crate) fn invalidated(reason: &'static str) -> Arc<Self> {
        Arc::new(Self {
            reason: Some(reason),
            ..Default::default()
        })
    }

    /// Advance only the type arena of the canonical execution query.
    /// Signatures refer exclusively to the already checked prefix. Materialized
    /// structural types have no declaration, binder or foreign origin of their
    /// own. A replacement, or an addition carrying an identity, must reproject.
    pub(crate) fn install_materialized(
        checked: &mut CheckedProgramData,
        store: Arc<etas_types::TypeStore>,
        reason: &'static str,
    ) -> bool {
        if Arc::ptr_eq(&checked.type_store, &store) {
            return true;
        }
        let previous = checked.type_store.len();
        let unchanged = checked.type_store.is_checked_prefix_of(&store)
            && (previous..store.len()).all(|slot| {
                let id = etas_types::TypeId(slot as u32);
                store.nominal_identity(id).is_none()
                    && store.parameter_identity(id).is_none()
                    && !matches!(store.get(id), Some(etas_types::Type::AgentContext(_)))
            });
        if unchanged && previous == store.len() {
            return true;
        }
        if unchanged {
            Self::rebind(checked, reason, |checked| checked.type_store = store);
        } else {
            checked.type_store = store;
            checked.definition_catalog_cache = Self::invalidated(reason);
        }
        unchanged
    }

    fn canonical_entry(checked: &CheckedProgramData) -> Option<&Entry> {
        let mut cache = checked.definition_catalog_cache.as_ref();
        while let Some(entry) = cache.entry.get() {
            if entry.origins.is_none() && entry.owner.mismatch(checked).is_none() {
                return Some(entry);
            }
            cache = cache.next.get()?;
        }
        None
    }

    /// Trimming never changes any checked row. Removing the old weak keys
    /// first allows unique access to the page tables. The new keys must
    /// describe the same revision even if Arc::make_mut moved a header.
    pub(crate) fn trim_pages(
        checked: &mut CheckedProgramData,
        indexed: bool,
        trim: impl FnOnce(&mut CheckedProgramData),
    ) {
        if !checked.definition_catalog_cache.has_entries() {
            trim(checked);
        } else if indexed {
            checked.definition_catalog_cache = Default::default();
            trim(checked);
        } else {
            Self::rebind(checked, "page_trim", trim)
        }
    }

    /// Sealing replaces each live owner with the exact checked identities
    /// previously observed by the catalog. Rebind only after every proof
    /// succeeds; the type arena can now retire pages without stale weak keys.
    pub(crate) fn seal_link(checked: &mut CheckedProgramData) -> Result<(), String> {
        let needs_proofs = !checked.foreign_type_bindings.is_sealed();
        let retire = Arc::strong_count(&checked.type_store) == 1
            && checked.type_store.sdk_pages_under_pressure();
        if !needs_proofs && !retire {
            return Ok(());
        }
        Self::rebind(checked, "sealed_link", |checked| {
            if needs_proofs {
                Arc::make_mut(&mut checked.foreign_type_bindings).freeze_for_fir()?;
            }
            if retire {
                Arc::make_mut(&mut checked.type_store).retire_sdk_pages();
            }
            Ok(())
        })
    }

    /// FIR discards parsed sources, reverse syntax maps and solver scratch
    /// data. None participate in a checked descriptor once origins are frozen.
    /// Drop the weak keys first so they don't prevent exclusive reclamation.
    pub(crate) fn handoff_for_fir<T>(
        checked: &mut CheckedProgramData,
        freeze: impl FnOnce(&mut CheckedProgramData) -> T,
    ) -> T {
        Self::rebind(checked, "fir_handoff", |checked| {
            checked.release_parsed_sources();
            checked.release_inference_for_fir(false);
            freeze(checked)
        })
    }

    // Only these identity-preserving operations can carry a proof forward.
    // All fallible callers discard the private revision on failure.
    fn rebind<T>(
        checked: &mut CheckedProgramData,
        reason: &'static str,
        freeze: impl FnOnce(&mut CheckedProgramData) -> T,
    ) -> T {
        let retained = Self::canonical_entry(checked)
            .map(|entry| (entry.execution, entry.revision, entry.data.clone()));
        checked.definition_catalog_cache = Self::invalidated(reason);
        // Freeze the same checked identities between the old and new weak
        // owner keys. A later Arc::make_mut would invalidate the fresh key.
        let result = freeze(checked);
        if let Some((execution, revision, data)) = retained {
            let _ = checked.definition_catalog_cache.entry.set(Entry {
                execution,
                revision,
                data,
                origins: None,
                limits: Default::default(),
                owner: Owner::new(checked),
            });
        }
        result
    }
}

fn query(
    checked: &CheckedProgram,
    origins: Option<&DefinitionOrigins>,
    limits: DescriptorLimits,
    execution: bool,
    profile: &ProfileHandle,
    consumer: &'static str,
) -> Result<DefinitionCatalog, ProjectionError> {
    let mut cache = checked.definition_catalog_cache.as_ref();
    let mut reason = cache.reason.unwrap_or("cold");
    let trace = |reason: &str, revision: u64| {
        profile.is_enabled().then(|| {
            let hit = reason == "hit";
            profile.counter(
                if hit {
                    "std.catalog.shared_hits"
                } else {
                    "std.catalog.constructions"
                },
                1,
            );
            profile.span_with_attrs(
                "std.execution_catalog",
                "std",
                [
                    (
                        "owner".into(),
                        format!("{:?}", checked.compile_options.standard_library_mode),
                    ),
                    ("revision".into(), revision.to_string()),
                    (
                        "type_prefix".into(),
                        checked.type_store.shared_index_prefix_len().to_string(),
                    ),
                    ("types".into(), checked.type_store.len().to_string()),
                    ("reason".into(), reason.into()),
                    ("consumer".into(), consumer.into()),
                    (
                        "selection".into(),
                        if execution { "execution" } else { "complete" }.into(),
                    ),
                    (
                        "origins".into(),
                        if origins.is_some() {
                            "explicit"
                        } else {
                            "canonical"
                        }
                        .into(),
                    ),
                    (
                        "binding_overlay".into(),
                        checked.foreign_type_bindings.proof_count().to_string(),
                    ),
                    (
                        "instance_overlay".into(),
                        checked.native_instantiations.instances().len().to_string(),
                    ),
                ]
                .into(),
            )
        })
    };
    while let Some(entry) = cache.entry.get() {
        reason = if entry.execution != execution {
            "selection"
        } else if entry.limits != limits {
            "limits"
        } else if let Some(reason) = entry.owner.mismatch(checked) {
            reason
        } else if entry.origins.as_ref() != origins {
            "origins"
        } else {
            let _span = trace("hit", entry.revision);
            return Ok(DefinitionCatalog {
                checked: checked.clone(),
                data: entry.data.clone(),
            });
        };
        cache = cache.next.get_or_init(Default::default);
    }
    let revision = REVISION.fetch_add(1, Ordering::Relaxed);
    let _span = trace(reason, revision);
    let canonical;
    let selected = if let Some(origins) = origins {
        origins
    } else {
        canonical = DefinitionOrigins {
            source_modules: DefinitionOrigins::checked_source_modules(checked)?,
            standard_package: crate::code::identity::standard_package_key(&checked.std_registry)?,
            external_definitions: DefinitionOrigins::checked_external_definitions(checked)?,
        };
        &canonical
    };
    let mut catalog = super::collect::build(checked.clone(), selected, limits, execution)?;
    DirectoryCapacity::record(&mut catalog.data);
    let _ = cache.entry.set(Entry {
        execution,
        revision,
        owner: Owner::new(checked),
        origins: origins.cloned(),
        limits,
        data: catalog.data.clone(),
    });
    Ok(catalog)
}
