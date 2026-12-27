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
    atomic::{AtomicU64, Ordering},
};

static REVISION: AtomicU64 = AtomicU64::new(1);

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
        query(
            program,
            None,
            Default::default(),
            !program.requires_definition_catalog(),
            profile,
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

    /// FIR discards parsed sources, reverse syntax maps and solver scratch
    /// data. None participate in a checked descriptor once origins are frozen.
    /// Drop the weak keys first so they don't prevent exclusive reclamation.
    pub(crate) fn handoff_for_fir<T>(
        checked: &mut CheckedProgramData,
        freeze: impl FnOnce(&mut CheckedProgramData) -> T,
    ) -> T {
        let mut current = Some(checked.definition_catalog_cache.as_ref());
        let mut retained = None;
        while let Some(cache) = current {
            if let Some(entry) = cache.entry.get()
                && entry.origins.is_none()
                && entry.owner.mismatch(checked).is_none()
            {
                retained = Some((entry.execution, entry.revision, entry.data.clone()));
                break;
            }
            current = cache.next.get().map(Arc::as_ref);
        }
        checked.definition_catalog_cache = Self::invalidated("fir_handoff");
        checked.release_parsed_sources();
        checked.release_inference_for_fir(false);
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
) -> Result<DefinitionCatalog, ProjectionError> {
    let mut cache = checked.definition_catalog_cache.as_ref();
    let mut reason = cache.reason.unwrap_or("cold");
    let trace = |reason: &str, revision: u64| {
        profile.is_enabled().then(|| {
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
    let catalog = super::collect::build(checked.clone(), selected, limits, execution)?;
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
