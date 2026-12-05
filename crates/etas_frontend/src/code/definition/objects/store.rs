use std::{
    collections::HashMap,
    sync::{Arc, Mutex, MutexGuard, OnceLock, Weak},
};

use etas_code::{
    RevisionKey,
    definition::{DefinitionOperationError, DefinitionRef, DefinitionResource},
};
use etas_core::memory::{MemoryFootprint, MemoryVisitor};

use super::{
    NativeAgentMethodView, NativeDefinition, NativeDefinitionError, NativeDefinitionLimits,
    NativeDefinitionView,
};
use crate::code::{definition::DefinitionCatalog, service::NativeCodeSyntaxOperations};

#[derive(Default)]
struct Objects {
    revisions: HashMap<RevisionKey, Vec<Weak<NativeDefinition>>>,
    source_views: HashMap<SourceReflectionKey, Weak<NativeDefinition>>,
}

struct RetainedDefinitions {
    objects: Mutex<Vec<Weak<NativeDefinition>>>,
    toolchain_base: Option<crate::CheckedProgram>,
    toolchain_bytes: OnceLock<u64>,
}

impl RetainedDefinitions {
    fn bytes(&self, objects: &[Arc<NativeDefinition>]) -> u64 {
        if objects.is_empty() {
            return 0;
        }
        let mut memory = MemoryVisitor::default();
        for object in objects {
            memory.enqueue(object);
        }
        // This ledger already owns the installed SDK. Visiting both roots
        // counts shared allocations once, including those reached through a
        // specialized program. Private application and revision data remain
        // chargeable even when they use the same source-level types.
        let base_bytes = self.toolchain_base.as_ref().map_or(0, |base| {
            memory.enqueue(base);
            *self
                .toolchain_bytes
                .get_or_init(|| MemoryFootprint::of(base).estimated_bytes())
        });
        memory.finish().estimated_bytes() - base_bytes
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum SourceReflectionKey {
    Applied {
        item: etas_hir::HirItemId,
        application: etas_code::CodeFingerprint,
        access: Option<etas_hir::HirModuleId>,
    },
    ExternalFlow {
        identity: etas_code::CallableId,
        access: Option<etas_hir::HirModuleId>,
    },
    Native {
        item: etas_hir::HirItemId,
        access: Option<etas_hir::HirModuleId>,
    },
    External {
        component: etas_types::TypeId,
        access: Option<etas_hir::HirModuleId>,
    },
}

/// A live publication witness with no compiler ownership. Only the checked
/// candidate boundary can issue it; hashes cannot manufacture this lease.
#[derive(Clone, Debug)]
pub struct CheckedExternalDefinitionProof {
    input: Weak<super::NativeDefinition>,
}
impl CheckedExternalDefinitionProof {
    pub fn matches(&self, store: &NativeDefinitionStore, reference: &DefinitionRef) -> bool {
        self.input.upgrade().is_some_and(|input| {
            store
                .resolve(reference)
                .is_ok_and(|view| Arc::ptr_eq(&input, &view.0))
        })
    }
}
/// Weak indexing never pins an unreferenced revision. Shared leases retain the
/// exact immutable native object; descriptor hashes are not lookup authority.
pub struct NativeDefinitionStore {
    pub(super) catalog: Arc<DefinitionCatalog>,
    pub(super) syntax: Arc<NativeCodeSyntaxOperations>,
    pub(super) limits: NativeDefinitionLimits,
    objects: Mutex<Objects>,
    retained: Arc<RetainedDefinitions>,
}

impl NativeDefinitionStore {
    pub(crate) fn matches_external_restoration(
        &self,
        reference: &DefinitionRef,
        receipt: &super::ExternalRestorationReceipt,
        environment: &Arc<super::FrozenDefinitionEnvironment>,
    ) -> bool {
        self.resolve(reference).is_ok_and(|view| {
            view.0.external_application.is_some()
                && Arc::ptr_eq(&view.0.data.shared_base(), &receipt.metadata_base)
                && Arc::ptr_eq(environment, &receipt.native_environment)
        })
    }
    pub fn checked_external_definition_proof(
        &self,
        candidate: &crate::code::service::CheckedCandidate,
        reference: &DefinitionRef,
    ) -> Result<CheckedExternalDefinitionProof, super::NativeDefinitionError> {
        if !candidate.matches_external_definition(self, reference) {
            return Err(super::NativeDefinitionError::CandidateInputMismatch);
        }
        let view = self.resolve(reference)?;
        Ok(CheckedExternalDefinitionProof {
            input: Arc::downgrade(&view.0),
        })
    }
    pub fn catalog(&self) -> &Arc<DefinitionCatalog> {
        &self.catalog
    }
    pub fn restored_source_store(
        &self,
        reference: &DefinitionRef,
        candidate: &crate::code::service::CheckedCandidate,
        limits: etas_code::descriptor::DescriptorLimits,
    ) -> Result<Arc<Self>, super::NativeDefinitionError> {
        if !candidate.matches_external_definition(self, reference) {
            return Err(super::NativeDefinitionError::CandidateInputMismatch);
        }
        let (source, _) = candidate
            .revision_catalogs(limits)
            .map_err(super::NativeDefinitionError::Projection)?;
        Ok(Arc::new(self.with_catalog(source)))
    }
    pub fn has_flow_snapshot(&self, identity: &etas_code::CallableId) -> bool {
        self.catalog.item_owner(identity).is_some()
            || self
                .catalog
                .external_callables
                .get(identity)
                .is_some_and(|flow| flow.snapshot.is_some())
    }
    pub fn syntax_operations(&self) -> &Arc<NativeCodeSyntaxOperations> {
        &self.syntax
    }
    pub fn new(
        catalog: Arc<DefinitionCatalog>,
        syntax: Arc<NativeCodeSyntaxOperations>,
        limits: NativeDefinitionLimits,
    ) -> Self {
        let toolchain_base = catalog.checked_program().toolchain_base.clone();
        Self {
            catalog,
            syntax,
            limits,
            objects: Mutex::new(Objects::default()),
            retained: Arc::new(RetainedDefinitions {
                objects: Mutex::new(Vec::new()),
                toolchain_base,
                toolchain_bytes: OnceLock::new(),
            }),
        }
    }

    pub(super) fn with_catalog(&self, catalog: Arc<DefinitionCatalog>) -> Self {
        Self {
            catalog,
            syntax: self.syntax.clone(),
            limits: self.limits,
            objects: Mutex::new(Objects::default()),
            retained: self.retained.clone(),
        }
    }

    pub fn resolve(
        &self,
        reference: &DefinitionRef,
    ) -> Result<NativeDefinitionView, DefinitionOperationError> {
        let objects = self.lock()?;
        let object = objects
            .revisions
            .get(&reference.revision().key())
            .into_iter()
            .flatten()
            .filter_map(Weak::upgrade)
            .find(|object| reference.is_backed_by(object))
            .ok_or(DefinitionOperationError::ForeignDefinition)?;
        Ok(NativeDefinitionView(object))
    }

    pub fn methods(
        &self,
        definition: &DefinitionRef,
    ) -> Result<Vec<NativeAgentMethodView>, NativeDefinitionError> {
        self.resolve(definition)?.methods(self)
    }

    pub fn retained_bytes(&self) -> Result<u64, DefinitionOperationError> {
        let objects = self
            .retained
            .objects
            .lock()
            .map_err(|_| DefinitionOperationError::BackendUnavailable {
                reason: "native definition resource ledger lock is poisoned".into(),
            })?
            .iter()
            .filter_map(Weak::upgrade)
            .collect::<Vec<_>>();
        Ok(self.retained.bytes(&objects))
    }

    fn lock(&self) -> Result<MutexGuard<'_, Objects>, DefinitionOperationError> {
        self.objects
            .lock()
            .map_err(|_| DefinitionOperationError::BackendUnavailable {
                reason: "native definition store lock is poisoned".into(),
            })
    }

    pub(super) fn source_view(
        &self,
        key: &SourceReflectionKey,
    ) -> Result<Option<DefinitionRef>, DefinitionOperationError> {
        Ok(self
            .lock()?
            .source_views
            .get(key)
            .and_then(Weak::upgrade)
            .map(|object| DefinitionRef::from_backend(object)))
    }

    pub(super) fn remember_source_view(
        &self,
        key: SourceReflectionKey,
        reference: DefinitionRef,
    ) -> Result<DefinitionRef, DefinitionOperationError> {
        let mut objects = self.lock()?;
        let object = objects
            .revisions
            .get(&reference.revision().key())
            .into_iter()
            .flatten()
            .filter_map(Weak::upgrade)
            .find(|object| reference.is_backed_by(object))
            .ok_or(DefinitionOperationError::ForeignDefinition)?;
        objects
            .source_views
            .retain(|_, view| view.strong_count() > 0);
        // This index only accelerates immutable source lookup; leases remain
        // authoritative and its bookkeeping cannot grow with repeated requests.
        if self.limits.max_retained_objects > 0 {
            if objects.source_views.len() >= self.limits.max_retained_objects
                && let Some(old) = objects.source_views.keys().next().cloned()
            {
                objects.source_views.remove(&old);
            }
            objects.source_views.insert(key, Arc::downgrade(&object));
        }
        Ok(reference)
    }

    pub(super) fn publish(
        &self,
        object: NativeDefinition,
    ) -> Result<DefinitionRef, DefinitionOperationError> {
        let methods = object
            .data
            .base()
            .contract()
            .callables()
            .filter(|(id, _)| id.as_method().is_some());
        let mut expected = 0;
        for (id, _) in methods {
            expected += 1;
            if object.method_snapshots.get(id).is_none_or(|snapshot| {
                &snapshot.revision.definition != id
                    || &snapshot.identity != object.data.base().identity()
            }) {
                return Err(DefinitionOperationError::BackendUnavailable {
                    reason:
                        "definition publication is missing matching method revision coordinates"
                            .into(),
                });
            }
        }
        if object.method_snapshots.len() != expected {
            return Err(DefinitionOperationError::BackendUnavailable {
                reason: "definition publication contains foreign method revision coordinates"
                    .into(),
            });
        }
        let mut objects = self.lock()?;
        objects.revisions.retain(|_, bucket| {
            bucket.retain(|entry| entry.strong_count() > 0);
            !bucket.is_empty()
        });
        let key = object.data.revision().key();
        if let Some(existing) = objects
            .revisions
            .get(&key)
            .into_iter()
            .flatten()
            .filter_map(Weak::upgrade)
            .find(|existing| {
                existing.provenance == object.provenance
                    && existing.reflection_access == object.reflection_access
                    && existing.reflection_body_access == object.reflection_body_access
                    && same_native_application(&existing.environment, &object.environment)
                    && same_external_application(
                        existing.external_application.as_deref(),
                        object.external_application.as_deref(),
                    )
                    && match (&existing.external_restoration, &object.external_restoration) {
                        (Some(left), Some(right)) => {
                            Arc::ptr_eq(&left.metadata_base, &right.metadata_base)
                                && Arc::ptr_eq(&left.native_environment, &right.native_environment)
                        }
                        (None, None) => true,
                        _ => false,
                    }
                    && existing.data.body().map(|body| body.identity())
                        == object.data.body().map(|body| body.identity())
            })
        {
            return Ok(DefinitionRef::from_backend(existing));
        }
        let mut retained = self.retained.objects.lock().map_err(|_| {
            DefinitionOperationError::BackendUnavailable {
                reason: "native definition resource ledger lock is poisoned".into(),
            }
        })?;
        retained.retain(|entry| entry.strong_count() > 0);
        let mut live = retained
            .iter()
            .filter_map(Weak::upgrade)
            .collect::<Vec<_>>();
        if live.len() >= self.limits.max_retained_objects {
            return Err(DefinitionOperationError::ResourceLimit {
                resource: DefinitionResource::RetainedObjects,
                limit: self.limits.max_retained_objects as u64,
            });
        }
        let object = Arc::new(object);
        live.push(object.clone());
        if self.retained.bytes(&live) > self.limits.max_retained_bytes {
            return Err(DefinitionOperationError::ResourceLimit {
                resource: DefinitionResource::RetainedBytes,
                limit: self.limits.max_retained_bytes,
            });
        }
        objects
            .revisions
            .entry(key)
            .or_default()
            .push(Arc::downgrade(&object));
        retained.push(Arc::downgrade(&object));
        Ok(DefinitionRef::from_backend(object))
    }
}

fn same_external_application(
    left: Option<&super::ExternalApplicationEvidence>,
    right: Option<&super::ExternalApplicationEvidence>,
) -> bool {
    match (left, right) {
        (Some(left), Some(right)) => {
            if !Arc::ptr_eq(&left.catalog, &right.catalog) {
                return false;
            }
            let left = &left.application;
            let right = &right.application;
            Arc::ptr_eq(left.program(), right.program())
                && left.expression() == right.expression()
                && left.callable() == right.callable()
                && left.package() == right.package()
                && left.arguments() == right.arguments()
        }
        (None, None) => true,
        _ => false,
    }
}

fn same_native_application(
    left: &super::DefinitionEnvironment,
    right: &super::DefinitionEnvironment,
) -> bool {
    match (left, right) {
        (
            super::DefinitionEnvironment::Native(left),
            super::DefinitionEnvironment::Native(right),
        ) => match (left.callable_application(), right.callable_application()) {
            (Some(left), Some(right)) => same_checked_application(left, right),
            (None, None) => true,
            _ => false,
        },
        (super::DefinitionEnvironment::Metadata(_), super::DefinitionEnvironment::Metadata(_)) => {
            true
        }
        _ => false,
    }
}

pub(super) fn same_checked_application(
    left: &crate::CheckedCallableApplication,
    right: &crate::CheckedCallableApplication,
) -> bool {
    Arc::ptr_eq(left.program(), right.program())
        && left.owner() == right.owner()
        && left.arguments() == right.arguments()
        && left.presented_type() == right.presented_type()
}

#[cfg(test)]
mod tests {
    use super::{
        NativeDefinitionLimits, NativeDefinitionStore, SourceReflectionKey,
        same_checked_application,
    };
    use crate::{
        EntryPolicy, Frontend, ProjectInput, SourceInput,
        code::{
            definition::DefinitionCatalog, identity::DefinitionOrigins,
            service::NativeCodeSyntaxOperations,
        },
    };
    use etas_code::{CodeFingerprint, PackageKey, descriptor::DescriptorLimits};
    use etas_types::{PrimitiveType, Type};
    use std::{collections::BTreeMap, sync::Arc};

    #[test]
    fn derived_catalogs_share_the_original_retained_object_budget() {
        let mut input = ProjectInput::single_source(SourceInput::anonymous(
            "module app; flow f() -> bool ![] { return true; } flow inspect() -> unit { let d = ^f; return; }",
        ));
        input.options.entry_policy = EntryPolicy::Optional;
        let output = Frontend.check_project(input);
        assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
        let checked = output.checked.unwrap();
        let package = PackageKey::from_canonical_fingerprint(CodeFingerprint::of_bytes(
            "test.budget",
            b"app",
        ));
        let origins = DefinitionOrigins {
            source_modules: DefinitionOrigins::declared_source_modules(&checked, package).unwrap(),
            standard_package: package,
            external_definitions: BTreeMap::new(),
        };
        let catalog = Arc::new(
            DefinitionCatalog::build(checked.clone(), &origins, DescriptorLimits::default())
                .unwrap(),
        );
        let store = NativeDefinitionStore::new(
            catalog.clone(),
            Arc::new(NativeCodeSyntaxOperations::default()),
            NativeDefinitionLimits {
                max_retained_objects: 1,
                ..Default::default()
            },
        );
        let derived = store.with_catalog(catalog);
        let expr = *checked.types.reflections.keys().next().unwrap();
        let first = store.reflect_flow(expr).unwrap();
        assert!(derived.reflect_flow(expr).is_err());
        assert!(derived.retained_bytes().unwrap() > 0);
        drop(first);
        assert!(derived.reflect_flow(expr).is_ok());
    }

    #[test]
    fn cache_hit_requires_the_full_sealed_application_not_just_the_index() {
        let prepare = || {
            let mut input = ProjectInput::single_source(SourceInput::anonymous(
                "module app; flow phantom<T>() -> bool ![] { return true; } flow inspect(selected: () -> bool ![]) -> unit { let definition = ^selected; return; } flow main() -> unit { phantom<bool>(); phantom<i32>(); return; }",
            ));
            input.options.entry_policy = EntryPolicy::Optional;
            let output = Frontend.check_project(input);
            assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
            output.checked.unwrap()
        };
        let application = |checked: &crate::CheckedProgram, primitive| {
            let owner = checked
                .items
                .iter()
                .find_map(|(id, item)| match item {
                    etas_hir::HirItem::Flow(flow)
                        if checked.symbols.get(flow.symbol).unwrap().name == "phantom" =>
                    {
                        Some(id)
                    }
                    _ => None,
                })
                .unwrap();
            let ty = checked
                .type_store
                .iter()
                .find_map(|(id, ty)| (ty == &Type::Primitive(primitive)).then_some(id))
                .unwrap();
            checked
                .checked_callable_application(owner, &[("T".into(), ty)], &[])
                .unwrap()
        };
        let checked = prepare();
        let other_program = prepare();
        let first = application(&checked, PrimitiveType::Bool);
        let same = application(&checked, PrimitiveType::Bool);
        let other_binding = application(&checked, PrimitiveType::I32);
        let foreign = application(&other_program, PrimitiveType::Bool);
        let applications = checked
            .checked_callable_applications(first.owner())
            .unwrap();
        struct Cancel;
        impl etas_utils::PipelineExecutionControl for Cancel {
            fn checkpoint(&self) -> Result<(), etas_utils::PipelineInterruption> {
                Err(etas_utils::PipelineInterruption {
                    kind: etas_utils::PipelineInterruptionKind::Cancelled,
                    reason: "cancel application enumeration".into(),
                })
            }
        }
        assert!(matches!(
            checked.checked_callable_applications_controlled(first.owner(), &Cancel),
            Err(crate::CallableApplicationError::Interrupted(
                etas_utils::PipelineInterruption {
                    kind: etas_utils::PipelineInterruptionKind::Cancelled,
                    ..
                }
            ))
        ));
        struct CancelDuring(std::sync::atomic::AtomicUsize);
        impl etas_utils::PipelineExecutionControl for CancelDuring {
            fn checkpoint(&self) -> Result<(), etas_utils::PipelineInterruption> {
                if self.0.fetch_add(1, std::sync::atomic::Ordering::SeqCst) >= 2 {
                    Err(etas_utils::PipelineInterruption {
                        kind: etas_utils::PipelineInterruptionKind::Cancelled,
                        reason: "cancel during application enumeration".into(),
                    })
                } else {
                    Ok(())
                }
            }
        }
        assert!(matches!(
            checked.checked_callable_applications_controlled(
                first.owner(),
                &CancelDuring(std::sync::atomic::AtomicUsize::new(0))
            ),
            Err(crate::CallableApplicationError::Interrupted(
                etas_utils::PipelineInterruption {
                    kind: etas_utils::PipelineInterruptionKind::Cancelled,
                    ..
                }
            ))
        ));
        assert_eq!(applications.len(), 2);
        assert!(
            applications
                .iter()
                .any(|item| same_checked_application(item, &first))
        );
        assert!(
            applications
                .iter()
                .any(|item| same_checked_application(item, &other_binding))
        );
        assert!(
            !applications
                .iter()
                .any(|item| same_checked_application(item, &foreign))
        );
        assert_eq!(first.signature(), other_binding.signature());
        assert!(same_checked_application(&first, &same));
        assert!(!same_checked_application(&first, &other_binding));
        assert!(!same_checked_application(&first, &foreign));

        let package = |name: &[u8]| {
            PackageKey::from_canonical_fingerprint(CodeFingerprint::of_bytes(
                "test.reflection-collision.v1",
                name,
            ))
        };
        let origins = DefinitionOrigins {
            source_modules: DefinitionOrigins::declared_source_modules(&checked, package(b"app"))
                .unwrap(),
            standard_package: package(b"std"),
            external_definitions: BTreeMap::new(),
        };
        let catalog = Arc::new(
            DefinitionCatalog::build(checked.clone(), &origins, DescriptorLimits::default())
                .unwrap(),
        );
        let store = NativeDefinitionStore::new(
            catalog,
            Arc::new(NativeCodeSyntaxOperations::default()),
            Default::default(),
        );
        let expr = *checked.types.reflections.keys().next().unwrap();
        let original = store
            .reflect_callable_application(expr, &first, DescriptorLimits::default())
            .unwrap();
        let other = store
            .reflect_callable_application(expr, &other_binding, DescriptorLimits::default())
            .unwrap();
        let other_revision = other.revision().key();
        drop(other);
        let interface = store
            .checked_reflection_interface(expr, &other_binding, None)
            .unwrap();
        let presented_other = other_binding
            .with_checked_interface(interface, DescriptorLimits::default())
            .unwrap();
        let index = SourceReflectionKey::Applied {
            item: other_binding.owner(),
            application: store
                .catalog
                .callable_application_fingerprint(&presented_other, DescriptorLimits::default())
                .unwrap(),
            access: checked.types.reflections[&expr].access_module,
        };
        {
            // Simulate both index and revision digest collision by placing the
            // other application's live object in these acceleration buckets.
            let mut objects = store.lock().unwrap();
            let object = objects.revisions[&original.revision().key()][0]
                .upgrade()
                .unwrap();
            objects.source_views.insert(index, Arc::downgrade(&object));
            objects
                .revisions
                .insert(other_revision, vec![Arc::downgrade(&object)]);
        }
        let recovered = store
            .reflect_callable_application(expr, &other_binding, DescriptorLimits::default())
            .unwrap();
        assert!(!recovered.is_same_object(&original));
        let view = store.resolve(&recovered).unwrap();
        assert!(same_checked_application(
            view.environment().unwrap().callable_application().unwrap(),
            &presented_other
        ));
    }
}
