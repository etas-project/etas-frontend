//! The link changes type arenas, invocation proofs and their origins. Keep those
//! changes, reattaching them to the exact caller and SDK HIR on a later run.
use super::instantiation::{NativeInstantiation, NativeInstantiationPlan};
use crate::{
    CheckedProgram, CheckedProgramData, StandardLibrary,
    code::definition::{ForeignIdentities, ForeignOrigins, ForeignOwner},
};
use etas_utils::ProfileHandle;
use serde::{Deserialize, Serialize};
use std::{collections::HashMap, sync::Arc};

#[derive(Serialize, Deserialize)]
struct Revision {
    sdk: bool,
    store: Option<usize>,
    instances: Option<Vec<NativeInstantiation>>,
    types: Option<usize>,
    effects: Option<Arc<etas_effects::EffectRegistry>>,
    origins: ForeignOrigins,
    identities: ForeignIdentities,
}

// These are exactly the declaration tables extended by the foreign type graph.
// Expression and HIR facts stay shared with the original checked program.
#[derive(Serialize, Deserialize)]
struct Declarations {
    generics: HashMap<etas_types::TypeId, Vec<etas_types::CallableGenericParam>>,
    enums: etas_types::facts::EnumLayouts,
    canonical: etas_types::facts::CanonicalSpecFacts,
    standard: Vec<etas_types::facts::CheckedStdSpecImplFact>,
    checked: Vec<etas_types::facts::specs::CheckedSpecImplementationFact>,
    methods: MethodTable,
}

#[derive(Serialize, Deserialize)]
enum MethodTable {
    Inherit,
    Append(Vec<etas_types::method::MethodSignatureFact>),
    Replace(Arc<etas_types::method::MethodIndex>),
    Packed(Vec<u8>),
}

impl MethodTable {
    fn capture(
        base: &Arc<etas_types::method::MethodIndex>,
        linked: &Arc<etas_types::method::MethodIndex>,
        archive: Option<&ProfileHandle>,
    ) -> Option<Self> {
        if Arc::ptr_eq(base, linked) {
            return Some(Self::Inherit);
        }
        if let Some(profile) = archive {
            return Some(Self::Packed(crate::run_cache::pack_method_index(
                linked, profile,
            )?));
        }
        let mut entries = linked.entries();
        if base.entries().all(|method| entries.next() == Some(method)) {
            Some(Self::Append(entries.cloned().collect()))
        } else {
            // Foreign catalogs may refer to a revision older than the entry.
            Some(Self::Replace(linked.clone()))
        }
    }
}

#[derive(Serialize, Deserialize)]
enum StoredTypes {
    Full(Arc<etas_types::TypeStore>),
    Prefix {
        sdk: bool,
        len: usize,
    },
    // Keep the old discriminants readable. The authenticated link key binds
    // this suffix to this exact checked caller/SDK, never just an arena length.
    Append {
        sdk: bool,
        base_len: usize,
        rows: Vec<AppendedType>,
    },
}

#[derive(Serialize, Deserialize)]
enum AppendedType {
    Structural(etas_types::Type),
    Nominal(etas_code::DefinitionKey, etas_types::Type),
    Parameter(etas_types::ty::CanonicalTypeParameterIdentity, String),
}

impl StoredTypes {
    fn capture(
        sdk: bool,
        base: &etas_types::TypeStore,
        store: &Arc<etas_types::TypeStore>,
    ) -> Self {
        if store.is_checked_prefix_of(base) {
            return Self::Prefix {
                sdk,
                len: store.len(),
            };
        }
        if store.len() <= base.len() || !base.is_checked_prefix_of(store) {
            return Self::Full(store.clone());
        }
        // Index directly into the appended slots. Iterating from slot zero
        // would fault every type page of a large sparse SDK during caching.
        let mut rows = Vec::with_capacity(store.len() - base.len());
        for slot in base.len()..store.len() {
            let id = etas_types::TypeId(slot as u32);
            let Some(ty) = store.get(id) else {
                return Self::Full(store.clone());
            };
            rows.push(if let Some(key) = store.nominal_identity(id) {
                AppendedType::Nominal(key.clone(), ty.clone())
            } else if let Some(key) = store.parameter_identity(id) {
                let etas_types::Type::Named(name) = ty else {
                    return Self::Full(store.clone());
                };
                AppendedType::Parameter(key.clone(), name.name.clone())
            } else {
                AppendedType::Structural(ty.clone())
            });
        }
        Self::Append {
            sdk,
            base_len: base.len(),
            rows,
        }
    }

    fn restore(
        self,
        caller: &CheckedProgramData,
        sdk: &CheckedProgram,
    ) -> Option<Arc<etas_types::TypeStore>> {
        let base = |library| {
            if library {
                &sdk.type_store
            } else {
                &caller.type_store
            }
        };
        match self {
            Self::Full(store) => Some(store),
            Self::Prefix { sdk, len } => {
                let owner = base(sdk);
                if len == owner.len() {
                    Some(owner.clone())
                } else {
                    Some(Arc::new(owner.checked_prefix(len)?))
                }
            }
            Self::Append {
                sdk,
                base_len,
                rows,
            } => {
                let owner = base(sdk);
                if owner.len() != base_len {
                    return None;
                }
                let mut interner = etas_types::TypeInterner::from_checked_store(owner);
                for (offset, row) in rows.into_iter().enumerate() {
                    let id = match row {
                        AppendedType::Structural(ty) => interner.intern(ty),
                        AppendedType::Nominal(key, ty) => {
                            interner.intern_canonical_nominal(key, ty).ok()?
                        }
                        AppendedType::Parameter(key, name) => {
                            interner.intern_canonical_parameter(key, name).ok()?
                        }
                    };
                    if id.0 as usize != base_len + offset {
                        return None;
                    }
                }
                Some(Arc::new(interner.into_store()))
            }
        }
    }
}

#[derive(Default, Serialize, Deserialize)]
pub(crate) struct LinkImage {
    stores: Vec<StoredTypes>,
    declarations: Vec<Declarations>,
    nodes: Vec<Revision>,
    caller: usize,
    library: usize,
}

#[derive(Default)]
struct Owners {
    revisions: HashMap<*const CheckedProgramData, usize>,
    stores: HashMap<*const etas_types::TypeStore, usize>,
    declarations: HashMap<*const etas_types::TypeFacts, usize>,
}

impl LinkImage {
    pub(crate) fn capture(
        caller: &CheckedProgramData,
        sdk: &CheckedProgram,
        linked_caller: &CheckedProgramData,
        linked_sdk: &CheckedProgram,
        archive: Option<&ProfileHandle>,
    ) -> Option<Self> {
        let mut image = Self::default();
        let mut known = Owners::default();
        image.caller = image.record(
            &Arc::new(linked_caller.clone()),
            caller,
            sdk,
            &mut known,
            archive,
        )?;
        image.library = image.record(linked_sdk, caller, sdk, &mut known, archive)?;
        Some(image)
    }
    fn record(
        &mut self,
        program: &CheckedProgram,
        caller: &CheckedProgramData,
        sdk: &CheckedProgram,
        known: &mut Owners,
        archive: Option<&ProfileHandle>,
    ) -> Option<usize> {
        let ptr = Arc::as_ptr(program);
        if let Some(&index) = known.revisions.get(&ptr) {
            return Some(index);
        }
        let is_sdk = Arc::ptr_eq(program.hir.shared_program(), sdk.hir.shared_program());
        if !is_sdk && !Arc::ptr_eq(program.hir.shared_program(), caller.hir.shared_program()) {
            return None;
        }
        let base = if is_sdk { sdk.as_ref() } else { caller };
        let origins = program.foreign_type_bindings.origins(|owner, slot| {
            let id = self.record(owner.program.as_ref()?, caller, sdk, known, archive)?;
            owner.record(slot, &mut self.nodes[id].identities)?;
            Some(id)
        })?;
        let facts = &program.types;
        let types = if Arc::ptr_eq(facts, &base.types) {
            None
        } else {
            let index = match known.declarations.entry(Arc::as_ptr(facts)) {
                std::collections::hash_map::Entry::Occupied(entry) => *entry.get(),
                std::collections::hash_map::Entry::Vacant(entry) => {
                    let index = self.declarations.len();
                    self.declarations.push(Declarations {
                        generics: facts.type_generics.clone(),
                        enums: facts.enum_layouts.clone(),
                        canonical: facts.canonical_specs.clone(),
                        standard: facts.std_spec_impls.clone(),
                        checked: facts.checked_spec_impls.clone(),
                        methods: MethodTable::capture(
                            &base.types.methods,
                            &facts.methods,
                            archive,
                        )?,
                    });
                    *entry.insert(index)
                }
            };
            Some(index)
        };
        let store = (!Arc::ptr_eq(&program.type_store, &base.type_store)).then(|| {
            *known
                .stores
                .entry(Arc::as_ptr(&program.type_store))
                .or_insert_with(|| {
                    let store = &program.type_store;
                    self.stores
                        .push(StoredTypes::capture(is_sdk, &base.type_store, store));
                    self.stores.len() - 1
                })
        });
        let index = self.nodes.len();
        self.nodes.push(Revision {
            sdk: is_sdk,
            store,
            instances: (!Arc::ptr_eq(&program.native_instantiations, &base.native_instantiations))
                .then(|| program.native_instantiations.instances().to_vec()),
            types,
            effects: (!Arc::ptr_eq(&program.effect_registry, &base.effect_registry))
                .then(|| program.effect_registry.clone()),
            origins,
            identities: Default::default(),
        });
        known.revisions.insert(ptr, index);
        Some(index)
    }
    pub(crate) fn restore(
        self,
        caller: &CheckedProgramData,
        sdk: &CheckedProgram,
        omit_method_indexes: bool,
        profile: &ProfileHandle,
    ) -> Option<(CheckedProgramData, CheckedProgram)> {
        let mut revisions: Vec<Arc<ForeignOwner>> = Vec::with_capacity(self.nodes.len());
        // HIR clones used in foreign method proofs share the exact TypeFacts
        // and TypeStore allocations with their live caller.
        let mut declarations: Vec<_> = self.declarations.into_iter().map(Some).collect();
        let mut restored = HashMap::<usize, Arc<etas_types::TypeFacts>>::new();
        let stores = self
            .stores
            .into_iter()
            .map(|store| store.restore(caller, sdk))
            .collect::<Option<Vec<_>>>()?;
        for node in self.nodes {
            let mut program = if node.sdk { sdk.as_ref() } else { caller }.clone();
            if node.sdk {
                program.toolchain_base = caller.toolchain_base.clone();
            }
            if let Some(store) = node.store {
                program.type_store = stores.get(store)?.clone();
            }
            if let Some(instances) = node.instances {
                let mut plan = NativeInstantiationPlan::default();
                for instance in instances {
                    plan.push(instance);
                }
                program.native_instantiations = Arc::new(plan);
            }
            if let Some(id) = node.types {
                if let Some(facts) = restored.get(&id) {
                    program.types = facts.clone();
                } else {
                    let data = declarations.get_mut(id)?.take()?;
                    let mut facts = program.types.as_ref().clone();
                    facts.type_generics = data.generics;
                    facts.enum_layouts = data.enums;
                    facts.canonical_specs = data.canonical;
                    facts.std_spec_impls = data.standard;
                    facts.checked_spec_impls = data.checked;
                    match data.methods {
                        MethodTable::Inherit => {}
                        MethodTable::Replace(methods) => facts.methods = methods,
                        MethodTable::Append(methods) => {
                            facts.methods = Arc::new(
                                facts
                                    .methods
                                    .with_additional_declarations(&program.type_store, methods),
                            )
                        }
                        MethodTable::Packed(packed) if omit_method_indexes => {
                            profile.counter(
                                "run.skipped_linked_method_index_bytes",
                                packed.len() as u64,
                            );
                        }
                        MethodTable::Packed(packed) => {
                            facts.methods = crate::run_cache::unpack_method_index(&packed)?;
                        }
                    }
                    program.types = Arc::new(facts);
                    restored.insert(id, program.types.clone());
                }
                program.reflection_targets =
                    program.reflection_targets.with_types(program.types.clone());
            }
            if let Some(effects) = node.effects {
                program.effect_registry = effects;
            }
            program.foreign_type_bindings =
                Arc::new(node.origins.bind(|id| revisions.get(id).cloned())?);
            revisions.push(ForeignOwner::restored(Arc::new(program), node.identities));
        }
        Some((
            revisions
                .get(self.caller)?
                .program
                .as_ref()?
                .as_ref()
                .clone(),
            revisions.get(self.library)?.program.clone()?,
        ))
    }
}

impl StandardLibrary {
    fn restore_link(
        self: &Arc<Self>,
        consumer: &mut CheckedProgramData,
        bytes: &[u8],
    ) -> Option<Arc<Self>> {
        let (image, used) = bincode::serde::decode_from_slice::<LinkImage, _>(
            bytes,
            bincode::config::standard().with_limit::<536870912>(),
        )
        .ok()?;
        if used != bytes.len() {
            return None;
        }
        let (owner, program) = image.restore(consumer, &self.program, false, &self.profile)?;
        *consumer = owner;
        Some(Arc::new(Self {
            program,
            ..self.as_ref().clone()
        }))
    }
    pub(crate) fn link_for_execution(
        self: &Arc<Self>,
        consumer: &mut CheckedProgramData,
        transient_fir: bool,
    ) -> Result<Arc<Self>, String> {
        let _link = self.profile.span("std.consumer.link_for_execution", "std");
        let Some(cache) = &self.run_cache else {
            self.materialize_public_abis(consumer)?;
            return self.for_consumer(consumer, transient_fir);
        };
        {
            let _span = self.profile.span("std.consumer.restore_link", "std");
            if let Some(bytes) = cache.read_link()
                && let Some(library) = self.restore_link(consumer, &bytes)
            {
                cache.bind_link(&bytes);
                self.profile.counter("std.consumer.link_cache_hit", 1);
                return Ok(library);
            }
        }
        self.profile.counter("std.consumer.link_cache_hit", 0);
        let before = consumer.clone();
        self.materialize_public_abis(consumer)?;
        let linked = self.for_consumer(consumer, false)?;
        if cache.can_write() {
            let _span = self.profile.span("std.consumer.store_link", "std");
            if let Some(image) =
                LinkImage::capture(&before, &self.program, consumer, &linked.program, None)
                && let Ok(bytes) = bincode::serde::encode_to_vec(image, bincode::config::standard())
            {
                cache.bind_link(&bytes);
                cache.write_link(&bytes);
            }
        }
        Ok(linked)
    }
}
