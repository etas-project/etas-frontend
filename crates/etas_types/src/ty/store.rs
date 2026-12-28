use std::{
    collections::{BTreeMap, HashMap},
    hash::{Hash, Hasher},
    sync::Arc,
};

use serde::{Deserialize, Serialize, ser::SerializeSeq};

use super::{PrimitiveType, Type, TypeId};

#[path = "revision_pages.rs"]
mod revision_pages;
#[path = "store_specializations.rs"]
mod specializations;
#[path = "store_pages.rs"]
mod store_pages;
use revision_pages::LocalTypes;
use specializations::Specializations;
use store_pages::SdkTypePages;

/// A frozen, indexed type universe. Body stores append after this shared prefix.
#[derive(Clone, Debug, etas_core::RetainedSize)]
pub struct SharedTypeBase(Arc<FrozenTypes>);

#[derive(Debug, etas_core::RetainedSize)]
struct FrozenTypes {
    types: Vec<Type>,
    ids: StructuralIndex,
    nominal_identities: BTreeMap<TypeId, etas_code::DefinitionKey>,
    parameter_identities: BTreeMap<TypeId, CanonicalTypeParameterIdentity>,
    parameter_ids: HashMap<CanonicalTypeParameterIdentity, TypeId>,
    identity: TypeBaseId,
}

#[derive(
    Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub struct TypeBaseId(pub [u8; 32]);

#[derive(
    Clone,
    Debug,
    PartialEq,
    Eq,
    PartialOrd,
    Ord,
    Hash,
    serde::Serialize,
    serde::Deserialize,
    etas_core::RetainedSize,
)]
pub struct CanonicalTypeParameterIdentity {
    owner: etas_code::descriptor::GenericOwner,
    index: u32,
}

impl CanonicalTypeParameterIdentity {
    pub fn new(owner: etas_code::DefinitionKey, index: u32) -> Result<Self, &'static str> {
        if !matches!(
            owner.kind(),
            etas_code::DefinitionKind::Type
                | etas_code::DefinitionKind::Spec
                | etas_code::DefinitionKind::Agent
        ) {
            return Err("type parameter owner is not a type, spec or agent declaration");
        }
        Self::new_scoped(
            etas_code::descriptor::GenericOwner::Declaration(owner),
            index,
        )
    }

    pub fn new_scoped(
        owner: etas_code::descriptor::GenericOwner,
        index: u32,
    ) -> Result<Self, &'static str> {
        let identity = Self { owner, index };
        if !identity.valid_owner() {
            return Err("invalid canonical generic owner");
        }
        Ok(identity)
    }

    pub fn owner(&self) -> &etas_code::descriptor::GenericOwner {
        &self.owner
    }
    pub fn index(&self) -> u32 {
        self.index
    }

    fn valid_owner(&self) -> bool {
        self.owner.is_portable_parameter_owner()
    }
}

pub(crate) enum TypeBaseBuildError {
    TypeLimit { limit: usize },
    Interrupted(etas_utils::PipelineInterruption),
}

struct TypeHash(blake3::Hasher);
impl Hasher for TypeHash {
    fn write(&mut self, bytes: &[u8]) {
        self.0.update(bytes);
    }
    fn finish(&self) -> u64 {
        u64::from_le_bytes(
            self.0.finalize().as_bytes()[..8]
                .try_into()
                .expect("eight bytes"),
        )
    }
}

impl Serialize for SharedTypeBase {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        TypeStore::with_base(self.clone()).serialize(serializer)
    }
}
impl<'de> Deserialize<'de> for SharedTypeBase {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        TypeStore::deserialize(deserializer).map(Self::new)
    }
}

impl SharedTypeBase {
    pub fn new(mut store: TypeStore) -> Self {
        store.finish_specializations();
        if let Some(base) = store.unchanged_base() {
            return base.clone();
        }
        let nominal_identities = store.nominal_identities();
        let parameter_identities = store.parameter_identities();
        let types = if store.base.is_none() {
            store.take_local_types()
        } else {
            store.iter().map(|(_, ty)| ty.clone()).collect()
        };
        let mut ids = StructuralIndex::with_capacity(types.len());
        for (index, ty) in types.iter().enumerate() {
            let id = TypeId(index as u32);
            if !nominal_identities.contains_key(&id) && !parameter_identities.contains_key(&id) {
                ids.insert(type_hash(ty), id, |slot| &types[slot.0 as usize]);
            }
        }
        let mut hash = TypeHash(blake3::Hasher::new_derive_key("etas.type-base.v1"));
        types.hash(&mut hash);
        nominal_identities.hash(&mut hash);
        parameter_identities.hash(&mut hash);
        let identity = TypeBaseId(*hash.0.finalize().as_bytes());
        let parameter_ids = parameter_identities
            .iter()
            .map(|(id, key)| (key.clone(), *id))
            .collect();
        Self(Arc::new(FrozenTypes {
            types,
            ids,
            nominal_identities,
            parameter_identities,
            parameter_ids,
            identity,
        }))
    }

    pub(crate) fn new_controlled(
        mut store: TypeStore,
        max_types: usize,
        control: &dyn etas_utils::PipelineExecutionControl,
    ) -> Result<Self, TypeBaseBuildError> {
        store.finish_specializations();
        control
            .checkpoint()
            .map_err(TypeBaseBuildError::Interrupted)?;
        if store.len() > max_types {
            return Err(TypeBaseBuildError::TypeLimit { limit: max_types });
        }
        if let Some(base) = store.unchanged_base() {
            return Ok(base.clone());
        }
        let mut types = Vec::with_capacity(store.len());
        let mut nominal_identities = BTreeMap::new();
        let mut parameter_identities = BTreeMap::new();
        for (id, ty) in store.iter() {
            control
                .checkpoint()
                .map_err(TypeBaseBuildError::Interrupted)?;
            types.push(ty.clone());
            if let Some(identity) = store.nominal_identity(id) {
                nominal_identities.insert(id, identity.clone());
            }
            if let Some(identity) = store.parameter_identity(id) {
                parameter_identities.insert(id, identity.clone());
            }
        }
        let mut ids = StructuralIndex::with_capacity(types.len());
        for (index, ty) in types.iter().enumerate() {
            control
                .checkpoint()
                .map_err(TypeBaseBuildError::Interrupted)?;
            let id = TypeId(index as u32);
            if !nominal_identities.contains_key(&id) && !parameter_identities.contains_key(&id) {
                ids.insert(type_hash(ty), id, |slot| &types[slot.0 as usize]);
            }
        }
        let mut hash = TypeHash(blake3::Hasher::new_derive_key("etas.type-base.v1"));
        types.len().hash(&mut hash);
        for ty in &types {
            control
                .checkpoint()
                .map_err(TypeBaseBuildError::Interrupted)?;
            ty.hash(&mut hash);
        }
        nominal_identities.len().hash(&mut hash);
        for entry in &nominal_identities {
            control
                .checkpoint()
                .map_err(TypeBaseBuildError::Interrupted)?;
            entry.hash(&mut hash);
        }
        parameter_identities.len().hash(&mut hash);
        for entry in &parameter_identities {
            control
                .checkpoint()
                .map_err(TypeBaseBuildError::Interrupted)?;
            entry.hash(&mut hash);
        }
        control
            .checkpoint()
            .map_err(TypeBaseBuildError::Interrupted)?;
        let identity = TypeBaseId(*hash.0.finalize().as_bytes());
        let parameter_ids = parameter_identities
            .iter()
            .map(|(id, key)| (key.clone(), *id))
            .collect();
        Ok(Self(Arc::new(FrozenTypes {
            types,
            ids,
            nominal_identities,
            parameter_identities,
            parameter_ids,
            identity,
        })))
    }

    pub fn len(&self) -> usize {
        self.0.types.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.types.is_empty()
    }

    pub fn ptr_eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }

    pub fn identity(&self) -> TypeBaseId {
        self.0.identity
    }
}

#[derive(Debug, Default, etas_core::RetainedSize)]
pub struct TypeStore {
    checked_lookup: CheckedTypeLookup,
    specializations: Option<Box<Specializations>>,
    base: Option<SharedTypeBase>,
    types: LocalTypes,
    sdk: Option<Arc<SdkTypePages>>,
    nominal_identities: Arc<BTreeMap<TypeId, etas_code::DefinitionKey>>,
    parameter_identities: Arc<BTreeMap<TypeId, CanonicalTypeParameterIdentity>>,
    parameter_ids: Arc<HashMap<CanonicalTypeParameterIdentity, TypeId>>,
}

/// Shared only by clones of this arena. Structural mutation invalidates the
/// local handle. In-flight Effect substitutions have a separate suffix.
#[derive(Clone, Debug, Default)]
struct CheckedTypeLookup(std::sync::OnceLock<Arc<TypePrefixIndex>>);

impl etas_core::memory::RetainedSize for CheckedTypeLookup {
    fn visit_retained<'a>(&'a self, visitor: &mut etas_core::memory::MemoryVisitor<'a>) {
        if let Some(index) = self.0.get() {
            visitor.visit_shared_arc(index);
        }
    }
}

/// Program-local lookup only. Hash collisions are resolved by full Type equality.
/// The index borrows no mutable interner and does not copy aggregate type nodes.
#[derive(Debug)]
pub struct TypeLookupIndex {
    prefix: Arc<TypePrefixIndex>,
    materializing: bool,
    appended: std::sync::Mutex<(usize, HashMap<Type, TypeId>)>,
}

#[derive(Debug, Clone, Default, etas_core::RetainedSize)]
struct TypePrefixIndex {
    // One immutable index for the common prefix, plus private suffix maps.
    // Never retain the checked program or a chain of historical revisions.
    inherited: Option<Arc<TypePrefixIndex>>,
    base: Option<SharedTypeBase>,
    local_types: StructuralIndex,
    indexed_len: usize,
}

/// Structural keys borrow the type payload from the owning arena. Hashes
/// select candidate slots only. Canonical declarations use separate identities.
#[derive(Debug, Clone, Default, etas_core::RetainedSize)]
struct StructuralIndex {
    first: HashMap<u64, TypeId>,
    collisions: HashMap<u64, Vec<TypeId>>,
}

impl TypeLookupIndex {
    pub fn new(store: &TypeStore) -> Self {
        Self {
            prefix: store
                .checked_lookup
                .0
                .get_or_init(|| Arc::new(TypePrefixIndex::new(store)))
                .clone(),
            materializing: false,
            appended: Default::default(),
        }
    }

    /// Share the frozen index with substitutions that validate callable
    /// signatures and host values in the same checked program.
    pub fn for_checked(store: &TypeStore) -> Self {
        Self::new(store)
    }

    /// Only the Effect inference index can publish checked structural substitutions.
    pub fn for_substitutions(store: &TypeStore) -> Self {
        let mut lookup = Self::new(store);
        lookup.materializing = store.specializations.is_some();
        lookup
    }

    pub(super) fn resolve_substitution(&self, store: &TypeStore, ty: &Type) -> Option<TypeId> {
        if let Some(id) = self.get(store, ty) {
            return Some(id);
        }
        if !self.materializing {
            return None;
        }
        let session = store.specializations.as_ref()?;
        let ty = canonical_type(ty.clone());
        let _writer = session.writer.lock().unwrap();
        self.get(store, &ty).or_else(|| {
            let offset = session.push(ty)?;
            Some(TypeId((store.prefix_len() + offset) as u32))
        })
    }

    /// Extend the index after interning new types in the same store. Indexed
    /// types, including their canonical identities, must remain unchanged.
    pub fn include_appended_types(&mut self, store: &TypeStore) {
        if self.prefix.indexed_len < store.len() {
            if Arc::get_mut(&mut self.prefix).is_none() && self.prefix.inherited.is_none() {
                self.prefix = Arc::new(TypePrefixIndex::extend(self.prefix.clone()));
            }
            Arc::make_mut(&mut self.prefix).include_appended_types(store);
        }
    }

    pub fn get(&self, store: &TypeStore, ty: &Type) -> Option<TypeId> {
        if let Some(id) = self.prefix.get(store, ty) {
            return Some(id);
        }
        let session = store.specializations.as_ref()?;
        let mut appended = self.appended.lock().unwrap();
        let (indexed, ids) = &mut *appended;
        let prefix = store.prefix_len();
        let end = prefix + session.len();
        for index in (*indexed).max(prefix)..end {
            ids.insert(
                session.get(index - prefix).unwrap().clone(),
                TypeId(index as u32),
            );
        }
        *indexed = end;
        ids.get(ty).copied()
    }
}

impl TypePrefixIndex {
    fn new(store: &TypeStore) -> Self {
        let mut index = Self {
            inherited: None,
            base: store.base.clone(),
            local_types: StructuralIndex::with_capacity(store.len() - store.frozen_len()),
            indexed_len: store.frozen_len(),
        };
        index.include_appended_types(store);
        index
    }

    fn extend(index: Arc<Self>) -> Self {
        if index.inherited.is_some() || Arc::strong_count(&index) == 1 {
            return Arc::unwrap_or_clone(index);
        }
        Self {
            base: index.base.clone(),
            indexed_len: index.indexed_len,
            inherited: Some(index),
            ..Default::default()
        }
    }

    fn include_appended_types(&mut self, store: &TypeStore) {
        let end = store.prefix_len();
        for index in self.indexed_len..end {
            let id = TypeId(index as u32);
            if store.nominal_identity(id).is_some() || store.parameter_identity(id).is_some() {
                continue;
            }
            let ty = store.get(id).expect("type index in the store");
            let key = type_hash(ty);
            self.insert(store, key, id);
        }
        self.indexed_len = end;
    }

    fn get(&self, store: &TypeStore, ty: &Type) -> Option<TypeId> {
        self.lookup_or_hash(store, ty).ok()
    }

    // Solving a lambda row in place can make its local type equal to a frozen
    // signature. Both materialization and checked lookup must pick the first ID.
    // On a miss, return the local hash for insertion.
    fn lookup_or_hash(&self, store: &TypeStore, ty: &Type) -> Result<TypeId, u64> {
        let key = type_hash(ty);
        // Binding can shadow a structural entry in an immutable directory.
        // Check the current revision while probing, so an equal later
        // structural slot can still be selected.
        let unbound = |id: TypeId| {
            !matches!(ty, Type::Nominal(_) | Type::Enum(_))
                || !store.nominal_identities.contains_key(&id)
        };
        if let Some(base) = &self.base
            && let Some(id) = base.0.ids.get(key, ty, |id| {
                unbound(id)
                    .then(|| base.0.types.get(id.0 as usize))
                    .flatten()
            })
        {
            return Ok(id);
        }
        if let Some(id) = store
            .sdk
            .as_ref()
            .and_then(|sdk| sdk.lookup(key, ty, unbound))
        {
            return Ok(id);
        }
        self.local(store, ty, key).ok_or(key)
    }

    fn local(&self, store: &TypeStore, ty: &Type, key: u64) -> Option<TypeId> {
        if let Some(id) = self
            .inherited
            .as_ref()
            .and_then(|prefix| prefix.local(store, ty, key))
        {
            return Some(id);
        }
        self.local_types.get(key, ty, |id| store.get(id))
    }

    fn insert(&mut self, store: &TypeStore, key: u64, id: TypeId) {
        self.local_types
            .insert(key, id, |slot| store.get(slot).expect("indexed type slot"));
    }

    fn remove(&mut self, key: u64, id: TypeId) {
        if let Some(prefix) = &mut self.inherited
            && (id.0 as usize) < prefix.indexed_len
        {
            Arc::make_mut(prefix).remove(key, id);
            return;
        }
        self.local_types.remove(key, id);
    }
}

impl StructuralIndex {
    fn with_capacity(capacity: usize) -> Self {
        Self {
            first: HashMap::with_capacity(capacity),
            collisions: HashMap::new(),
        }
    }

    fn get<'a>(
        &self,
        key: u64,
        ty: &Type,
        get: impl Fn(TypeId) -> Option<&'a Type>,
    ) -> Option<TypeId> {
        let first = *self.first.get(&key)?;
        if get(first) == Some(ty) {
            return Some(first);
        }
        self.collisions
            .get(&key)?
            .iter()
            .copied()
            .find(|id| get(*id) == Some(ty))
    }

    fn insert<'a>(&mut self, key: u64, id: TypeId, get: impl Fn(TypeId) -> &'a Type) {
        match self.first.entry(key) {
            std::collections::hash_map::Entry::Vacant(entry) => {
                entry.insert(id);
            }
            std::collections::hash_map::Entry::Occupied(first) => {
                // Preserve the first structural ID, even if a restored
                // archive contains the same type more than once.
                let ty = get(id);
                if get(*first.get()) != ty {
                    let collisions = self.collisions.entry(key).or_default();
                    if !collisions.iter().any(|other| get(*other) == ty) {
                        collisions.push(id);
                    }
                }
            }
        }
    }

    fn remove(&mut self, key: u64, id: TypeId) {
        if self.first.get(&key) == Some(&id) {
            if let Some(next) = self.collisions.get_mut(&key).and_then(Vec::pop) {
                self.first.insert(key, next);
            } else {
                self.first.remove(&key);
            }
        } else if let Some(ids) = self.collisions.get_mut(&key) {
            ids.retain(|other| *other != id);
        }
    }
}

fn type_hash(ty: &Type) -> u64 {
    let mut hash = std::collections::hash_map::DefaultHasher::new();
    ty.hash(&mut hash);
    hash.finish()
}

fn identity_matches_type(identity: &etas_code::DefinitionKey, ty: &Type) -> bool {
    match ty {
        Type::Nominal(_) => matches!(
            identity.kind(),
            etas_code::DefinitionKind::Type | etas_code::DefinitionKind::Agent
        ),
        Type::Enum(_) => identity.kind() == etas_code::DefinitionKind::Type,
        _ => false,
    }
}

impl Clone for TypeStore {
    fn clone(&self) -> Self {
        let mut types = self.types.clone();
        types.extend(self.derived_types().cloned());
        Self {
            checked_lookup: if self.specializations.is_none() {
                self.checked_lookup.clone()
            } else {
                Default::default()
            },
            specializations: None,
            types,
            sdk: self.sdk.clone(),
            base: self.base.clone(),
            nominal_identities: self.nominal_identities.clone(),
            parameter_identities: self.parameter_identities.clone(),
            parameter_ids: self.parameter_ids.clone(),
        }
    }
}

impl TypeStore {
    /// Look up a primitive in this checked program without adding a new type.
    pub fn checked_primitive(&self, primitive: PrimitiveType) -> Option<TypeId> {
        self.existing_structural_type(&Type::Primitive(primitive))
    }

    pub(super) fn existing_structural_type(&self, ty: &Type) -> Option<TypeId> {
        match self.checked_lookup.0.get() {
            Some(index) if self.specializations.is_none() => index.get(self, ty),
            _ if self.sdk.is_some() => TypeLookupIndex::for_checked(self).get(self, ty),
            _ => self.iter().find_map(|(id, candidate)| {
                (candidate == ty
                    && self.nominal_identity(id).is_none()
                    && self.parameter_identity(id).is_none())
                .then_some(id)
            }),
        }
    }

    pub(crate) fn begin_specializations(&mut self, limit: usize) {
        assert!(self.specializations.is_none());
        self.specializations = Some(Box::new(Specializations::new(
            limit.min(u32::MAX as usize - self.len()),
        )));
    }

    pub(crate) fn finish_specializations(&mut self) {
        if let Some(derived) = self.specializations.take() {
            self.types
                .extend((0..derived.len()).map(|i| derived.get(i).unwrap().clone()));
            if derived.len() > 0
                && let Some(index) = self.checked_lookup.0.take()
            {
                let mut index = TypePrefixIndex::extend(index);
                index.include_appended_types(self);
                self.checked_lookup.0 = Arc::new(index).into();
            }
        }
    }

    fn prefix_len(&self) -> usize {
        self.frozen_len() + self.types.len()
    }

    #[inline]
    fn frozen_len(&self) -> usize {
        self.base_len() + self.sdk.as_ref().map_or(0, |sdk| sdk.len())
    }

    fn derived_types(&self) -> impl Iterator<Item = &Type> {
        self.specializations.iter().flat_map(|types| {
            (0..types.len()).map(|i| types.get(i).expect("published specialization"))
        })
    }

    pub fn new() -> Self {
        Self::default()
    }

    fn unchanged_base(&self) -> Option<&SharedTypeBase> {
        self.base.as_ref().filter(|_| {
            self.types.is_empty()
                && self.sdk.is_none()
                && self.nominal_identities.is_empty()
                && self.parameter_identities.is_empty()
        })
    }

    pub fn with_base(base: SharedTypeBase) -> Self {
        Self {
            base: Some(base),
            ..Default::default()
        }
    }

    /// Whether every type and canonical identity in this revision is an
    /// unchanged prefix of another checked revision.
    pub fn is_checked_prefix_of(&self, owner: &Self) -> bool {
        if self.len() > owner.len() {
            return false;
        }
        let first = match (&self.sdk, &owner.sdk) {
            (Some(left), Some(right)) if left.shares_catalog(right) => {
                let end = TypeId(left.len() as u32);
                if !self
                    .nominal_identities
                    .range(..end)
                    .eq(owner.nominal_identities.range(..end))
                    || !self
                        .parameter_identities
                        .range(..end)
                        .eq(owner.parameter_identities.range(..end))
                {
                    return false;
                }
                left.len()
            }
            _ => 0,
        };
        (first..self.len()).all(|index| {
            let id = TypeId(index as u32);
            self.get(id) == owner.get(id)
                && self.nominal_identity(id) == owner.nominal_identity(id)
                && self.parameter_identity(id) == owner.parameter_identity(id)
        })
    }

    /// Restore the exact TypeId range referenced by a checked link image.
    pub fn checked_prefix(self: &Arc<Self>, len: usize) -> Option<Self> {
        if len > self.len() {
            return None;
        }
        if self.base.is_none() && len == self.prefix_len() && self.specializations.is_none() {
            return Some((**self).clone());
        }
        let mut store = Self::default();
        if self.base.is_none() && len >= self.frozen_len() && len <= self.prefix_len() {
            store.sdk = self.sdk.clone();
            store.types = self.types.prefix(len - self.frozen_len());
        } else {
            store.types = self.iter().take(len).map(|(_, ty)| ty.clone()).collect();
        }
        let end = TypeId(len as u32);
        for (id, key) in self
            .base
            .iter()
            .flat_map(|base| base.0.nominal_identities.range(..end))
            .chain(self.nominal_identities.range(..end))
        {
            Arc::make_mut(&mut store.nominal_identities).insert(*id, key.clone());
        }
        for (id, key) in self
            .base
            .iter()
            .flat_map(|base| base.0.parameter_identities.range(..end))
            .chain(self.parameter_identities.range(..end))
        {
            Arc::make_mut(&mut store.parameter_identities).insert(*id, key.clone());
            Arc::make_mut(&mut store.parameter_ids).insert(key.clone(), *id);
        }
        Some(store)
    }

    pub fn base(&self) -> Option<&SharedTypeBase> {
        self.base.as_ref()
    }

    /// Canonical identities are descriptive checked-type data, not execution
    /// or visibility authority. The caller must separately retain its proof.
    pub fn nominal_identity(&self, id: TypeId) -> Option<&etas_code::DefinitionKey> {
        self.nominal_identities
            .get(&id)
            .or_else(|| self.base.as_ref()?.0.nominal_identities.get(&id))
    }

    fn nominal_identities(&self) -> BTreeMap<TypeId, etas_code::DefinitionKey> {
        let mut identities = self
            .base
            .as_ref()
            .map(|base| base.0.nominal_identities.clone())
            .unwrap_or_default();
        identities.extend(
            self.nominal_identities
                .iter()
                .map(|(id, key)| (*id, key.clone())),
        );
        identities
    }

    /// Sparse binder directory in stable TypeId order, including inherited slots.
    pub fn checked_parameters(
        &self,
    ) -> impl Iterator<Item = (TypeId, &CanonicalTypeParameterIdentity)> {
        self.base
            .iter()
            .flat_map(|base| &base.0.parameter_identities)
            .chain(self.parameter_identities.iter())
            .map(|(&id, identity)| (id, identity))
    }

    pub fn parameter_identity(&self, id: TypeId) -> Option<&CanonicalTypeParameterIdentity> {
        self.parameter_identities
            .get(&id)
            .or_else(|| self.base.as_ref()?.0.parameter_identities.get(&id))
    }

    pub fn canonical_parameter(&self, identity: &CanonicalTypeParameterIdentity) -> Option<TypeId> {
        self.parameter_ids
            .get(identity)
            .copied()
            .or_else(|| self.base.as_ref()?.0.parameter_ids.get(identity).copied())
    }

    fn parameter_identities(&self) -> BTreeMap<TypeId, CanonicalTypeParameterIdentity> {
        let mut identities = self
            .base
            .as_ref()
            .map(|base| base.0.parameter_identities.clone())
            .unwrap_or_default();
        identities.extend(
            self.parameter_identities
                .iter()
                .map(|(id, key)| (*id, key.clone())),
        );
        identities
    }

    /// Length of the checked prefix whose index is shared with another
    /// revision. No identity claim is made for the caller-specific suffix.
    pub fn shared_index_prefix_len(&self) -> usize {
        self.checked_lookup
            .0
            .get()
            .map_or(self.base_len(), |index| {
                if Arc::strong_count(index) > 1 {
                    index.indexed_len
                } else {
                    index
                        .inherited
                        .as_ref()
                        .map_or(self.base_len(), |base| base.indexed_len)
                }
            })
    }

    pub fn base_len(&self) -> usize {
        self.base.as_ref().map_or(0, SharedTypeBase::len)
    }

    pub fn len(&self) -> usize {
        self.prefix_len() + self.specializations.as_ref().map_or(0, |s| s.len())
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn intern(&mut self, ty: Type) -> TypeId {
        let id = TypeId(self.len() as u32);
        self.checked_lookup.0.take();
        self.types.push(canonical_type(ty));
        id
    }

    pub fn get(&self, id: TypeId) -> Option<&Type> {
        let index = id.0 as usize;
        if index < self.base_len() {
            self.base.as_ref()?.0.types.get(index)
        } else {
            if let Some(sdk) = &self.sdk
                && index < sdk.len()
            {
                return sdk.get(index);
            }
            let local = index - self.frozen_len();
            self.types.get(local).or_else(|| {
                self.specializations
                    .as_ref()?
                    .get(local.checked_sub(self.types.len())?)
            })
        }
    }

    pub fn iter(&self) -> impl Iterator<Item = (TypeId, &Type)> {
        self.base
            .iter()
            .flat_map(|base| base.0.types.iter())
            .chain(self.iter_local_types())
            .chain(self.derived_types())
            .enumerate()
            .map(|(index, ty)| (TypeId(index as u32), ty))
    }

    /// Solve local lambda row variables without changing their type graph IDs.
    /// Every enclosing function result and generic argument shares those IDs.
    pub(crate) fn resolve_lambda_effect_rows(
        &mut self,
        rows: &HashMap<String, super::EffectRowRef>,
    ) -> bool {
        let mut changed = false;
        for index in 0..self.types.len() {
            let Some(Type::Function(flow)) = self.types.get(index) else {
                continue;
            };
            let Some(row) = &flow.effects else { continue };
            if row.is_inferred_lambda()
                && let Some(solved) = row.tail.as_ref().and_then(|name| rows.get(name))
                && row != solved
            {
                let mut updated = flow.clone();
                updated.effects = Some(solved.clone());
                self.types.replace(index, Type::Function(updated));
                changed = true;
            }
        }
        if changed {
            self.checked_lookup.0.take();
        }
        changed
    }

    /// The local checked slots, without transient specializations.
    pub fn iter_local_types(&self) -> impl Iterator<Item = &Type> {
        self.sdk
            .iter()
            .flat_map(|sdk| sdk.iter())
            .chain(self.types.iter())
    }

    /// Contiguous compatibility view. Ordinary queries iterate the shared pages.
    pub fn local_types(&self) -> &[Type] {
        if self.sdk.is_none()
            && let Some(types) = self.types.single()
        {
            return types;
        }
        self.types
            .contiguous
            .get_or_init(|| self.iter_local_types().cloned().collect())
    }

    fn take_local_types(&mut self) -> Vec<Type> {
        if self.sdk.is_some() {
            return self.iter_local_types().cloned().collect();
        }
        std::mem::take(&mut self.types).into_vec()
    }

    pub fn into_local_parts(
        mut self,
    ) -> (
        Vec<Type>,
        BTreeMap<TypeId, etas_code::DefinitionKey>,
        BTreeMap<TypeId, CanonicalTypeParameterIdentity>,
    ) {
        self.finish_specializations();
        (
            self.take_local_types(),
            Arc::unwrap_or_clone(self.nominal_identities),
            Arc::unwrap_or_clone(self.parameter_identities),
        )
    }

    pub(crate) fn validate_local_parts(
        base: &SharedTypeBase,
        types: &[Type],
        nominal_identities: &BTreeMap<TypeId, etas_code::DefinitionKey>,
        parameter_identities: &BTreeMap<TypeId, CanonicalTypeParameterIdentity>,
    ) -> Result<(), &'static str> {
        let base_len = base.len();
        // Most body deltas only add structural types. Building sets of the
        // entire SDK's declaration and generic identities for every body
        // would turn a constant-size merge into work proportional to the SDK.
        let mut keys = std::collections::BTreeSet::new();
        if !nominal_identities.is_empty() {
            keys.extend(base.0.nominal_identities.values());
        }
        for (id, key) in nominal_identities {
            let local = (id.0 as usize).checked_sub(base_len);
            if !local
                .and_then(|index| types.get(index))
                .is_some_and(|ty| identity_matches_type(key, ty))
                || !keys.insert(key)
            {
                return Err("invalid or duplicate body nominal identity");
            }
        }
        let mut parameters = std::collections::HashSet::with_capacity(parameter_identities.len());
        for (id, key) in parameter_identities {
            let local = (id.0 as usize).checked_sub(base_len);
            if !key.valid_owner()
                || !matches!(local.and_then(|index| types.get(index)), Some(Type::Named(name)) if name.source_parameter.is_none())
                || base.0.parameter_ids.contains_key(key)
                || !parameters.insert(key)
                || nominal_identities.contains_key(id)
            {
                return Err("invalid or duplicate body parameter identity");
            }
        }
        Ok(())
    }

    pub fn with_local_parts(
        base: SharedTypeBase,
        types: Vec<Type>,
        nominal_identities: BTreeMap<TypeId, etas_code::DefinitionKey>,
        parameter_identities: BTreeMap<TypeId, CanonicalTypeParameterIdentity>,
    ) -> Result<Self, &'static str> {
        Self::validate_local_parts(&base, &types, &nominal_identities, &parameter_identities)?;
        let parameter_ids = parameter_identities
            .iter()
            .map(|(&id, key)| (key.clone(), id))
            .collect::<HashMap<_, _>>();
        Ok(Self {
            checked_lookup: Default::default(),
            specializations: None,
            base: Some(base),
            types: types.into_iter().map(canonical_type).collect(),
            sdk: None,
            nominal_identities: nominal_identities.into(),
            parameter_ids: parameter_ids.into(),
            parameter_identities: parameter_identities.into(),
        })
    }
}

// Complete outputs retain the flat wire format. Body artifacts serialize only
// their local segment and an explicit signature-base identity separately.
impl Serialize for TypeStore {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeStruct;
        struct Types<'a>(&'a TypeStore);
        impl Serialize for Types<'_> {
            fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
                let mut seq = serializer.serialize_seq(Some(self.0.len()))?;
                for (_, ty) in self.0.iter() {
                    seq.serialize_element(ty)?;
                }
                seq.end()
            }
        }
        let mut record = serializer.serialize_struct("TypeStore", 3)?;
        record.serialize_field("types", &Types(self))?;
        record.serialize_field("nominal_identities", &self.nominal_identities())?;
        record.serialize_field("parameter_identities", &self.parameter_identities())?;
        record.end()
    }
}

impl<'de> Deserialize<'de> for TypeStore {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        #[derive(Deserialize)]
        struct FlatStore {
            types: Vec<Type>,
            #[serde(default)]
            nominal_identities: BTreeMap<TypeId, etas_code::DefinitionKey>,
            #[serde(default)]
            parameter_identities: BTreeMap<TypeId, CanonicalTypeParameterIdentity>,
        }
        let flat = FlatStore::deserialize(deserializer)?;
        let mut keys = std::collections::BTreeSet::new();
        for (id, identity) in &flat.nominal_identities {
            if !flat
                .types
                .get(id.0 as usize)
                .is_some_and(|ty| identity_matches_type(identity, ty))
                || !keys.insert(identity)
            {
                return Err(serde::de::Error::custom(
                    "invalid or duplicate canonical nominal identity",
                ));
            }
        }
        let mut parameter_keys = std::collections::BTreeSet::new();
        for (id, identity) in &flat.parameter_identities {
            if !identity.valid_owner()
                || !matches!(flat.types.get(id.0 as usize), Some(Type::Named(name)) if name.source_parameter.is_none())
                || !parameter_keys.insert(identity)
                || flat.nominal_identities.contains_key(id)
            {
                return Err(serde::de::Error::custom(
                    "invalid or duplicate canonical parameter identity",
                ));
            }
        }
        Ok(Self {
            checked_lookup: Default::default(),
            specializations: None,
            base: None,
            types: flat.types.into_iter().map(canonical_type).collect(),
            sdk: None,
            nominal_identities: flat.nominal_identities.into(),
            parameter_ids: flat
                .parameter_identities
                .iter()
                .map(|(id, key)| (key.clone(), *id))
                .collect::<HashMap<_, _>>()
                .into(),
            parameter_identities: flat.parameter_identities.into(),
        })
    }
}

/// Checked substitutions never declare new names. Delay the reverse
/// declaration index until a consumer actually needs a canonical lookup.
#[derive(Clone, Debug, Default)]
struct CanonicalNominals(std::sync::OnceLock<HashMap<etas_code::DefinitionKey, TypeId>>);

impl etas_core::memory::RetainedSize for CanonicalNominals {
    fn visit_retained<'a>(&'a self, visitor: &mut etas_core::memory::MemoryVisitor<'a>) {
        if let Some(index) = self.0.get() {
            visitor.enqueue(index);
        }
    }
}

#[derive(Clone, Debug, Default, etas_core::RetainedSize)]
pub struct TypeInterner {
    store: TypeStore,
    types: TypePrefixIndex,
    canonical_nominals: CanonicalNominals,
}

impl TypeInterner {
    pub(crate) fn define_nominal(&mut self, id: TypeId, representation: Option<TypeId>) {
        let index = (id.0 as usize)
            .checked_sub(self.store.frozen_len())
            .expect("shared signature types are immutable");
        let Type::Nominal(mut nominal) = self.store.types.get(index).unwrap().clone() else {
            unreachable!("only nominal declarations can be completed")
        };
        let canonical = self.store.nominal_identity(id).is_some();
        if !canonical {
            self.types
                .remove(type_hash(self.store.types.get(index).unwrap()), id);
        }
        nominal.representation = representation;
        self.store.checked_lookup.0.take();
        self.store.types.replace(index, Type::Nominal(nominal));
        if !canonical {
            let ty = self.store.types.get(index).unwrap();
            let key = type_hash(ty);
            if let Some(old) = self.types.local(&self.store, ty, key) {
                self.types.remove(key, old);
            }
            self.types.insert(&self.store, key, id);
        }
    }

    pub fn new() -> Self {
        Self::default()
    }

    /// Borrow immutable type and identity pages. Writes are private to this
    /// interner until the caller commits the revised store.
    pub fn from_checked_store(owner: &Arc<TypeStore>) -> Self {
        if owner.specializations.is_none() {
            owner
                .checked_lookup
                .0
                .get_or_init(|| Arc::new(TypePrefixIndex::new(owner)));
        }
        Self::from_store((**owner).clone())
    }

    pub fn from_store(mut store: TypeStore) -> Self {
        store.finish_specializations();
        let types = store
            .checked_lookup
            .0
            .take()
            .map(TypePrefixIndex::extend)
            .unwrap_or_else(|| TypePrefixIndex::new(&store));
        Self {
            store,
            types,
            canonical_nominals: CanonicalNominals::default(),
        }
    }

    pub fn primitive(&mut self, primitive: PrimitiveType) -> TypeId {
        self.intern(Type::Primitive(primitive))
    }

    pub fn intern(&mut self, ty: Type) -> TypeId {
        let ty = canonical_type(ty);
        let key = match self.types.lookup_or_hash(&self.store, &ty) {
            Ok(id) => return id,
            Err(key) => key,
        };
        let id = self.store.intern(ty);
        self.types.insert(&self.store, key, id);
        id
    }

    /// Reserves a distinct local representation for a canonical declaration.
    /// Possession of a key does not establish that it came from checked code.
    /// Complete a reserved imported declaration in place. The caller retains
    /// the checked package-origin proof separately from this descriptive key.
    pub fn bind_canonical_nominal(
        &mut self,
        id: TypeId,
        identity: etas_code::DefinitionKey,
    ) -> Result<(), &'static str> {
        let ty = self
            .store
            .get(id)
            .ok_or("canonical nominal has no reserved declaration")?
            .clone();
        if !identity_matches_type(&identity, &ty) {
            return Err("canonical nominal identity has an incompatible declaration kind");
        }
        if let Some(existing) = self.store.nominal_identity(id) {
            return if *existing == identity {
                Ok(())
            } else {
                Err("canonical nominal has conflicting declaration identities")
            };
        }
        if self
            .canonical_nominal(&identity)
            .is_some_and(|existing| existing != id)
        {
            return Err("canonical nominal identity has a different reserved declaration");
        }
        self.types.remove(type_hash(&ty), id);
        self.store.checked_lookup.0.take();
        Arc::make_mut(&mut self.store.nominal_identities).insert(id, identity.clone());
        self.canonical_nominals
            .0
            .get_mut()
            .unwrap()
            .insert(identity, id);
        Ok(())
    }

    pub fn intern_canonical_nominal(
        &mut self,
        identity: etas_code::DefinitionKey,
        ty: Type,
    ) -> Result<TypeId, &'static str> {
        if !identity_matches_type(&identity, &ty) {
            return Err("canonical nominal identity has an incompatible declaration kind");
        }
        if let Some(id) = self.canonical_nominal(&identity) {
            return if self.store.get(id) == Some(&ty) {
                Ok(id)
            } else {
                Err("canonical nominal identity has conflicting layouts")
            };
        }
        let id = self.store.intern(ty);
        Arc::make_mut(&mut self.store.nominal_identities).insert(id, identity.clone());
        self.canonical_nominals
            .0
            .get_mut()
            .unwrap()
            .insert(identity, id);
        Ok(id)
    }

    pub fn canonical_nominal(&self, identity: &etas_code::DefinitionKey) -> Option<TypeId> {
        self.canonical_nominals
            .0
            .get_or_init(|| {
                self.store
                    .base
                    .iter()
                    .flat_map(|base| base.0.nominal_identities.iter())
                    .chain(self.store.nominal_identities.iter())
                    .map(|(id, key)| (key.clone(), *id))
                    .collect()
            })
            .get(identity)
            .copied()
    }

    /// Reserve a binder by its checked owner and position, never by spelling.
    pub fn intern_canonical_parameter(
        &mut self,
        identity: CanonicalTypeParameterIdentity,
        name: String,
    ) -> Result<TypeId, &'static str> {
        if !identity.valid_owner() || name.is_empty() {
            return Err("invalid canonical type parameter");
        }
        let ty = Type::Named(super::NamedTypeRef {
            name,
            source_parameter: None,
        });
        if let Some(id) = self.store.canonical_parameter(&identity) {
            return if self.store.get(id) == Some(&ty)
                || matches!(
                    identity.owner,
                    etas_code::descriptor::GenericOwner::Implementation(_)
                ) {
                Ok(id)
            } else {
                Err("canonical parameter has conflicting declaration")
            };
        }
        let id = self.store.intern(ty);
        Arc::make_mut(&mut self.store.parameter_identities).insert(id, identity.clone());
        Arc::make_mut(&mut self.store.parameter_ids).insert(identity, id);
        Ok(id)
    }

    pub fn canonical_parameter(&self, identity: &CanonicalTypeParameterIdentity) -> Option<TypeId> {
        self.store.canonical_parameter(identity)
    }

    pub fn store(&self) -> &TypeStore {
        &self.store
    }
    pub fn into_store(mut self) -> TypeStore {
        self.types.indexed_len = self.store.len();
        self.store.checked_lookup.0 = Arc::new(self.types).into();
        self.store
    }
}

pub(crate) fn canonical_type(ty: Type) -> Type {
    match ty {
        Type::Existential { mut bounds } => {
            bounds.sort_by(|left, right| {
                left.spec.cmp(&right.spec).then_with(|| {
                    left.args
                        .iter()
                        .map(|ty| ty.0)
                        .cmp(right.args.iter().map(|ty| ty.0))
                })
            });
            bounds.dedup();
            Type::Existential { bounds }
        }
        Type::Tuple(elements) if elements.is_empty() => Type::Primitive(PrimitiveType::Unit),
        ty => ty,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{NominalTypeRef, solver::unification::TypeUnifier};
    use etas_code::{DefinitionKey, DefinitionKind, PackageKey};

    fn identity(package: &str) -> DefinitionKey {
        DefinitionKey::new(
            PackageKey::from_name_and_version(package, "1.0.0").unwrap(),
            vec!["app".into()],
            vec!["Token".into()],
            DefinitionKind::Type,
        )
        .unwrap()
    }

    fn nominal() -> Type {
        Type::Nominal(NominalTypeRef {
            name: "Token".into(),
            params: Vec::new(),
            representation: None,
            read_only_erased_view: false,
        })
    }

    #[test]
    fn checked_lookup_follows_the_store_across_subsequent_interning() {
        let mut store = TypeStore::new();
        let boolean = store.intern(Type::Primitive(PrimitiveType::Bool));
        let array = store.intern(Type::Array(boolean));
        let lookup = TypeLookupIndex::for_checked(&store);
        assert_eq!(
            store.existing_structural_type(&Type::Array(boolean)),
            Some(array)
        );

        let nested = store.intern(Type::Array(array));
        assert_eq!(
            store.existing_structural_type(&Type::Array(array)),
            Some(nested)
        );
        assert_eq!(lookup.get(&store, &Type::Array(boolean)), Some(array));
        assert_eq!(
            TypeLookupIndex::for_checked(&store).get(&store, &Type::Array(array)),
            Some(nested)
        );
    }

    #[test]
    fn checked_revisions_share_slots_and_canonical_identities() {
        let mut initial = TypeInterner::new();
        let first = initial
            .intern_canonical_nominal(identity("source"), nominal())
            .unwrap();
        let mut last = first;
        for _ in 0..300 {
            last = initial.intern(Type::Array(last));
        }
        let owner = Arc::new(initial.into_store());
        let mut revision = TypeInterner::from_checked_store(&owner);
        for (id, ty) in owner.iter() {
            assert!(std::ptr::eq(ty, revision.store().get(id).unwrap()));
        }
        assert!(std::ptr::eq(
            owner.nominal_identity(first).unwrap(),
            revision.store().nominal_identity(first).unwrap()
        ));
        let next = revision.intern(Type::Array(last));
        let revision = revision.into_store();
        assert_eq!(next.0 as usize, owner.len());
        assert!(owner.is_checked_prefix_of(&revision));
        assert!(std::ptr::eq(
            owner.get(first).unwrap(),
            revision.get(first).unwrap()
        ));
        assert_eq!(
            revision.existing_structural_type(&Type::Array(last)),
            Some(next)
        );
    }

    #[test]
    fn solved_lambda_uses_the_same_callback_id_as_the_shared_signature() {
        let mut signatures = TypeInterner::new();
        let string = signatures.primitive(PrimitiveType::String);
        let callback = |effects| {
            Type::Function(crate::FlowType {
                input: vec![string],
                output: string,
                effects: Some(effects),
            })
        };
        let pure = crate::EffectRowRef {
            effects: vec![],
            tail: None,
        };
        let declared = signatures.intern(callback(pure.clone()));
        let mut body = TypeStore::with_base(SharedTypeBase::new(signatures.into_store()));
        let pending = crate::EffectRowRef::inferred_lambda(etas_hir::HirExprId(1));
        let lambda = body.intern(callback(pending.clone()));
        let checked = body.clone();
        let old_lookup = TypeLookupIndex::for_checked(&checked);
        body.resolve_lambda_effect_rows(&HashMap::from([(
            pending.tail.clone().unwrap(),
            pure.clone(),
        )]));
        assert_eq!(body.get(lambda), body.get(declared));
        assert_eq!(checked.get(lambda), Some(&callback(pending.clone())));
        assert_eq!(old_lookup.get(&checked, &callback(pending)), Some(lambda));

        let mut interner = TypeInterner::from_store(body);
        let actual = interner.intern(callback(pure.clone()));
        let lookup = TypeLookupIndex::for_checked(interner.store());
        assert_eq!(actual, declared);
        assert_eq!(lookup.get(interner.store(), &callback(pure)), Some(actual));
    }

    #[test]
    fn canonical_nominals_do_not_alias_by_name_or_shape() {
        let mut interner = TypeInterner::new();
        let first = interner
            .intern_canonical_nominal(identity("first"), nominal())
            .unwrap();
        let second = interner
            .intern_canonical_nominal(identity("second"), nominal())
            .unwrap();
        let ordinary = interner.intern(nominal());
        assert_ne!(first, second);
        assert_ne!(first, ordinary);
        assert_eq!(
            interner
                .intern_canonical_nominal(identity("first"), nominal())
                .unwrap(),
            first
        );
        assert!(
            TypeUnifier::new(interner.store())
                .unify(first, second)
                .is_err()
        );
        assert!(
            TypeUnifier::new(interner.store())
                .unify(first, ordinary)
                .is_err()
        );
        assert_eq!(
            TypeLookupIndex::new(interner.store()).get(interner.store(), &nominal()),
            Some(ordinary)
        );
        let flow_identity = DefinitionKey::new(
            PackageKey::from_name_and_version("first", "1.0.0").unwrap(),
            vec!["app".into()],
            vec!["Token".into()],
            DefinitionKind::Flow,
        )
        .unwrap();
        assert!(
            interner
                .intern_canonical_nominal(flow_identity, nominal())
                .is_err()
        );
    }

    #[test]
    fn archived_prefix_shares_nodes_and_detaches_on_mutation() {
        let mut types = TypeInterner::new();
        let original = types
            .intern_canonical_nominal(identity("original"), nominal())
            .unwrap();
        let len = types.store().len();
        let later = types
            .intern_canonical_nominal(identity("later"), nominal())
            .unwrap();
        let config = bincode::config::standard();
        let wire = bincode::serde::encode_to_vec(types.into_store(), config).unwrap();
        let (full, _): (TypeStore, _) = bincode::serde::decode_from_slice(&wire, config).unwrap();
        let full = Arc::new(full);
        let mut prefix = full.checked_prefix(len).unwrap();
        assert!(prefix.is_checked_prefix_of(&full));
        assert!(std::ptr::eq(
            prefix.get(original).unwrap(),
            full.get(original).unwrap()
        ));
        assert_eq!(
            prefix.nominal_identity(original),
            Some(&identity("original"))
        );
        assert_eq!(prefix.get(later), None);
        assert_eq!(prefix.intern(Type::Prompt), later);
        assert!(!prefix.is_checked_prefix_of(&full));
        assert_ne!(prefix.get(later), full.get(later));
    }

    #[test]
    fn canonical_identities_survive_shared_base_and_body_delta() {
        let mut interner = TypeInterner::new();
        let base_id = interner
            .intern_canonical_nominal(identity("base"), nominal())
            .unwrap();
        let base = SharedTypeBase::new(interner.into_store());
        let mut body = TypeInterner::from_store(TypeStore::with_base(base.clone()));
        assert_eq!(body.canonical_nominal(&identity("base")), Some(base_id));
        let local_id = body
            .intern_canonical_nominal(identity("local"), nominal())
            .unwrap();
        let (types, identities, parameters) = body.into_store().into_local_parts();
        let restored = TypeStore::with_local_parts(
            base.clone(),
            types.clone(),
            identities.clone(),
            parameters.clone(),
        )
        .unwrap();
        assert_eq!(
            restored.nominal_identity(local_id),
            Some(&identity("local"))
        );
        assert!(
            TypeUnifier::new(&restored)
                .unify(base_id, local_id)
                .is_err()
        );
        let mut invalid = identities;
        invalid.insert(base_id, identity("forged"));
        assert!(TypeStore::with_local_parts(base, types, invalid, parameters).is_err());
    }

    #[test]
    fn structural_interning_after_binding_agrees_across_revisions_and_sdk_roundtrip() {
        let mut source = TypeInterner::new();
        let slot = source.intern(nominal());
        let store = Arc::new(source.into_store());
        let roundtrip = |store: &TypeStore| {
            let pages = store.encode_sdk_pages().unwrap();
            TypeInterner::from_store(
                TypeStore::from_sdk_pages(&pages, &etas_utils::ProfileHandle::disabled()).unwrap(),
            )
        };
        for mut types in [
            TypeInterner::from_store((*store).clone()),
            TypeInterner::from_checked_store(&store),
            roundtrip(&store),
        ] {
            let key = identity("test");
            types.bind_canonical_nominal(slot, key.clone()).unwrap();
            let mut restored = roundtrip(types.store());
            let structural = types.intern(nominal());
            assert_eq!(structural, TypeId(1));
            assert_eq!(restored.intern(nominal()), structural);
            assert_eq!(types.canonical_nominal(&key), Some(slot));
            assert_eq!(types.store().nominal_identity(structural), None);
        }
    }

    #[test]
    fn serialized_store_preserves_and_validates_canonical_identities() {
        let mut interner = TypeInterner::new();
        let id = interner
            .intern_canonical_nominal(identity("package"), nominal())
            .unwrap();
        let data = serde_json::to_value(interner.into_store()).unwrap();
        let store: TypeStore = serde_json::from_value(data.clone()).unwrap();
        assert_eq!(store.nominal_identity(id), Some(&identity("package")));

        let mut invalid = data;
        invalid["types"] = serde_json::json!([]);
        assert!(serde_json::from_value::<TypeStore>(invalid).is_err());
    }

    #[test]
    fn binary_type_store_roundtrip_keeps_canonical_identity() {
        let mut interner = TypeInterner::new();
        let id = interner
            .intern_canonical_nominal(identity("package"), nominal())
            .unwrap();
        let bytes =
            bincode::serde::encode_to_vec(interner.into_store(), bincode::config::standard())
                .unwrap();
        let (store, consumed): (TypeStore, usize) =
            bincode::serde::decode_from_slice(&bytes, bincode::config::standard()).unwrap();
        assert_eq!(consumed, bytes.len());
        assert_eq!(store.nominal_identity(id), Some(&identity("package")));
    }

    #[test]
    fn controlled_base_has_the_same_identity_as_uncontrolled_base() {
        struct Control;
        impl etas_utils::PipelineExecutionControl for Control {
            fn checkpoint(&self) -> Result<(), etas_utils::PipelineInterruption> {
                Ok(())
            }
        }
        let mut interner = TypeInterner::new();
        interner
            .intern_canonical_nominal(identity("package"), nominal())
            .unwrap();
        interner
            .intern_canonical_parameter(
                CanonicalTypeParameterIdentity::new(identity("package"), 0).unwrap(),
                "T".into(),
            )
            .unwrap();
        let store = interner.into_store();
        let expected = SharedTypeBase::new(store.clone()).identity();
        let actual = SharedTypeBase::new_controlled(store, 100, &Control)
            .map_err(|_| "controlled type base failed")
            .unwrap()
            .identity();
        assert_eq!(expected, actual);
    }

    #[test]
    fn same_spelled_parameters_are_scoped_by_canonical_owner() {
        let mut types = TypeInterner::new();
        let first_key = CanonicalTypeParameterIdentity::new(identity("first"), 0).unwrap();
        let second_key = CanonicalTypeParameterIdentity::new(identity("second"), 0).unwrap();
        let first = types
            .intern_canonical_parameter(first_key.clone(), "T".into())
            .unwrap();
        let second = types
            .intern_canonical_parameter(second_key, "T".into())
            .unwrap();
        let ordinary = types.intern(Type::Named(super::super::NamedTypeRef {
            name: "T".into(),
            source_parameter: None,
        }));
        assert_ne!(first, second);
        assert_ne!(first, ordinary);
        assert!(
            TypeUnifier::new(types.store())
                .unify(first, second)
                .is_err()
        );
        assert!(
            TypeUnifier::new(types.store())
                .unify(first, ordinary)
                .is_err()
        );
        let bytes =
            bincode::serde::encode_to_vec(types.into_store(), bincode::config::standard()).unwrap();
        let (restored, _): (TypeStore, usize) =
            bincode::serde::decode_from_slice(&bytes, bincode::config::standard()).unwrap();
        assert_eq!(restored.parameter_identity(first), Some(&first_key));
        assert!(TypeUnifier::new(&restored).unify(first, second).is_err());
    }
}
