//! Immutable type pages for a toolchain-paired SDK. The enclosing object is
//! authenticated as one unit. Page offsets are local to this type universe;
//! appending types to a checked link never renumbers a published slot.
use super::*;
use crate::ty::RevisionTypeMap;
use etas_utils::{CompilerExecutor, MemoryBudget, MemoryLease, ProfileHandle};
use std::borrow::Cow;
use std::sync::{
    OnceLock, Weak,
    atomic::{AtomicBool, AtomicUsize, Ordering},
};

const SLOTS: usize = 128;

#[derive(Debug)]
pub(super) struct SdkTypePages {
    catalog: Arc<Catalog>,
    pages: Vec<Page>,
    // Count the decoded handles owned by this generation only. Forked
    // readers can release their handles but cannot evict a different
    // revision's live borrows. Budget leases count physical pages once.
    window_bytes: AtomicUsize,
    transient_pages: AtomicUsize,
}

impl Clone for SdkTypePages {
    fn clone(&self) -> Self {
        let pages = self.pages.clone();
        // A concurrent reader can populate a source cell while we clone.
        // Count the actual snapshot, not the source's changing counter.
        let leases = pages
            .iter()
            .filter_map(|p| p.decoded.get())
            .filter_map(|p| p.lease.as_ref());
        let bytes = leases.clone().map(MemoryLease::bytes).sum();
        let transient = leases.filter(|l| l.transient()).count();
        Self {
            catalog: self.catalog.clone(),
            pages,
            window_bytes: AtomicUsize::new(bytes),
            transient_pages: AtomicUsize::new(transient),
        }
    }
}

// Every generation uses the same authenticated slots and lookup index.
// Only the decoded values can change residency between exclusive borrows.
#[derive(Debug)]
struct Catalog {
    len: usize,
    // Packed (hash prefix, local TypeId), sorted by both fields. Equality
    // still compares the complete type. The earliest matching slot wins.
    keys: Vec<u64>,
    contexts: Vec<TypeId>,
    profile: ProfileHandle,
    budget: Option<MemoryBudget>,
    reads: AtomicUsize,
    loads: AtomicUsize,
    loaded_rows: AtomicUsize,
    loaded_bytes: AtomicUsize,
    reloaded_bytes: AtomicUsize,
    resident: AtomicUsize,
    peak: AtomicUsize,
    evictions: AtomicUsize,
    full: AtomicUsize,
}

#[derive(Clone, Debug)]
struct Page {
    encoded: Arc<Backing>,
    decoded: OnceLock<Arc<Decoded>>,
    // An older snapshot may still borrow a page after this generation
    // evicts it. Reuse that physical allocation without prolonging its life.
    shared: Weak<Decoded>,
}

type Inflate = fn(&[u8], usize) -> Result<Vec<u8>, String>;

#[derive(Debug)]
struct Backing {
    bytes: Vec<u8>,
    uncompressed: u32,
    resident_bytes: u32,
    inflate: Option<Inflate>,
    loaded: AtomicBool,
}

impl Backing {
    fn len(&self) -> usize {
        self.uncompressed as usize
    }

    fn load(&self) -> Result<Cow<'_, [u8]>, String> {
        match self.inflate {
            None => Ok(Cow::Borrowed(&self.bytes)),
            Some(inflate) => {
                let bytes = inflate(&self.bytes, self.len())?;
                if bytes.len() != self.len() {
                    return Err("inconsistent installed type page length".into());
                }
                Ok(Cow::Owned(bytes))
            }
        }
    }
}

impl etas_core::memory::RetainedSize for Backing {
    fn visit_retained<'a>(&'a self, visitor: &mut etas_core::memory::MemoryVisitor<'a>) {
        visitor.enqueue(&self.bytes);
    }
}

#[derive(Debug)]
struct Decoded {
    types: Vec<Type>,
    lease: Option<MemoryLease>,
    catalog: Arc<Catalog>,
}

impl Drop for Decoded {
    fn drop(&mut self) {
        self.catalog.resident.fetch_sub(1, Ordering::Relaxed);
    }
}

impl etas_core::memory::RetainedSize for Catalog {
    fn visit_retained<'a>(&'a self, visitor: &mut etas_core::memory::MemoryVisitor<'a>) {
        visitor.enqueue(&self.keys);
        visitor.enqueue(&self.contexts);
    }
}

impl etas_core::memory::RetainedSize for Decoded {
    fn visit_retained<'a>(&'a self, visitor: &mut etas_core::memory::MemoryVisitor<'a>) {
        visitor.enqueue(&self.types);
    }
}

impl etas_core::memory::RetainedSize for SdkTypePages {
    fn visit_retained<'a>(&'a self, visitor: &mut etas_core::memory::MemoryVisitor<'a>) {
        visitor.enqueue(&self.catalog);
        visitor.enqueue(&self.pages);
    }
}

impl etas_core::memory::RetainedSize for Page {
    fn visit_retained<'a>(&'a self, visitor: &mut etas_core::memory::MemoryVisitor<'a>) {
        visitor.enqueue(&self.encoded);
        if let Some(types) = self.decoded.get() {
            visitor.enqueue(types);
        }
    }
}

fn decode(bytes: &[u8]) -> Result<Vec<Type>, String> {
    RevisionTypeMap::with_native_ids(|| {
        let (types, used) = bincode::serde::decode_from_slice(
            bytes,
            bincode::config::standard().with_limit::<{ 64 << 20 }>(),
        )
        .map_err(|e| e.to_string())?;
        if used != bytes.len() {
            return Err("trailing bytes in installed type page".into());
        }
        Ok(types)
    })
}

fn hash_prefix(hash: u64) -> u64 {
    hash << 32
}

impl SdkTypePages {
    pub(super) fn len(&self) -> usize {
        self.catalog.len
    }

    pub(super) fn shares_catalog(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.catalog, &other.catalog)
    }

    fn page<'a>(&self, page: &'a Page) -> &'a [Type] {
        let catalog = &self.catalog;
        if catalog.profile.is_enabled() {
            catalog.reads.fetch_add(1, Ordering::Relaxed);
        }
        &page
            .decoded
            .get_or_init(|| {
                if let Some(decoded) = page.shared.upgrade() {
                    if let Some(lease) = &decoded.lease {
                        lease.record_borrow();
                        self.track(lease);
                    }
                    return decoded;
                }
                // Publication round-trips every page with this codec. The reader
                // verifies the SDK digest and directory before exposing the store.
                let bytes = page.encoded.resident_bytes as usize;
                let scratch = if page.encoded.inflate.is_some() {
                    page.encoded.len()
                } else {
                    0
                };
                let mut lease = catalog.budget.as_ref().map(|b| {
                    b.reserve_page_for(etas_utils::compiler_memory::Owner::Sdk, bytes + scratch)
                });
                let types = page
                    .encoded
                    .load()
                    .and_then(|data| decode(&data))
                    .expect("verified installed SDK type page");
                if let (Some(lease), Some(budget)) = (&mut lease, &catalog.budget) {
                    lease.reconcile(bytes);
                    budget.record_decoded_page(
                        page.encoded.bytes.len(),
                        types.capacity() * size_of::<Type>(),
                        bytes,
                    );
                    self.track(lease);
                }
                catalog.loads.fetch_add(1, Ordering::Relaxed);
                if page.encoded.loaded.swap(true, Ordering::Relaxed) {
                    catalog
                        .reloaded_bytes
                        .fetch_add(page.encoded.len(), Ordering::Relaxed);
                    if let Some(lease) = &lease {
                        lease.record_reload();
                    }
                } else {
                    catalog
                        .loaded_rows
                        .fetch_add(types.len(), Ordering::Relaxed);
                    catalog
                        .loaded_bytes
                        .fetch_add(page.encoded.len(), Ordering::Relaxed);
                }
                let resident = catalog.resident.fetch_add(1, Ordering::Relaxed) + 1;
                catalog.peak.fetch_max(resident, Ordering::Relaxed);
                Arc::new(Decoded {
                    types,
                    lease,
                    catalog: catalog.clone(),
                })
            })
            .types
    }

    pub(super) fn get(&self, index: usize) -> Option<&Type> {
        self.page(self.pages.get(index / SLOTS)?).get(index % SLOTS)
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = &Type> {
        self.pages.iter().enumerate().flat_map(|(i, page)| {
            if i + 1 == self.pages.len() {
                self.catalog.full.fetch_add(1, Ordering::Relaxed);
            }
            self.page(page)
        })
    }

    pub(super) fn lookup(
        &self,
        hash: u64,
        ty: &Type,
        unbound: impl Fn(TypeId) -> bool,
    ) -> Option<TypeId> {
        let prefix = hash_prefix(hash);
        let start = self.catalog.keys.partition_point(|&entry| entry < prefix);
        self.catalog.keys[start..]
            .iter()
            .take_while(|&&entry| entry >> 32 == prefix >> 32)
            .map(|&entry| TypeId(entry as u32))
            .find(|id| unbound(*id) && self.get(id.0 as usize) == Some(ty))
    }
}

#[derive(Serialize, Deserialize)]
struct Directory<P = EncodedPage> {
    len: u32,
    keys: Vec<u64>,
    contexts: Vec<TypeId>,
    nominal: BTreeMap<TypeId, etas_code::DefinitionKey>,
    parameters: BTreeMap<TypeId, CanonicalTypeParameterIdentity>,
    pages: Vec<P>,
}

#[derive(Serialize, Deserialize)]
struct EncodedPage {
    rows: u32,
    digest: [u8; 32],
    bytes: Vec<u8>,
}

#[derive(Serialize, Deserialize)]
struct PackedPage {
    rows: u32,
    uncompressed: u32,
    resident_bytes: u32,
    size: u32,
    digest: [u8; 32],
}

impl TypeStore {
    /// Only used for publishing the installed, toolchain-paired SDK. Portable
    /// TypeStore serialization keeps its existing flat wire contract.
    pub fn encode_sdk_pages(&self) -> Result<Vec<u8>, String> {
        let dir = self.page_directory(|bytes, decoded| {
            Ok(EncodedPage {
                rows: decoded.len() as u32,
                digest: *blake3::hash(&bytes).as_bytes(),
                bytes,
            })
        })?;
        bincode::serde::encode_to_vec(&dir, bincode::config::standard()).map_err(|e| e.to_string())
    }

    /// Keep the verified encoded pages separate from the lookup directory.
    /// The publisher checks the codec against each native type before signing.
    pub fn encode_packed_sdk_pages(
        &self,
        mut compress: impl FnMut(&[u8]) -> Result<Vec<u8>, String>,
        inflate: Inflate,
    ) -> Result<(Vec<u8>, Vec<u8>), String> {
        let mut payload = Vec::new();
        let dir = self.page_directory(|bytes, decoded| {
            let compressed = compress(&bytes)?;
            let uncompressed = u32::try_from(bytes.len()).map_err(|e| e.to_string())?;
            let bytes = if compressed.len() < bytes.len() {
                if inflate(&compressed, bytes.len())? != bytes {
                    return Err(
                        "installed compressed type page failed round-trip validation".into(),
                    );
                }
                compressed
            } else {
                bytes
            };
            payload.extend_from_slice(&bytes);
            Ok(PackedPage {
                rows: decoded.len() as u32,
                uncompressed,
                resident_bytes: u32::try_from(
                    etas_core::memory::MemoryFootprint::of(decoded).estimated_bytes(),
                )
                .map_err(|e| e.to_string())?,
                size: u32::try_from(bytes.len()).map_err(|e| e.to_string())?,
                digest: *blake3::hash(&bytes).as_bytes(),
            })
        })?;
        let directory = bincode::serde::encode_to_vec(&dir, bincode::config::standard())
            .map_err(|e| e.to_string())?;
        Ok((directory, payload))
    }

    fn page_directory<P>(
        &self,
        mut page: impl FnMut(Vec<u8>, &Vec<Type>) -> Result<P, String>,
    ) -> Result<Directory<P>, String> {
        let mut dir = Directory {
            len: u32::try_from(self.len()).map_err(|_| "installed SDK exceeds type ID space")?,
            keys: Vec::with_capacity(self.len()),
            contexts: Vec::new(),
            nominal: self.nominal_identities(),
            parameters: self.parameter_identities(),
            pages: Vec::new(),
        };
        let mut rows = Vec::with_capacity(SLOTS);
        for (id, ty) in self.iter() {
            if !dir.nominal.contains_key(&id) && !dir.parameters.contains_key(&id) {
                dir.keys.push(hash_prefix(type_hash(ty)) | u64::from(id.0));
            }
            if matches!(ty, Type::AgentContext(_)) {
                dir.contexts.push(id);
            }
            rows.push(ty);
            if rows.len() == SLOTS || id.0 + 1 == dir.len {
                let bytes = bincode::serde::encode_to_vec(&rows, bincode::config::standard())
                    .map_err(|e| e.to_string())?;
                let decoded = decode(&bytes)?;
                if !decoded.iter().eq(rows.iter().copied()) {
                    return Err("installed type page failed round-trip validation".into());
                }
                dir.pages.push(page(bytes, &decoded)?);
                rows.clear();
            }
        }
        dir.keys.sort_unstable();
        Ok(dir)
    }

    pub fn from_packed_sdk_pages(
        directory: &[u8],
        mut payload: &[u8],
        inflate: Inflate,
        profile: &ProfileHandle,
    ) -> Result<Self, String> {
        let (dir, used): (Directory<PackedPage>, _) = bincode::serde::decode_from_slice(
            directory,
            bincode::config::standard().with_limit::<{ 512 << 20 }>(),
        )
        .map_err(|e| e.to_string())?;
        let encoded = payload.len();
        if used != directory.len()
            || dir.pages.iter().map(|p| p.size as u64).sum::<u64>() != encoded as u64
        {
            return Err("inconsistent installed SDK type ranges".into());
        }
        profile.counter("std.type_pages.directory_bytes", directory.len() as u64);
        profile.counter("std.type_pages.encoded_bytes", encoded as u64);
        Self::open_directory(dir, profile, |p, rows| {
            let (bytes, next) = payload
                .split_at_checked(p.size as usize)
                .ok_or("truncated installed type page")?;
            payload = next;
            if p.rows as usize != rows
                || p.size == 0
                || p.size > p.uncompressed
                || p.uncompressed > 64 << 20
                || p.resident_bytes == 0
                || p.digest != *blake3::hash(bytes).as_bytes()
            {
                return Err("invalid installed SDK type range".into());
            }
            Ok(Backing {
                bytes: bytes.to_vec(),
                uncompressed: p.uncompressed,
                resident_bytes: p.resident_bytes,
                inflate: (p.size < p.uncompressed).then_some(inflate),
                loaded: AtomicBool::new(false),
            })
        })
    }

    /// The authenticated shared object binds the lookup table, identities
    /// and type pages to the same SDK revision as the definition objects.
    pub fn from_sdk_pages(payload: &[u8], profile: &ProfileHandle) -> Result<Self, String> {
        let (dir, used): (Directory, _) = bincode::serde::decode_from_slice(
            payload,
            bincode::config::standard().with_limit::<{ 512 << 20 }>(),
        )
        .map_err(|e| e.to_string())?;
        if used != payload.len() {
            return Err("trailing data in installed type directory".into());
        }
        Self::open_directory(dir, profile, |page, rows| {
            if page.rows as usize != rows || page.digest != *blake3::hash(&page.bytes).as_bytes() {
                return Err("invalid installed type page".into());
            }
            Ok(Backing {
                uncompressed: u32::try_from(page.bytes.len()).map_err(|e| e.to_string())?,
                resident_bytes: u32::try_from(page.bytes.len() + size_of::<Type>() * rows)
                    .map_err(|e| e.to_string())?,
                inflate: None,
                bytes: page.bytes,
                loaded: AtomicBool::new(false),
            })
        })
    }

    fn open_directory<P>(
        dir: Directory<P>,
        profile: &ProfileHandle,
        mut open: impl FnMut(P, usize) -> Result<Backing, String>,
    ) -> Result<Self, String> {
        let len = dir.len as usize;
        if dir.pages.len() != len.div_ceil(SLOTS)
            || dir.keys.len() + dir.nominal.len() + dir.parameters.len() != len
            || !dir.keys.is_sorted()
            || dir.keys.iter().any(|&key| (key as u32) >= dir.len)
            || dir.contexts.iter().any(|id| id.0 >= dir.len)
        {
            return Err("incompatible installed type directory".into());
        }
        let mut pages = Vec::with_capacity(dir.pages.len());
        for (i, page) in dir.pages.into_iter().enumerate() {
            pages.push(Page {
                encoded: Arc::new(open(page, (len - i * SLOTS).min(SLOTS))?),
                decoded: OnceLock::new(),
                shared: Weak::new(),
            });
        }
        let mut sdk = SdkTypePages {
            pages,
            window_bytes: AtomicUsize::new(0),
            transient_pages: AtomicUsize::new(0),
            catalog: Arc::new(Catalog {
                len,
                keys: dir.keys,
                contexts: dir.contexts,
                profile: profile.clone(),
                budget: CompilerExecutor::current_budget(),
                reads: AtomicUsize::new(0),
                loads: AtomicUsize::new(0),
                loaded_rows: AtomicUsize::new(0),
                loaded_bytes: AtomicUsize::new(0),
                reloaded_bytes: AtomicUsize::new(0),
                resident: AtomicUsize::new(0),
                peak: AtomicUsize::new(0),
                evictions: AtomicUsize::new(0),
                full: AtomicUsize::new(0),
            }),
        };
        let mut identities = std::collections::BTreeSet::new();
        let mut parameter_ids = HashMap::with_capacity(dir.parameters.len());
        // Both maps are ordered by slot. Validate each decoded page in
        // one visit and retire it as soon as its last identity is checked.
        let mut nominal = dir.nominal.iter().peekable();
        let mut parameters = dir.parameters.iter().peekable();
        for slot in 0..sdk.pages.len() {
            let in_page = |id: &TypeId| id.0 as usize / SLOTS == slot;
            while let Some((&id, key)) = nominal.next_if(|(id, _)| in_page(id)) {
                if !identities.insert(key)
                    || !sdk
                        .get(id.0 as usize)
                        .is_some_and(|ty| identity_matches_type(key, ty))
                {
                    return Err("invalid installed nominal identity".into());
                }
            }
            while let Some((&id, key)) = parameters.next_if(|(id, _)| in_page(id)) {
                if !key.valid_owner()
                    || dir.nominal.contains_key(&id)
                    || parameter_ids.insert(key.clone(), id).is_some()
                    || !matches!(sdk.get(id.0 as usize), Some(Type::Named(name)) if name.source_parameter.is_none())
                {
                    return Err("invalid installed parameter identity".into());
                }
            }
            if sdk.pages[slot].decoded.get().is_some() && sdk.under_pressure() {
                sdk.release(slot);
            }
        }
        if nominal.next().is_some() || parameters.next().is_some() {
            return Err("installed identity outside SDK type pages".into());
        }
        let mut store = Self {
            sdk: Some(Arc::new(sdk)),
            nominal_identities: dir.nominal.into(),
            parameter_identities: dir.parameters.into(),
            parameter_ids: parameter_ids.into(),
            ..Self::default()
        };
        // Identity validation is a complete borrow scope of its own.
        store.retire_sdk_pages();
        Ok(store)
    }

    /// Index the SDK prefix by kind. Appended types belong to the current
    /// binding round and are queried separately, in canonical slot order.
    pub fn agent_contexts(&self) -> impl Iterator<Item = (TypeId, &Type)> {
        let start = self.sdk.as_ref().map_or(0, |sdk| sdk.len());
        self.sdk
            .iter()
            .flat_map(|sdk| sdk.catalog.contexts.iter().copied())
            .chain((start..self.len()).map(|slot| TypeId(slot as u32)))
            .filter_map(|id| match self.get(id) {
                Some(ty @ Type::AgentContext(_)) => Some((id, ty)),
                _ => None,
            })
    }
}

impl SdkTypePages {
    fn track(&self, lease: &MemoryLease) {
        self.window_bytes
            .fetch_add(lease.bytes(), Ordering::Relaxed);
        // Scratch can be returned before this borrow ends. A transient
        // admission must still expire even if the budget has since recovered.
        if lease.transient() {
            self.transient_pages.fetch_add(1, Ordering::Relaxed);
        }
    }

    fn under_pressure(&self) -> bool {
        self.catalog.budget.as_ref().is_some_and(|b| {
            let bytes = self.window_bytes.load(Ordering::Relaxed);
            bytes != 0
                && (bytes > b.limit() / 8
                    || self.transient_pages.load(Ordering::Relaxed) != 0
                    || b.available() == 0)
        })
    }

    fn release(&mut self, slot: usize) {
        let Some(decoded) = self.pages[slot].decoded.take() else {
            return;
        };
        if let (Some(budget), Some(lease)) = (&self.catalog.budget, &decoded.lease) {
            let bytes = lease.bytes();
            *self.window_bytes.get_mut() -= bytes;
            if lease.transient() {
                *self.transient_pages.get_mut() -= 1;
            }
            if Arc::strong_count(&decoded) == 1 {
                lease.record_eviction();
            } else {
                self.pages[slot].shared = Arc::downgrade(&decoded);
                budget.record_shared_pin(bytes);
            }
        }
        self.catalog.evictions.fetch_add(1, Ordering::Relaxed);
    }
}

impl TypeInterner {
    /// Substitutions retain only IDs between applications. This exclusive
    /// borrow closes the previous application's decoded type window.
    #[inline]
    pub fn trim_sdk_pages(&mut self) {
        if self.store.sdk_pages_under_pressure() {
            self.store.retire_sdk_pages();
        }
    }
}

impl TypeStore {
    #[inline]
    pub fn sdk_pages_under_pressure(&self) -> bool {
        self.sdk.as_ref().is_some_and(|sdk| sdk.under_pressure())
    }

    /// Retire the decoded SDK prefix at a borrowing barrier. Existing owners
    /// keep their page generation until their last borrow ends. Stable slots,
    /// semantic identities, and lookup keys survive across generations.
    pub fn retire_sdk_pages(&mut self) {
        let Some(sdk) = self.sdk.as_mut() else { return };
        let Some(budget) = sdk.catalog.budget.clone() else {
            return;
        };
        let mut keep = budget.available().min(budget.limit() / 16);
        let resident = sdk.window_bytes.load(Ordering::Relaxed);
        if resident <= keep && sdk.transient_pages.load(Ordering::Relaxed) == 0 {
            return;
        }
        let sdk = Arc::make_mut(sdk);
        for slot in 0..sdk.pages.len() {
            let Some(decoded) = sdk.pages[slot].decoded.get() else {
                continue;
            };
            let bytes = decoded.lease.as_ref().map_or(0, MemoryLease::bytes);
            if bytes <= keep && !decoded.lease.as_ref().is_some_and(MemoryLease::transient) {
                keep -= bytes;
            } else {
                sdk.release(slot);
            }
        }
    }
}

impl Drop for Catalog {
    fn drop(&mut self) {
        if !self.profile.is_enabled() {
            return;
        }
        let load = |v: &AtomicUsize| v.load(Ordering::Relaxed);
        for (key, count) in [
            ("logical_slots", self.len),
            ("decoded_slots", load(&self.loaded_rows)),
            ("decoded_bytes", load(&self.loaded_bytes)),
            ("peak_resident", load(&self.peak)),
            ("reload_bytes", load(&self.reloaded_bytes)),
            ("evictions", load(&self.evictions)),
            ("hits", load(&self.reads).saturating_sub(load(&self.loads))),
            ("full_materializations", load(&self.full)),
        ] {
            self.profile
                .counter(format!("std.type_pages.{key}"), count as u64);
        }
    }
}
