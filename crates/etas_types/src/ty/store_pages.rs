//! Immutable type pages for a toolchain-paired SDK. The enclosing object is
//! authenticated as one unit. Page offsets are local to this type universe;
//! appending types to a checked link never renumbers a published slot.
use super::*;
use crate::ty::RevisionTypeMap;
use etas_utils::{CompilerExecutor, MemoryBudget, MemoryLease, ProfileHandle};
use std::sync::{
    OnceLock,
    atomic::{AtomicBool, AtomicUsize, Ordering},
};

const SLOTS: usize = 128;

#[derive(Clone, Debug)]
pub(super) struct SdkTypePages {
    catalog: Arc<Catalog>,
    pages: Vec<Page>,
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
}

#[derive(Debug)]
struct Backing {
    bytes: Vec<u8>,
    loaded: AtomicBool,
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
                // Publication round-trips every page with this codec. The reader
                // verifies the SDK digest and directory before exposing the store.
                let types = decode(&page.encoded.bytes).expect("verified installed SDK type page");
                catalog.loads.fetch_add(1, Ordering::Relaxed);
                if page.encoded.loaded.swap(true, Ordering::Relaxed) {
                    catalog
                        .reloaded_bytes
                        .fetch_add(page.encoded.bytes.len(), Ordering::Relaxed);
                    if let Some(budget) = &catalog.budget {
                        budget.record_reload(page.encoded.bytes.len());
                    }
                } else {
                    catalog
                        .loaded_rows
                        .fetch_add(types.len(), Ordering::Relaxed);
                    catalog
                        .loaded_bytes
                        .fetch_add(page.encoded.bytes.len(), Ordering::Relaxed);
                }
                let resident = catalog.resident.fetch_add(1, Ordering::Relaxed) + 1;
                catalog.peak.fetch_max(resident, Ordering::Relaxed);
                let lease = catalog.budget.as_ref().map(|b| {
                    // Inline row storage plus the encoded payload as an estimate
                    // for dynamically allocated fields.
                    b.reserve_batch(
                        types.capacity() * size_of::<Type>() + page.encoded.bytes.len(),
                        1,
                    )
                });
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
struct Directory {
    len: u32,
    keys: Vec<u64>,
    contexts: Vec<TypeId>,
    nominal: BTreeMap<TypeId, etas_code::DefinitionKey>,
    parameters: BTreeMap<TypeId, CanonicalTypeParameterIdentity>,
    pages: Vec<EncodedPage>,
}

#[derive(Serialize, Deserialize)]
struct EncodedPage {
    rows: u32,
    digest: [u8; 32],
    bytes: Vec<u8>,
}

impl TypeStore {
    /// Only used for publishing the installed, toolchain-paired SDK. Portable
    /// TypeStore serialization keeps its existing flat wire contract.
    pub fn encode_sdk_pages(&self) -> Result<Vec<u8>, String> {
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
                if !decode(&bytes)?.iter().eq(rows.iter().copied()) {
                    return Err("installed type page failed round-trip validation".into());
                }
                dir.pages.push(EncodedPage {
                    rows: rows.len() as u32,
                    digest: *blake3::hash(&bytes).as_bytes(),
                    bytes,
                });
                rows.clear();
            }
        }
        dir.keys.sort_unstable();
        bincode::serde::encode_to_vec(&dir, bincode::config::standard()).map_err(|e| e.to_string())
    }

    /// The authenticated shared object binds the lookup table, identities
    /// and type pages to the same SDK revision as the definition objects.
    pub fn from_sdk_pages(payload: &[u8], profile: &ProfileHandle) -> Result<Self, String> {
        let (dir, used): (Directory, _) = bincode::serde::decode_from_slice(
            payload,
            bincode::config::standard().with_limit::<{ 512 << 20 }>(),
        )
        .map_err(|e| e.to_string())?;
        let len = dir.len as usize;
        if used != payload.len()
            || dir.pages.len() != len.div_ceil(SLOTS)
            || dir.keys.len() + dir.nominal.len() + dir.parameters.len() != len
            || !dir.keys.is_sorted()
            || dir.keys.iter().any(|&key| (key as u32) >= dir.len)
            || dir.contexts.iter().any(|id| id.0 >= dir.len)
        {
            return Err("incompatible installed type directory".into());
        }
        let mut pages = Vec::with_capacity(dir.pages.len());
        for (i, page) in dir.pages.into_iter().enumerate() {
            if page.rows as usize != (len - i * SLOTS).min(SLOTS)
                || page.digest != *blake3::hash(&page.bytes).as_bytes()
            {
                return Err(format!("invalid installed type page {i}"));
            }
            pages.push(Page {
                encoded: Arc::new(Backing {
                    bytes: page.bytes,
                    loaded: AtomicBool::new(false),
                }),
                decoded: OnceLock::new(),
            });
        }
        let sdk = Arc::new(SdkTypePages {
            pages,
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
        });
        let mut identities = std::collections::BTreeSet::new();
        for (&id, key) in &dir.nominal {
            if !identities.insert(key)
                || !sdk
                    .get(id.0 as usize)
                    .is_some_and(|ty| identity_matches_type(key, ty))
            {
                return Err("invalid installed nominal identity".into());
            }
        }
        let mut parameter_ids = HashMap::with_capacity(dir.parameters.len());
        for (&id, key) in &dir.parameters {
            if !key.valid_owner()
                || dir.nominal.contains_key(&id)
                || parameter_ids.insert(key.clone(), id).is_some()
                || !matches!(sdk.get(id.0 as usize), Some(Type::Named(name)) if name.source_parameter.is_none())
            {
                return Err("invalid installed parameter identity".into());
            }
        }
        let mut store = Self {
            sdk: Some(sdk),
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

impl TypeStore {
    /// Retire the decoded SDK prefix at a borrowing barrier. Existing owners
    /// keep their page generation until their last borrow ends. Stable slots,
    /// semantic identities, and lookup keys survive across generations.
    pub fn retire_sdk_pages(&mut self) {
        let Some(sdk) = self.sdk.as_mut() else { return };
        let Some(budget) = sdk.catalog.budget.clone() else {
            return;
        };
        let mut keep = budget.available().min(budget.limit() / 16);
        let resident = sdk
            .pages
            .iter()
            .filter_map(|p| p.decoded.get())
            .filter_map(|p| p.lease.as_ref())
            .map(MemoryLease::bytes)
            .sum::<usize>();
        if resident <= keep {
            return;
        }
        let sdk = Arc::make_mut(sdk);
        for page in &mut sdk.pages {
            let Some(decoded) = page.decoded.get() else {
                continue;
            };
            let bytes = decoded.lease.as_ref().map_or(0, MemoryLease::bytes);
            if bytes <= keep {
                keep -= bytes;
            } else {
                if Arc::strong_count(decoded) == 1 {
                    budget.record_eviction(bytes);
                }
                page.decoded.take();
                sdk.catalog.evictions.fetch_add(1, Ordering::Relaxed);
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
