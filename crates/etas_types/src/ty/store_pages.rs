//! Immutable type pages for a toolchain-paired SDK. The enclosing object is
//! authenticated as one unit. Page offsets are local to this type universe;
//! appending types to a checked link never renumbers a published slot.
use super::*;
use crate::ty::RevisionTypeMap;
use etas_utils::ProfileHandle;
use std::sync::{
    OnceLock,
    atomic::{AtomicUsize, Ordering},
};

const SLOTS: usize = 128;

#[derive(Debug)]
pub(super) struct SdkTypePages {
    len: usize,
    pages: Vec<Page>,
    // Packed (hash prefix, local TypeId), sorted by both fields. Equality
    // still compares the complete type. The earliest matching slot wins.
    keys: Vec<u64>,
    contexts: Vec<TypeId>,
    profile: ProfileHandle,
    reads: AtomicUsize,
}

#[derive(Debug)]
struct Page {
    encoded: Vec<u8>,
    decoded: OnceLock<Vec<Type>>,
}

impl etas_core::memory::RetainedSize for SdkTypePages {
    fn visit_retained<'a>(&'a self, visitor: &mut etas_core::memory::MemoryVisitor<'a>) {
        visitor.enqueue(&self.keys);
        visitor.enqueue(&self.contexts);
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

fn hash_prefix(ty: &Type) -> u64 {
    type_hash(ty) << 32
}

impl SdkTypePages {
    pub(super) fn len(&self) -> usize {
        self.len
    }

    fn page<'a>(&self, page: &'a Page) -> &'a [Type] {
        if self.profile.is_enabled() {
            self.reads.fetch_add(1, Ordering::Relaxed);
        }
        page.decoded.get_or_init(|| {
            // Publication round-trips every page with this codec. The reader
            // verifies the SDK digest and directory before exposing the store.
            decode(&page.encoded).expect("verified installed SDK type page")
        })
    }

    pub(super) fn get(&self, index: usize) -> Option<&Type> {
        self.page(self.pages.get(index / SLOTS)?).get(index % SLOTS)
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = &Type> {
        self.pages.iter().flat_map(|page| self.page(page))
    }

    pub(super) fn lookup(&self, ty: &Type) -> Option<TypeId> {
        let prefix = hash_prefix(ty);
        let start = self.keys.partition_point(|&entry| entry < prefix);
        self.keys[start..]
            .iter()
            .take_while(|&&entry| entry >> 32 == prefix >> 32)
            .map(|&entry| TypeId(entry as u32))
            .find(|id| self.get(id.0 as usize) == Some(ty))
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
                dir.keys.push(hash_prefix(ty) | u64::from(id.0));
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
                encoded: page.bytes,
                decoded: OnceLock::new(),
            });
        }
        let sdk = Arc::new(SdkTypePages {
            len,
            pages,
            keys: dir.keys,
            contexts: dir.contexts,
            profile: profile.clone(),
            reads: AtomicUsize::new(0),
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
        Ok(Self {
            sdk: Some(sdk),
            nominal_identities: dir.nominal.into(),
            parameter_identities: dir.parameters.into(),
            parameter_ids: parameter_ids.into(),
            ..Self::default()
        })
    }

    /// Index the SDK prefix by kind. Appended types belong to the current
    /// binding round and are queried separately, in canonical slot order.
    pub fn agent_contexts(&self) -> impl Iterator<Item = (TypeId, &Type)> {
        let start = self.sdk.as_ref().map_or(0, |sdk| sdk.len);
        self.sdk
            .iter()
            .flat_map(|sdk| sdk.contexts.iter().copied())
            .chain((start..self.len()).map(|slot| TypeId(slot as u32)))
            .filter_map(|id| match self.get(id) {
                Some(ty @ Type::AgentContext(_)) => Some((id, ty)),
                _ => None,
            })
    }
}

impl Drop for SdkTypePages {
    fn drop(&mut self) {
        if !self.profile.is_enabled() {
            return;
        }
        let mut touched = 0;
        let mut rows = 0;
        let mut decoded = 0;
        for page in &self.pages {
            if let Some(types) = page.decoded.get() {
                touched += 1;
                rows += types.len();
                decoded += page.encoded.len();
            }
        }
        self.profile
            .counter("std.type_pages.logical_slots", self.len as u64);
        self.profile
            .counter("std.type_pages.decoded_slots", rows as u64);
        self.profile
            .counter("std.type_pages.decoded_bytes", decoded as u64);
        self.profile
            .counter("std.type_pages.peak_resident", touched as u64);
        self.profile.counter("std.type_pages.reload_bytes", 0);
        self.profile.counter(
            "std.type_pages.hits",
            self.reads.load(Ordering::Relaxed).saturating_sub(touched) as u64,
        );
        self.profile.counter(
            "std.type_pages.full_materializations",
            u64::from(rows == self.len && rows != 0),
        );
    }
}
