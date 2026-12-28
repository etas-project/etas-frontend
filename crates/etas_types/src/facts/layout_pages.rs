//! Checked enum payload layouts can be looked up without decoding every
//! constructor. Traversal of the payload graph needs only its type edges.
//! General map edits and portable serialization still expose the full table.
use super::EnumLayoutFact;
use crate::{TypeId, ty::RevisionTypeMap};
use etas_core::memory::{MemoryVisitor, RetainedSize};
use etas_utils::{CompilerExecutor, MemoryLease, ProfileHandle};
use serde::{Deserialize, Serialize};
use std::{
    collections::{BTreeMap, HashMap},
    ops::{Deref, DerefMut, Index},
    sync::{Arc, OnceLock},
};

type Rows = HashMap<TypeId, EnumLayoutFact>;

#[derive(Debug, Default, Deserialize)]
#[serde(transparent)]
pub struct EnumLayouts {
    rows: Rows,
    #[serde(skip)]
    pages: Option<Arc<Pages>>,
    #[serde(skip)]
    complete: OnceLock<Rows>,
}

impl Clone for EnumLayouts {
    fn clone(&self) -> Self {
        Self {
            rows: self.rows.clone(),
            pages: self.pages.clone(),
            complete: OnceLock::new(),
        }
    }
}

#[derive(Debug)]
struct Pages {
    index: BTreeMap<TypeId, Page>,
    profile: ProfileHandle,
}

#[derive(Debug, Serialize, Deserialize)]
struct Page {
    edges: Vec<TypeId>,
    bytes: Vec<u8>,
    #[serde(skip)]
    decoded: OnceLock<(EnumLayoutFact, Option<MemoryLease>)>,
}

impl RetainedSize for EnumLayouts {
    fn visit_retained<'a>(&'a self, v: &mut MemoryVisitor<'a>) {
        v.enqueue(&self.rows);
        v.enqueue(&self.pages);
        if let Some(full) = self.complete.get() {
            v.enqueue(full)
        }
    }
}
impl RetainedSize for Pages {
    fn visit_retained<'a>(&'a self, v: &mut MemoryVisitor<'a>) {
        v.enqueue(&self.index);
    }
}
impl RetainedSize for Page {
    fn visit_retained<'a>(&'a self, v: &mut MemoryVisitor<'a>) {
        v.enqueue(&self.edges);
        v.enqueue(&self.bytes);
        if let Some((layout, _)) = self.decoded.get() {
            v.enqueue(layout)
        }
    }
}

impl Drop for Pages {
    fn drop(&mut self) {
        if self.profile.is_enabled() {
            let n = self
                .index
                .values()
                .filter(|p| p.decoded.get().is_some())
                .count();
            self.profile
                .counter("std.layout_pages.available", self.index.len() as u64);
            self.profile.counter("std.layout_pages.decoded", n as u64);
        }
    }
}

impl Page {
    fn decode(&self) -> Result<EnumLayoutFact, String> {
        RevisionTypeMap::with_native_ids(|| {
            let (value, used) = bincode::serde::decode_from_slice(
                &self.bytes,
                bincode::config::standard().with_limit::<{ 64 << 20 }>(),
            )
            .map_err(|e| e.to_string())?;
            if used != self.bytes.len() {
                return Err("trailing data in installed enum layout".into());
            }
            Ok(value)
        })
    }

    fn get(&self) -> &EnumLayoutFact {
        &self
            .decoded
            .get_or_init(|| {
                let fact = self.decode().expect("verified installed SDK enum layout");
                let size = size_of::<EnumLayoutFact>()
                    + fact.variants.capacity() * size_of::<super::EnumVariantLayoutFact>()
                    + self.bytes.len();
                (
                    fact,
                    CompilerExecutor::current_budget().map(|b| {
                        b.reserve_batch_for(etas_utils::compiler_memory::Owner::BodyTypes, size, 1)
                    }),
                )
            })
            .0
    }
}

impl EnumLayouts {
    pub fn encode_sdk_pages(&self) -> Result<Vec<u8>, String> {
        let mut pages = BTreeMap::new();
        for (&id, layout) in self.iter() {
            let bytes = bincode::serde::encode_to_vec(layout, bincode::config::standard())
                .map_err(|e| e.to_string())?;
            let edges = layout
                .variants
                .iter()
                .flat_map(|v| v.fields.iter().copied())
                .collect();
            let page = Page {
                edges,
                bytes,
                decoded: OnceLock::new(),
            };
            if page.decode()? != *layout {
                return Err("installed enum layout failed round-trip validation".into());
            }
            pages.insert(id, page);
        }
        bincode::serde::encode_to_vec(pages, bincode::config::standard()).map_err(|e| e.to_string())
    }

    pub fn from_sdk_pages(
        bytes: &[u8],
        slots: usize,
        profile: &ProfileHandle,
    ) -> Result<Self, String> {
        let (index, used): (BTreeMap<TypeId, Page>, _) = bincode::serde::decode_from_slice(
            bytes,
            bincode::config::standard().with_limit::<{ 64 << 20 }>(),
        )
        .map_err(|e| e.to_string())?;
        if used != bytes.len()
            || index.iter().any(|(id, p)| {
                id.0 as usize >= slots
                    || p.bytes.is_empty()
                    || p.edges.iter().any(|t| t.0 as usize >= slots)
            })
        {
            return Err("invalid installed enum layout directory".into());
        }
        Ok(Self {
            pages: Some(Arc::new(Pages {
                index,
                profile: profile.clone(),
            })),
            ..Self::default()
        })
    }

    pub fn get(&self, id: &TypeId) -> Option<&EnumLayoutFact> {
        self.rows
            .get(id)
            .or_else(|| self.pages.as_ref()?.index.get(id).map(Page::get))
    }

    pub fn len(&self) -> usize {
        self.rows.len() + self.pages.as_ref().map_or(0, |p| p.index.len())
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn contains_key(&self, id: &TypeId) -> bool {
        self.rows.contains_key(id)
            || self
                .pages
                .as_ref()
                .is_some_and(|p| p.index.contains_key(id))
    }

    pub(crate) fn owners(&self) -> impl Iterator<Item = &TypeId> {
        self.rows
            .keys()
            .chain(self.pages.iter().flat_map(|p| p.index.keys()))
    }

    pub(crate) fn edges(&self, id: &TypeId) -> Option<&[TypeId]> {
        Some(&self.pages.as_ref()?.index.get(id)?.edges)
    }

    pub fn extend(&mut self, rows: impl IntoIterator<Item = (TypeId, EnumLayoutFact)>) {
        self.complete.take();
        for (id, row) in rows {
            if self
                .pages
                .as_ref()
                .is_some_and(|p| p.index.contains_key(&id))
            {
                if self.get(&id) != Some(&row) {
                    self.deref_mut().insert(id, row);
                }
            } else {
                self.rows.insert(id, row);
            }
        }
    }
}

impl From<Rows> for EnumLayouts {
    fn from(rows: Rows) -> Self {
        Self {
            rows,
            ..Self::default()
        }
    }
}
impl Index<&TypeId> for EnumLayouts {
    type Output = EnumLayoutFact;

    fn index(&self, id: &TypeId) -> &Self::Output {
        self.get(id).expect("no entry found for key")
    }
}

impl Deref for EnumLayouts {
    type Target = Rows;
    fn deref(&self) -> &Rows {
        let Some(pages) = &self.pages else {
            return &self.rows;
        };
        self.complete.get_or_init(|| {
            pages
                .profile
                .counter("std.layout_pages.full_materializations", 1);
            let mut all = self.rows.clone();
            all.extend(pages.index.iter().map(|(&id, p)| (id, p.get().clone())));
            all
        })
    }
}
impl DerefMut for EnumLayouts {
    fn deref_mut(&mut self) -> &mut Rows {
        if let Some(pages) = self.pages.take() {
            if let Some(all) = self.complete.take() {
                self.rows = all;
            } else {
                pages
                    .profile
                    .counter("std.layout_pages.full_materializations", 1);
                self.rows
                    .extend(pages.index.iter().map(|(&id, p)| (id, p.get().clone())));
            }
        }
        &mut self.rows
    }
}

impl IntoIterator for EnumLayouts {
    type Item = (TypeId, EnumLayoutFact);
    type IntoIter = std::collections::hash_map::IntoIter<TypeId, EnumLayoutFact>;
    fn into_iter(mut self) -> Self::IntoIter {
        self.deref_mut();
        self.rows.into_iter()
    }
}

impl<'a> IntoIterator for &'a EnumLayouts {
    type Item = (&'a TypeId, &'a EnumLayoutFact);
    type IntoIter = std::collections::hash_map::Iter<'a, TypeId, EnumLayoutFact>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl Serialize for EnumLayouts {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        etas_utils::serde_ordered::map(self, serializer)
    }
}
