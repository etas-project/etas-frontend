//! A parent link usually identifies a single expression, statement or block.
//! Store those links as a tag and checked ID. Compound body descriptors and
//! large IDs retain their complete representation in a side table.
use super::{HirBodyKind, HirBodyRef, HirOwner};
use crate::{
    HirBlockId, HirExprId, HirHandlerArmId, HirItemId, HirModuleId, HirPatId, HirStmtId, ImageMap,
    id_directory::IdDirectory,
};
use etas_core::Idx;
use serde::{Deserialize, Deserializer, Serialize, Serializer, de::DeserializeOwned};
use std::{collections::HashMap, hash::Hash};

#[derive(Clone, Debug, etas_core::RetainedSize)]
pub struct OwnerMap<I>(Storage<I>);

#[derive(Clone, Debug, etas_core::RetainedSize)]
enum Storage<I> {
    Building(HashMap<I, HirOwner>),
    Installed {
        ids: IdDirectory,
        links: Box<[u32]>,
        extra: Box<[(usize, HirOwner)]>,
    },
}

const MASK: u32 = (1 << 28) - 1;
const EXTRA: u32 = 15;

fn pack(slot: usize, owner: HirOwner, extra: &mut Vec<(usize, HirOwner)>) -> u32 {
    let (tag, id) = match owner {
        HirOwner::Expr(id) => (0, id.0),
        HirOwner::Stmt(id) => (1, id.0),
        HirOwner::Block(id) => (2, id.0),
        HirOwner::Pattern(id) => (3, id.0),
        HirOwner::Item(id) => (4, id.0),
        HirOwner::HandlerArm(id) => (5, id.0),
        HirOwner::Module(id) => (6, id.0),
        HirOwner::Body(body) => match body.kind {
            HirBodyKind::Flow => (7, body.item.0),
            HirBodyKind::Tool => (8, body.item.0),
            HirBodyKind::Agent => (9, body.item.0),
            HirBodyKind::TopLevelLet => (10, body.item.0),
            _ => (EXTRA, 0),
        },
    };
    if tag != EXTRA && id <= MASK {
        return (tag << 28) | id;
    }
    extra.push((slot, owner));
    EXTRA << 28
}

fn unpack(slot: usize, word: u32, extra: &[(usize, HirOwner)]) -> HirOwner {
    let id = word & MASK;
    match word >> 28 {
        0 => HirOwner::Expr(HirExprId(id)),
        1 => HirOwner::Stmt(HirStmtId(id)),
        2 => HirOwner::Block(HirBlockId(id)),
        3 => HirOwner::Pattern(HirPatId(id)),
        4 => HirOwner::Item(HirItemId(id)),
        5 => HirOwner::HandlerArm(HirHandlerArmId(id)),
        6 => HirOwner::Module(HirModuleId(id)),
        tag @ 7..=10 => HirOwner::Body(HirBodyRef::new(
            HirItemId(id),
            match tag {
                7 => HirBodyKind::Flow,
                8 => HirBodyKind::Tool,
                9 => HirBodyKind::Agent,
                _ => HirBodyKind::TopLevelLet,
            },
        )),
        EXTRA => {
            extra[extra
                .binary_search_by_key(&slot, |entry| entry.0)
                .expect("encoded full owner")]
            .1
        }
        _ => unreachable!("packed owner tag"),
    }
}

impl<I> Default for OwnerMap<I> {
    fn default() -> Self {
        Self(Storage::Building(HashMap::new()))
    }
}
impl<I: Idx + Eq + Hash> OwnerMap<I> {
    pub fn get(&self, id: &I) -> Option<HirOwner> {
        match &self.0 {
            Storage::Building(map) => map.get(id).copied(),
            Storage::Installed { ids, links, extra } => {
                let slot = ids.position(id.into_usize() as u32)?;
                Some(unpack(slot, links[slot], extra))
            }
        }
    }
    pub fn len(&self) -> usize {
        match &self.0 {
            Storage::Building(rows) => rows.len(),
            Storage::Installed { ids, .. } => ids.len(),
        }
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    pub fn contains_key(&self, id: &I) -> bool {
        self.get(id).is_some()
    }
    pub fn iter(&self) -> Box<dyn Iterator<Item = (I, HirOwner)> + '_> {
        match &self.0 {
            Storage::Building(map) => Box::new(map.iter().map(|(&id, &o)| (id, o))),
            Storage::Installed { ids, links, extra } => Box::new(
                ids.iter()
                    .zip(links.iter())
                    .enumerate()
                    .map(|(slot, (id, &link))| (I::from_u32(id), unpack(slot, link, extra))),
            ),
        }
    }
    fn editable(&mut self) -> &mut HashMap<I, HirOwner> {
        if matches!(self.0, Storage::Installed { .. }) {
            self.0 = Storage::Building(self.iter().collect());
        }
        let Storage::Building(map) = &mut self.0 else {
            unreachable!()
        };
        map
    }
    pub fn insert(&mut self, id: I, owner: HirOwner) -> Option<HirOwner> {
        self.editable().insert(id, owner)
    }
    pub(crate) fn retain(&mut self, mut keep: impl FnMut(&I) -> bool) {
        self.editable().retain(|id, _| keep(id));
    }
}

impl<I: Idx + Ord + Hash + Serialize> Serialize for OwnerMap<I> {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        let mut rows: Vec<_> = self.iter().collect();
        if matches!(self.0, Storage::Building(_)) {
            rows.sort_unstable_by_key(|r| r.0);
        }
        crate::serialize_sorted_image_map(&rows, s)
    }
}

impl<'de, I: Idx + Ord + Hash + DeserializeOwned> Deserialize<'de> for OwnerMap<I> {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        if crate::image::compiler_indexes() {
            return HashMap::deserialize(d).map(|m| Self(Storage::Building(m)));
        }
        let rows = ImageMap::<I, HirOwner>::decode_sorted_rows(d)?;
        Ok(Self::from_sorted(rows))
    }
}
impl<I: Idx + Ord + Hash> OwnerMap<I> {
    pub(crate) fn freeze(&mut self) {
        if let Storage::Building(map) = &mut self.0 {
            let mut rows = std::mem::take(map).into_iter().collect::<Vec<_>>();
            rows.sort_unstable_by_key(|r| r.0);
            *self = Self::from_sorted(rows);
        }
    }
    fn from_sorted(rows: Vec<(I, HirOwner)>) -> Self {
        let ids = IdDirectory::from_sorted(rows.iter().map(|r| r.0.into_usize() as u32));
        let mut extra = Vec::new();
        let links = rows
            .into_iter()
            .enumerate()
            .map(|(slot, (_, owner))| pack(slot, owner, &mut extra))
            .collect();
        Self(Storage::Installed {
            ids,
            links,
            extra: extra.into_boxed_slice(),
        })
    }
}
