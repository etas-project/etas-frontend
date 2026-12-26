use crate::id_directory::IdDirectory;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

#[derive(Clone, Debug, etas_core::RetainedSize)]
pub(super) enum ArenaIds {
    Building(Vec<u32>),
    Installed(IdDirectory),
}

pub(super) enum StoredIds<'a> {
    Dense(std::ops::Range<usize>),
    Building(std::iter::Copied<std::slice::Iter<'a, u32>>),
    Installed(Box<dyn Iterator<Item = u32> + 'a>),
}

impl<'a> StoredIds<'a> {
    pub(super) fn new(ids: Option<&'a ArenaIds>, len: usize) -> Self {
        match ids {
            None => Self::Dense(0..len),
            Some(ArenaIds::Building(ids)) => Self::Building(ids.iter().copied()),
            Some(ArenaIds::Installed(ids)) => Self::Installed(ids.iter()),
        }
    }
}

impl Iterator for StoredIds<'_> {
    type Item = u32;
    fn next(&mut self) -> Option<u32> {
        match self {
            Self::Dense(ids) => ids.next().map(|id| id as u32),
            Self::Building(ids) => ids.next(),
            Self::Installed(ids) => ids.next(),
        }
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        match self {
            Self::Dense(ids) => ids.size_hint(),
            Self::Building(ids) => ids.size_hint(),
            Self::Installed(ids) => ids.size_hint(),
        }
    }
}

impl ArenaIds {
    pub(super) fn position(&self, id: u32) -> Option<usize> {
        match self {
            Self::Building(ids) => ids.binary_search(&id).ok(),
            Self::Installed(ids) => ids.position(id),
        }
    }
    pub(super) fn push(&mut self, id: u32) {
        if let Self::Installed(ids) = self {
            *self = Self::Building(ids.iter().collect());
        }
        let Self::Building(ids) = self else {
            unreachable!()
        };
        ids.push(id)
    }
}
impl Serialize for ArenaIds {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        match self {
            Self::Building(ids) => ids.serialize(s),
            Self::Installed(ids) => {
                use serde::ser::SerializeSeq;
                let mut seq = s.serialize_seq(Some(ids.len()))?;
                for id in ids.iter() {
                    seq.serialize_element(&id)?;
                }
                seq.end()
            }
        }
    }
}
impl<'de> Deserialize<'de> for ArenaIds {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let ids = Vec::<u32>::deserialize(d)?;
        if crate::image::compiler_indexes() {
            return Ok(Self::Building(ids));
        }
        if !ids.windows(2).all(|p| p[0] < p[1]) {
            return Err(serde::de::Error::custom("unordered checked arena IDs"));
        }
        Ok(Self::Installed(IdDirectory::from_sorted(
            ids.iter().copied(),
        )))
    }
}
