//! Most lexical scopes and member overload sets contain at most three symbols.
//! Keep their IDs inside the owning record. Larger lists remain growable during lowering.
use crate::SymbolId;
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use std::{fmt, ops::Deref};

const INLINE: usize = 3;
#[derive(Clone, etas_core::RetainedSize)]
pub struct SymbolIds(Storage);

#[derive(Clone, etas_core::RetainedSize)]
enum Storage {
    Inline { ids: [SymbolId; INLINE], len: u8 },
    Many(Box<Vec<SymbolId>>),
}

impl Default for SymbolIds {
    fn default() -> Self {
        Self(Storage::Inline {
            ids: [SymbolId(0); INLINE],
            len: 0,
        })
    }
}

impl SymbolIds {
    fn insert(&mut self, at: usize, id: SymbolId) {
        match &mut self.0 {
            Storage::Many(ids) => ids.insert(at, id),
            Storage::Inline { ids, len } if (*len as usize) < INLINE => {
                ids.copy_within(at..*len as usize, at + 1);
                ids[at] = id;
                *len += 1;
            }
            Storage::Inline { ids, .. } => {
                let mut values = Vec::with_capacity(INLINE * 2);
                values.extend_from_slice(ids);
                values.insert(at, id);
                self.0 = Storage::Many(Box::new(values));
            }
        }
    }
    pub(crate) fn push(&mut self, id: SymbolId) {
        self.insert(self.len(), id);
    }
    pub(crate) fn insert_sorted(&mut self, id: SymbolId) {
        if let Err(at) = self.binary_search(&id) {
            self.insert(at, id);
        }
    }
}

impl Deref for SymbolIds {
    type Target = [SymbolId];
    fn deref(&self) -> &Self::Target {
        match &self.0 {
            Storage::Inline { ids, len } => &ids[..*len as usize],
            Storage::Many(ids) => ids.as_slice(),
        }
    }
}
impl AsRef<[SymbolId]> for SymbolIds {
    fn as_ref(&self) -> &[SymbolId] {
        self
    }
}
impl<T: AsRef<[SymbolId]>> PartialEq<T> for SymbolIds {
    fn eq(&self, other: &T) -> bool {
        self.as_ref() == other.as_ref()
    }
}
impl Eq for SymbolIds {}

impl<'a> IntoIterator for &'a SymbolIds {
    type Item = &'a SymbolId;
    type IntoIter = std::slice::Iter<'a, SymbolId>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}
impl fmt::Debug for SymbolIds {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&**self, f)
    }
}
impl Serialize for SymbolIds {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        self.as_ref().serialize(s)
    }
}
impl<'de> Deserialize<'de> for SymbolIds {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let values = Vec::<SymbolId>::deserialize(d)?;
        if values.len() > INLINE {
            return Ok(Self(Storage::Many(Box::new(values))));
        }
        let mut ids = [SymbolId(0); INLINE];
        ids[..values.len()].copy_from_slice(&values);
        Ok(Self(Storage::Inline {
            ids,
            len: values.len() as u8,
        }))
    }
}
