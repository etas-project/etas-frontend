//! Local variables are allocated by unification, including scratch variables
//! with no remaining uses. Number concrete rows in store order and referenced
//! variables by first appearance in a deterministic typed layout. This keeps
//! aliasing while removing unused inference slots from the revision identity.
use super::{Type, TypeStore};
use serde::{Deserialize, Deserializer, Serializer};
use std::{cell::RefCell, sync::Arc};

#[derive(Clone, Debug, Default, PartialEq, Eq, etas_core::RetainedSize)]
pub struct RevisionTypeMap {
    base: u32,
    forward: Arc<Vec<u32>>,
    inverse: Arc<Vec<u32>>,
}

thread_local! {
    static MAP:RefCell<Option<(RevisionTypeMap,bool)>>=const {RefCell::new(None)};
}
struct Reset(Option<(RevisionTypeMap, bool)>);
impl Drop for Reset {
    fn drop(&mut self) {
        MAP.set(self.0.take())
    }
}

impl RevisionTypeMap {
    /// Recompute identities in the receiving revision, outside wire coordinates.
    pub fn with_native_ids<T>(job: impl FnOnce() -> T) -> T {
        let _reset = Reset(MAP.take());
        job()
    }
    pub fn local_ids(&self) -> &[u32] {
        &self.inverse
    }
    /// The caller serializes all concrete local rows and typed sites in
    /// stable order. A later query for an unseen variable is a cache miss.
    pub fn bind<T>(store: &TypeStore, layout: impl FnOnce() -> Option<T>) -> Option<(Self, T)> {
        let base = store.base_len() as u32;
        let mut forward = Vec::new();
        let mut inverse = Vec::new();
        for (i, ty) in store.local_types().iter().enumerate() {
            if let Type::Var(var) = ty {
                if var.0 != base + i as u32 {
                    return None;
                }
                forward.push(u32::MAX);
            } else {
                forward.push(base + inverse.len() as u32);
                inverse.push(base + i as u32);
            }
        }
        let map = Self {
            base,
            forward: forward.into(),
            inverse: inverse.into(),
        };
        let _reset = Reset(MAP.replace(Some((map, true))));
        let value = layout()?;
        Some((MAP.take()?.0, value))
    }

    pub fn scope<T>(&self, job: impl FnOnce() -> T) -> T {
        let _reset = Reset(MAP.replace(Some((self.clone(), false))));
        job()
    }
    fn translate(raw: u32, encode: bool) -> Option<u32> {
        MAP.with_borrow_mut(|binding| {
            let Some((map, building)) = binding else {
                return Some(raw);
            };
            if raw < map.base {
                return Some(raw);
            }
            let slot = (raw - map.base) as usize;
            if !encode {
                return map.inverse.get(slot).copied();
            }
            let value = *map.forward.get(slot)?;
            if value != u32::MAX {
                return Some(value);
            }
            if !*building {
                return None;
            }
            let new = map.base + map.inverse.len() as u32;
            Arc::get_mut(&mut map.forward)?[slot] = new;
            Arc::get_mut(&mut map.inverse)?.push(raw);
            Some(new)
        })
    }
}
pub(super) fn serialize<S: Serializer>(id: &u32, s: S) -> Result<S::Ok, S::Error> {
    s.serialize_u32(
        RevisionTypeMap::translate(*id, true)
            .ok_or_else(|| serde::ser::Error::custom("unresolved type in revision"))?,
    )
}
pub(super) fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<u32, D::Error> {
    RevisionTypeMap::translate(u32::deserialize(d)?, false)
        .ok_or_else(|| serde::de::Error::custom("unmapped type in revision"))
}
