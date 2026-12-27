//! Runtime tables indexed by checked node IDs. Keep the values in key order.
//! Dense runs need only the first ID. Sparse IDs share a 64-bit presence mask
//! when that costs less than listing the IDs individually.
use crate::{ImageMap, serialize_sorted_image_map};
use etas_core::Idx;
use serde::{Deserialize, Deserializer, Serialize, Serializer, de::DeserializeOwned};
use std::{collections::HashMap, hash::Hash};

#[derive(Debug, Clone, etas_core::RetainedSize)]
pub struct ImageIdMap<I, V>(Storage<I, V>);

#[derive(Debug, Clone, etas_core::RetainedSize)]
enum Storage<I, V> {
    Building(HashMap<I, V>),
    Installed {
        keys: crate::id_directory::IdDirectory,
        values: Box<[V]>,
    },
}

impl<I, V> Default for ImageIdMap<I, V> {
    fn default() -> Self {
        Self(Storage::Building(HashMap::new()))
    }
}
impl<I, V> From<HashMap<I, V>> for ImageIdMap<I, V> {
    fn from(rows: HashMap<I, V>) -> Self {
        Self(Storage::Building(rows))
    }
}
impl<I: Idx + Ord + Hash, V> ImageIdMap<I, V> {
    pub fn get(&self, key: &I) -> Option<&V> {
        match &self.0 {
            Storage::Building(map) => map.get(key),
            Storage::Installed { keys, values } => {
                values.get(keys.position(key.into_usize() as u32)?)
            }
        }
    }
    pub fn contains_key(&self, key: &I) -> bool {
        self.get(key).is_some()
    }
    pub fn iter(&self) -> Box<dyn Iterator<Item = (I, &V)> + '_> {
        match &self.0 {
            Storage::Building(map) => Box::new(map.iter().map(|(&k, v)| (k, v))),
            Storage::Installed { keys, values } => {
                Box::new(keys.iter().map(I::from_u32).zip(values.iter()))
            }
        }
    }
    pub fn values(&self) -> Box<dyn Iterator<Item = &V> + '_> {
        match &self.0 {
            Storage::Building(map) => Box::new(map.values()),
            Storage::Installed { values, .. } => Box::new(values.iter()),
        }
    }
    pub fn len(&self) -> usize {
        match &self.0 {
            Storage::Building(map) => map.len(),
            Storage::Installed { values, .. } => values.len(),
        }
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    pub fn editable(&mut self) -> &mut HashMap<I, V> {
        if matches!(self.0, Storage::Installed { .. }) {
            let Storage::Installed { keys, values } = std::mem::take(self).0 else {
                unreachable!()
            };
            self.0 = Storage::Building(
                keys.iter()
                    .map(I::from_u32)
                    .zip(values.into_vec())
                    .collect(),
            );
        }
        let Storage::Building(map) = &mut self.0 else {
            unreachable!()
        };
        map
    }
    pub fn insert(&mut self, key: I, value: V) -> Option<V> {
        self.editable().insert(key, value)
    }
}
impl<I: Idx + Ord + Hash, V> std::ops::Index<&I> for ImageIdMap<I, V> {
    type Output = V;
    fn index(&self, key: &I) -> &V {
        self.get(key).expect("known node ID")
    }
}
impl<I: Idx + Ord + Hash + Serialize, V: Serialize> Serialize for ImageIdMap<I, V> {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        let mut rows: Vec<_> = self.iter().collect();
        if matches!(self.0, Storage::Building(_)) {
            rows.sort_unstable_by_key(|r| r.0);
        }
        serialize_sorted_image_map(&rows, s)
    }
}
impl<'de, I: Idx + Ord + Hash + DeserializeOwned, V: DeserializeOwned> Deserialize<'de>
    for ImageIdMap<I, V>
{
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        if crate::image::compiler_indexes() {
            return HashMap::deserialize(d).map(Self::from);
        }
        let rows = ImageMap::<I, V>::decode_sorted_rows(d)?;
        Ok(Self::from_sorted(rows))
    }
}
impl<I: Idx + Ord + Hash, V> ImageIdMap<I, V> {
    pub(crate) fn freeze(&mut self) {
        if let Storage::Building(map) = &mut self.0 {
            let mut rows = std::mem::take(map).into_iter().collect::<Vec<_>>();
            rows.sort_unstable_by_key(|r| r.0);
            *self = Self::from_sorted(rows);
        }
    }
    fn from_sorted(rows: Vec<(I, V)>) -> Self {
        let keys = crate::id_directory::IdDirectory::from_sorted(
            rows.iter().map(|r| r.0.into_usize() as u32),
        );
        let values = rows.into_iter().map(|(_, v)| v).collect();
        Self(Storage::Installed { keys, values })
    }
}
