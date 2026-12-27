//! Origins are editable while assembling HIR. A one-shot FIR request freezes
//! the ordinary rows, preserving random access for diagnostic queries. New
//! contextual constructors and literal markers stay in a small writable map.
use super::HirOrigin;
use crate::ImageMap;
use serde::{Deserialize, Serialize, Serializer, de::DeserializeOwned, ser::SerializeMap};
use std::{collections::HashMap, hash::Hash, ops::Index, sync::Arc};

#[derive(Clone, Debug, etas_core::RetainedSize, Deserialize)]
#[serde(transparent, bound(deserialize = "K: Deserialize<'de>"))]
pub struct OriginMap<K: Eq + Hash> {
    entries: HashMap<K, HirOrigin>,
    #[serde(skip)]
    archive: Option<Arc<ImageMap<K, HirOrigin>>>,
}

impl<K: Eq + Hash> Default for OriginMap<K> {
    fn default() -> Self {
        Self {
            entries: HashMap::new(),
            archive: None,
        }
    }
}

impl<K: Ord + Hash + DeserializeOwned + Copy> OriginMap<K> {
    pub(crate) fn freeze(&mut self) -> Result<(), String>
    where
        K: Serialize,
    {
        if self.archive.is_some() || self.entries.len() < 256 {
            return Ok(());
        }
        let mut rows = Vec::with_capacity(self.entries.len());
        for (key, origin) in std::mem::take(&mut self.entries) {
            if origin.is_collection_literal() {
                self.entries.insert(key, origin);
            } else {
                rows.push((key, origin));
            }
        }
        rows.sort_unstable_by_key(|row| row.0);
        self.archive = Some(Arc::new(ImageMap::from_sorted_rows(&rows)?));
        Ok(())
    }

    pub(crate) fn keep_literals(&mut self) {
        self.archive = None;
        self.entries
            .retain(|_, origin| origin.is_collection_literal());
        self.entries.shrink_to_fit();
    }

    pub(super) fn literals(&self) -> impl Iterator<Item = (&K, &HirOrigin)> {
        self.entries
            .iter()
            .filter(|(_, origin)| origin.is_collection_literal())
    }

    pub(super) fn literal(&self, key: &K) -> bool {
        self.entries
            .get(key)
            .is_some_and(HirOrigin::is_collection_literal)
    }

    pub fn get(&self, key: &K) -> Option<&HirOrigin> {
        self.entries
            .get(key)
            .or_else(|| self.archive.as_ref()?.get(key))
    }
    pub fn insert(&mut self, key: K, value: HirOrigin) -> Option<HirOrigin> {
        self.entries
            .insert(key, value)
            .or_else(|| self.archive.as_ref()?.get(&key).cloned())
    }
    pub fn contains_key(&self, key: &K) -> bool {
        self.get(key).is_some()
    }
    pub fn iter(&self) -> impl Iterator<Item = (&K, &HirOrigin)> {
        self.entries.iter().chain(
            self.archive
                .iter()
                .flat_map(|table| table.iter())
                .filter(|(key, _)| !self.entries.contains_key(key)),
        )
    }
    pub fn values(&self) -> impl Iterator<Item = &HirOrigin> {
        self.iter().map(|(_, origin)| origin)
    }
    pub fn retain(&mut self, predicate: impl FnMut(&K, &mut HirOrigin) -> bool) {
        if let Some(table) = self.archive.take() {
            for (&key, origin) in table.iter() {
                self.entries.entry(key).or_insert_with(|| origin.clone());
            }
        }
        self.entries.retain(predicate);
    }
}

impl<K: Ord + Hash + DeserializeOwned + Copy> PartialEq for OriginMap<K> {
    fn eq(&self, other: &Self) -> bool {
        self.iter()
            .all(|(key, value)| other.get(key) == Some(value))
            && other.iter().all(|(key, _)| self.contains_key(key))
    }
}

impl<K: Ord + Hash + DeserializeOwned + Copy> Index<&K> for OriginMap<K> {
    type Output = HirOrigin;
    fn index(&self, key: &K) -> &HirOrigin {
        self.get(key).expect("known origin")
    }
}

impl<K: Ord + Hash + DeserializeOwned + Copy> IntoIterator for OriginMap<K> {
    type Item = (K, HirOrigin);
    type IntoIter = std::collections::hash_map::IntoIter<K, HirOrigin>;
    fn into_iter(mut self) -> Self::IntoIter {
        if self.archive.is_some() {
            self.retain(|_, _| true);
        }
        self.entries.into_iter()
    }
}

impl<'a, K: Ord + Hash + DeserializeOwned + Copy> IntoIterator for &'a OriginMap<K> {
    type Item = (&'a K, &'a HirOrigin);
    type IntoIter = Box<dyn Iterator<Item = Self::Item> + 'a>;
    fn into_iter(self) -> Self::IntoIter {
        Box::new(self.iter())
    }
}

impl<K: Eq + Hash> Extend<(K, HirOrigin)> for OriginMap<K> {
    fn extend<T: IntoIterator<Item = (K, HirOrigin)>>(&mut self, iter: T) {
        self.entries.extend(iter);
    }
}

impl<K: Serialize + Ord + Hash + DeserializeOwned + Copy> Serialize for OriginMap<K> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        if !crate::image::compiler_indexes() {
            return serializer.serialize_map(Some(0))?.end();
        }
        if self.archive.is_none() {
            return crate::serde_ordered::map(&self.entries, serializer);
        }
        let mut rows = self.iter().collect::<Vec<_>>();
        rows.sort_unstable_by_key(|(key, _)| **key);
        serializer.collect_map(rows)
    }
}
