//! Unit, item, and symbol projections reference one immutable final summary.
//! Validation may attach new evidence to a single projection via get_mut.
use crate::EffectSummary;
use std::{
    collections::{HashMap, hash_map},
    hash::Hash,
    sync::Arc,
};

type Summary = Arc<EffectSummary>;

#[derive(Clone, Debug, PartialEq, Eq, etas_core::RetainedSize)]
pub struct SummaryMap<K: Eq + Hash>(HashMap<K, Summary>);

impl<K: Eq + Hash> Default for SummaryMap<K> {
    fn default() -> Self {
        Self(HashMap::new())
    }
}

impl<K: Eq + Hash> SummaryMap<K> {
    pub fn len(&self) -> usize {
        self.0.len()
    }
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
    pub fn capacity(&self) -> usize {
        self.0.capacity()
    }
    pub fn shrink_to_fit(&mut self) {
        self.0.shrink_to_fit()
    }
    pub fn clear(&mut self) {
        self.0.clear();
    }
    pub fn remove(&mut self, key: &K) -> Option<EffectSummary> {
        self.0.remove(key).map(Arc::unwrap_or_clone)
    }
    pub fn values_mut(&mut self) -> impl Iterator<Item = &mut EffectSummary> {
        self.0.values_mut().map(Arc::make_mut)
    }
    pub fn values(&self) -> impl Iterator<Item = &EffectSummary> {
        self.0.values().map(Arc::as_ref)
    }
    pub(crate) fn get_or_default(&mut self, key: K) -> &mut EffectSummary {
        Arc::make_mut(self.0.entry(key).or_default())
    }
    pub fn keys(&self) -> hash_map::Keys<'_, K, Summary> {
        self.0.keys()
    }
    pub fn contains_key(&self, key: &K) -> bool {
        self.0.contains_key(key)
    }
    pub fn iter(&self) -> <&Self as IntoIterator>::IntoIter {
        self.into_iter()
    }
    pub fn get(&self, key: &K) -> Option<&EffectSummary> {
        self.0.get(key).map(Arc::as_ref)
    }
    pub fn get_mut(&mut self, key: &K) -> Option<&mut EffectSummary> {
        self.0.get_mut(key).map(Arc::make_mut)
    }
    pub(crate) fn shared(&self) -> &HashMap<K, Summary> {
        &self.0
    }
    pub fn insert(&mut self, key: K, value: impl Into<Summary>) {
        self.0.insert(key, value.into());
    }
    pub fn extend(&mut self, other: Self) {
        self.0.extend(other.0);
    }
    pub fn retain(&mut self, mut keep: impl FnMut(&K, &EffectSummary) -> bool) {
        self.0.retain(|key, value| keep(key, value))
    }
}

impl<K: Eq + Hash> std::ops::Index<&K> for SummaryMap<K> {
    type Output = EffectSummary;
    fn index(&self, key: &K) -> &EffectSummary {
        &self.0[key]
    }
}

impl<K: Eq + Hash> IntoIterator for SummaryMap<K> {
    type Item = (K, Summary);
    type IntoIter = hash_map::IntoIter<K, Summary>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

impl<'a, K: Eq + Hash> IntoIterator for &'a SummaryMap<K> {
    type Item = (&'a K, &'a EffectSummary);
    type IntoIter =
        std::iter::Map<hash_map::Iter<'a, K, Summary>, fn((&'a K, &'a Summary)) -> Self::Item>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.iter().map(|(id, value)| (id, value.as_ref()))
    }
}

impl<K: Eq + Hash, T: Into<Summary>> FromIterator<(K, T)> for SummaryMap<K> {
    fn from_iter<I: IntoIterator<Item = (K, T)>>(iter: I) -> Self {
        Self(iter.into_iter().map(|(id, row)| (id, row.into())).collect())
    }
}

impl<K: Eq + Hash + Ord + serde::Serialize> serde::Serialize for SummaryMap<K> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        etas_utils::serde_ordered::map(&self.0, serializer)
    }
}

impl<'de, K: Eq + Hash + serde::Deserialize<'de>> serde::Deserialize<'de> for SummaryMap<K> {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        HashMap::deserialize(d).map(Self)
    }
}

impl<K: Eq + Hash, const N: usize> From<[(K, EffectSummary); N]> for SummaryMap<K> {
    fn from(rows: [(K, EffectSummary); N]) -> Self {
        rows.into_iter().collect()
    }
}
