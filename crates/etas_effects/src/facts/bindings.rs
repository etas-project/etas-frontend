//! Stable, ordered parameter bindings. A target and a callable origin can
//! each contain five fingerprints. Most invocation frames bind one or two
//! parameters, so a tree node with eleven inline slots dwarfs its payload.
use super::CallableValueOrigin;
use crate::{ParameterCallTarget as Target, SharedSet};
use serde::{Deserialize, Serialize};
use std::{collections::BTreeMap, fmt, sync::Arc};

pub type Origins = SharedSet<CallableValueOrigin>;

#[derive(Default, Clone, PartialEq, Eq, PartialOrd, Ord, etas_core::RetainedSize)]
pub struct OriginBindings(Option<Arc<Vec<(Target, Origins)>>>);

impl OriginBindings {
    pub fn len(&self) -> usize {
        self.rows().len()
    }

    pub fn is_empty(&self) -> bool {
        self.rows().is_empty()
    }

    fn rows(&self) -> &[(Target, Origins)] {
        self.0.as_deref().map_or(&[], Vec::as_slice)
    }

    pub fn contains_key(&self, key: &Target) -> bool {
        self.get(key).is_some()
    }

    pub fn get(&self, key: &Target) -> Option<&Origins> {
        let rows = self.rows();
        rows.binary_search_by(|(target, _)| target.cmp(key))
            .ok()
            .map(|i| &rows[i].1)
    }

    pub fn get_or_insert(&mut self, key: Target) -> &mut Origins {
        let data = self
            .0
            .get_or_insert_with(|| Arc::new(Vec::with_capacity(1)));
        let rows = Arc::make_mut(data);
        let i = match rows.binary_search_by(|(target, _)| target.cmp(&key)) {
            Ok(i) => i,
            Err(i) => {
                rows.insert(i, (key, Origins::default()));
                i
            }
        };
        &mut rows[i].1
    }

    pub(crate) fn retain(&mut self, mut keep: impl FnMut(&Target, &Origins) -> bool) {
        let Some(rows) = &mut self.0 else { return };
        if let Some(first) = rows.iter().position(|(target, value)| !keep(target, value)) {
            let rows = Arc::make_mut(rows);
            let mut index = 0;
            rows.retain(|(target, value)| {
                let live = index < first || (index > first && keep(target, value));
                index += 1;
                live
            });
            if rows.is_empty() {
                self.0 = None;
            }
        }
    }

    pub fn insert(&mut self, key: Target, value: Origins) {
        *self.get_or_insert(key) = value;
    }

    pub fn iter(&self) -> impl Iterator<Item = (&Target, &Origins)> {
        self.rows().iter().map(|(key, origins)| (key, origins))
    }

    pub fn iter_mut(&mut self) -> impl Iterator<Item = (&Target, &mut Origins)> {
        self.0
            .iter_mut()
            .flat_map(|rows| Arc::make_mut(rows))
            .map(|(key, origins)| (&*key, origins))
    }

    pub fn keys(&self) -> impl Iterator<Item = &Target> {
        self.rows().iter().map(|(key, _)| key)
    }

    pub fn values(&self) -> impl Iterator<Item = &Origins> {
        self.rows().iter().map(|(_, origins)| origins)
    }
}

impl FromIterator<(Target, Origins)> for OriginBindings {
    fn from_iter<I: IntoIterator<Item = (Target, Origins)>>(iter: I) -> Self {
        let mut result = Self::default();
        for (key, origins) in iter {
            result.insert(key, origins);
        }
        result
    }
}

impl IntoIterator for OriginBindings {
    type Item = (Target, Origins);
    type IntoIter = std::vec::IntoIter<Self::Item>;
    fn into_iter(self) -> Self::IntoIter {
        self.0
            .map(Arc::unwrap_or_clone)
            .unwrap_or_default()
            .into_iter()
    }
}

impl fmt::Debug for OriginBindings {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_map().entries(self.iter()).finish()
    }
}

// Preserve the sorted map wire contract across both cache and SDK readers.
impl Serialize for OriginBindings {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_map(self.iter())
    }
}

impl<'de> Deserialize<'de> for OriginBindings {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        Ok(BTreeMap::<Target, Origins>::deserialize(d)?
            .into_iter()
            .collect())
    }
}

impl<'a> IntoIterator for &'a OriginBindings {
    type Item = (&'a Target, &'a Origins);
    type IntoIter = std::iter::Map<
        std::slice::Iter<'a, (Target, Origins)>,
        fn(&'a (Target, Origins)) -> Self::Item,
    >;
    fn into_iter(self) -> Self::IntoIter {
        self.rows()
            .iter()
            .map(|(target, origins)| (target, origins))
    }
}

impl<const N: usize> From<[(Target, Origins); N]> for OriginBindings {
    fn from(rows: [(Target, Origins); N]) -> Self {
        rows.into_iter().collect()
    }
}

impl std::ops::Index<&Target> for OriginBindings {
    type Output = Origins;
    fn index(&self, target: &Target) -> &Origins {
        self.get(target).expect("missing parameter binding")
    }
}
