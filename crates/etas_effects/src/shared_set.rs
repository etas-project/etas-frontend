//! Small ordered sets used in many snapshots of the same effect state.
//! An empty set occupies one pointer and a singleton needs no spare tree
//! nodes. A transfer only copies a shared buffer when it changes the set.
use serde::{Deserialize, Serialize};
use std::{fmt, sync::Arc};

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct SharedSet<T>(Option<Arc<Vec<T>>>);

impl<T> Default for SharedSet<T> {
    fn default() -> Self {
        Self(None)
    }
}

impl<T> SharedSet<T> {
    fn values(&self) -> &[T] {
        self.0.as_deref().map_or(&[], Vec::as_slice)
    }

    pub fn first(&self) -> Option<&T> {
        self.values().first()
    }

    pub fn iter(&self) -> std::slice::Iter<'_, T> {
        self.values().iter()
    }

    pub fn len(&self) -> usize {
        self.values().len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_none()
    }
}

impl<T: Ord> SharedSet<T> {
    pub fn contains(&self, value: &T) -> bool {
        self.values().binary_search(value).is_ok()
    }

    pub fn is_subset(&self, other: &Self) -> bool {
        self.len() <= other.len()
            && (std::ptr::eq(self.values(), other.values())
                || self.iter().all(|v| other.contains(v)))
    }
}

impl<T: Ord + Clone> SharedSet<T> {
    pub fn insert(&mut self, value: T) -> bool {
        let Some(values) = &mut self.0 else {
            self.0 = Some(Arc::new(vec![value]));
            return true;
        };
        let Err(index) = values.binary_search(&value) else {
            return false;
        };
        Arc::make_mut(values).insert(index, value);
        true
    }

    pub fn remove(&mut self, value: &T) -> bool {
        let Some(values) = &mut self.0 else {
            return false;
        };
        let Ok(index) = values.binary_search(value) else {
            return false;
        };
        if values.len() == 1 {
            self.0 = None;
        } else {
            Arc::make_mut(values).remove(index);
        }
        true
    }

    pub fn retain(&mut self, keep: impl FnMut(&T) -> bool) {
        if let Some(values) = &mut self.0 {
            Arc::make_mut(values).retain(keep);
            if values.is_empty() {
                self.0 = None;
            }
        }
    }

    pub(crate) fn union_assign(&mut self, other: &Self) -> bool {
        if other.is_subset(self) {
            return false;
        }
        if self.is_subset(other) {
            self.clone_from(other);
            return true;
        }
        let mut merged = Vec::with_capacity(self.len() + other.len());
        let mut left = std::mem::take(self).into_iter().peekable();
        for right in other {
            while left.peek().is_some_and(|v| v < right) {
                merged.push(left.next().unwrap());
            }
            if left.peek() != Some(right) {
                merged.push(right.clone());
            }
        }
        merged.extend(left);
        self.0 = Some(Arc::new(merged));
        true
    }
}

impl<T: Ord> FromIterator<T> for SharedSet<T> {
    fn from_iter<I: IntoIterator<Item = T>>(iter: I) -> Self {
        let mut values: Vec<_> = iter.into_iter().collect();
        values.sort();
        values.dedup();
        Self((!values.is_empty()).then(|| Arc::new(values)))
    }
}

impl<T: Ord, const N: usize> From<[T; N]> for SharedSet<T> {
    fn from(values: [T; N]) -> Self {
        values.into_iter().collect()
    }
}

impl<'a, T> IntoIterator for &'a SharedSet<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<T: Clone> IntoIterator for SharedSet<T> {
    type Item = T;
    type IntoIter = std::vec::IntoIter<T>;
    fn into_iter(self) -> Self::IntoIter {
        self.0
            .map(Arc::unwrap_or_clone)
            .unwrap_or_default()
            .into_iter()
    }
}

// Keep the same sorted sequence, debug representation and hash as BTreeSet.
impl<T: fmt::Debug> fmt::Debug for SharedSet<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_set().entries(self).finish()
    }
}

impl<T: std::hash::Hash> std::hash::Hash for SharedSet<T> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.values().hash(state);
    }
}

impl<T: Serialize> Serialize for SharedSet<T> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.values().serialize(serializer)
    }
}

impl<'de, T: Ord + Deserialize<'de>> Deserialize<'de> for SharedSet<T> {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        Ok(Vec::<T>::deserialize(d)?.into_iter().collect())
    }
}

impl<T: etas_core::memory::RetainedSize> etas_core::memory::RetainedSize for SharedSet<T> {
    fn visit_retained<'a>(&'a self, visitor: &mut etas_core::memory::MemoryVisitor<'a>) {
        self.0.visit_retained(visitor);
    }
}
