//! Call sites usually omit explicit type and effect arguments. Keep an empty
//! list in one word; a single argument occupies one allocation.
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use std::ops::{Deref, DerefMut};

#[derive(Clone, PartialEq, Eq, etas_core::RetainedSize)]
pub struct CompactSlice<T>(Option<Box<NonEmpty<T>>>);

#[derive(Clone, Debug, PartialEq, Eq, etas_core::RetainedSize)]
enum NonEmpty<T> {
    Single(T),
    Multiple(Box<[T]>),
}

impl<T: std::fmt::Debug> std::fmt::Debug for CompactSlice<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(self.as_slice(), f)
    }
}

impl<T> Default for CompactSlice<T> {
    fn default() -> Self {
        Self(None)
    }
}

impl<T> CompactSlice<T> {
    pub fn as_slice(&self) -> &[T] {
        match self.0.as_deref() {
            None => &[],
            Some(NonEmpty::Single(arg)) => std::slice::from_ref(arg),
            Some(NonEmpty::Multiple(args)) => args,
        }
    }
}
impl<T> Deref for CompactSlice<T> {
    type Target = [T];
    fn deref(&self) -> &Self::Target {
        self.as_slice()
    }
}
impl<T> DerefMut for CompactSlice<T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        match self.0.as_deref_mut() {
            None => &mut [],
            Some(NonEmpty::Single(arg)) => std::slice::from_mut(arg),
            Some(NonEmpty::Multiple(args)) => args,
        }
    }
}
impl<'a, T> IntoIterator for &'a CompactSlice<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<T> IntoIterator for CompactSlice<T> {
    type Item = T;
    type IntoIter = std::iter::Chain<std::option::IntoIter<T>, std::vec::IntoIter<T>>;
    fn into_iter(self) -> Self::IntoIter {
        let (one, many) = match self.0.map(|args| *args) {
            None => (None, Vec::new()),
            Some(NonEmpty::Single(arg)) => (Some(arg), Vec::new()),
            Some(NonEmpty::Multiple(args)) => (None, args.into_vec()),
        };
        one.into_iter().chain(many)
    }
}

impl<T> From<Vec<T>> for CompactSlice<T> {
    fn from(values: Vec<T>) -> Self {
        let mut values = values;
        match values.len() {
            0 => Self::default(),
            1 => Self(Some(Box::new(NonEmpty::Single(values.pop().unwrap())))),
            _ => Self(Some(Box::new(NonEmpty::Multiple(
                values.into_boxed_slice(),
            )))),
        }
    }
}
impl<T: Clone> From<&[T]> for CompactSlice<T> {
    fn from(values: &[T]) -> Self {
        values.iter().cloned().collect()
    }
}
impl<T> FromIterator<T> for CompactSlice<T> {
    fn from_iter<I: IntoIterator<Item = T>>(iter: I) -> Self {
        let mut iter = iter.into_iter();
        let Some(first) = iter.next() else {
            return Self::default();
        };
        let values = match iter.next() {
            None => NonEmpty::Single(first),
            Some(second) => NonEmpty::Multiple([first, second].into_iter().chain(iter).collect()),
        };
        Self(Some(Box::new(values)))
    }
}
impl<T: Serialize> Serialize for CompactSlice<T> {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        self.as_slice().serialize(s)
    }
}
impl<'de, T: Deserialize<'de>> Deserialize<'de> for CompactSlice<T> {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        Vec::<T>::deserialize(d).map(Self::from)
    }
}
