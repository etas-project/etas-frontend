//! Sparse body facts keep their existing map wire format. Only an exclusive,
//! checked compiler input can freeze the mutable column. Lowering looks up the
//! stable expression key without materializing the other pages.
use super::TypeFacts;
use crate::ty::RevisionTypeMap;
use etas_core::memory::{MemoryVisitor, RetainedSize};
use etas_hir::{HirExprId, PagedTable, RevisionRelocation};
use etas_utils::{CompilerExecutor, MemoryBudget, compiler_memory};
use serde::{
    Deserialize, Deserializer, Serialize, Serializer, de::DeserializeOwned, ser::SerializeMap,
};
use std::{
    collections::{HashMap, hash_map},
    ops::{Deref, DerefMut, Index},
    sync::OnceLock,
};

type Rows<V> = HashMap<HirExprId, V>;

#[derive(Clone, Debug)]
pub struct BodyColumn<V>(Storage<V>);

#[derive(Clone, Debug)]
enum Storage<V> {
    Mutable(Rows<V>),
    Frozen(Box<Pages<V>>),
}

#[derive(Debug)]
struct Pages<V> {
    keys: Vec<HirExprId>,
    values: PagedTable<V, 32>,
    // A compatibility view for APIs explicitly requesting a whole HashMap.
    // Point lookups, normal scans and serialization never construct this.
    materialized: OnceLock<Rows<V>>,
}

impl<V: Clone> Clone for Pages<V> {
    fn clone(&self) -> Self {
        let mut values = self.values.clone();
        if let Some(budget) = CompilerExecutor::current_budget() {
            values.track_pages(budget, compiler_memory::Owner::BodyTypes);
        }
        Self {
            keys: self.keys.clone(),
            values,
            materialized: OnceLock::new(),
        }
    }
}

impl<V: RetainedSize> RetainedSize for BodyColumn<V> {
    fn visit_retained<'a>(&'a self, visitor: &mut MemoryVisitor<'a>) {
        match &self.0 {
            Storage::Mutable(rows) => rows.visit_retained(visitor),
            Storage::Frozen(pages) => {
                pages.keys.visit_retained(visitor);
                pages.values.visit_retained(visitor);
                if let Some(rows) = pages.materialized.get() {
                    rows.visit_retained(visitor);
                }
            }
        }
    }
}

impl<V: DeserializeOwned + PartialEq> PartialEq for BodyColumn<V> {
    fn eq(&self, other: &Self) -> bool {
        self.len() == other.len()
            && self
                .iter()
                .all(|(key, value)| other.get(key) == Some(value))
    }
}
impl<V: DeserializeOwned + Eq> Eq for BodyColumn<V> {}

impl<V> Default for BodyColumn<V> {
    fn default() -> Self {
        Self(Storage::Mutable(HashMap::new()))
    }
}
impl<V> From<Rows<V>> for BodyColumn<V> {
    fn from(rows: Rows<V>) -> Self {
        Self(Storage::Mutable(rows))
    }
}
impl<V> FromIterator<(HirExprId, V)> for BodyColumn<V> {
    fn from_iter<T: IntoIterator<Item = (HirExprId, V)>>(iter: T) -> Self {
        Self::from(iter.into_iter().collect::<Rows<V>>())
    }
}

impl<V: Serialize> BodyColumn<V> {
    fn freeze(&mut self, budget: &MemoryBudget) -> Result<(), String> {
        let Storage::Mutable(rows) = &self.0 else {
            return Ok(());
        };
        if rows.len() < 64 || rows.capacity() * size_of::<(HirExprId, V)>() < 16384 {
            return Ok(());
        }
        let mut sorted = rows.iter().collect::<Vec<_>>();
        sorted.sort_unstable_by_key(|&(id, _)| *id);
        let mut values = RevisionTypeMap::with_native_ids(|| {
            PagedTable::encode(sorted.iter().map(|(_, value)| *value))
        })?;
        values.track_pages(budget.clone(), compiler_memory::Owner::BodyTypes);
        let keys = sorted.into_iter().map(|(key, _)| *key).collect();
        compiler_memory::count("types.frozen_column_rows", rows.len());
        compiler_memory::count(
            "types.frozen_column_bytes",
            values.backing_bytes() + rows.len() * size_of::<HirExprId>(),
        );
        self.0 = Storage::Frozen(Box::new(Pages {
            keys,
            values,
            materialized: OnceLock::new(),
        }));
        Ok(())
    }
}

impl<V> BodyColumn<V> {
    fn live_bytes(&self) -> usize {
        match &self.0 {
            Storage::Mutable(_) => 0,
            Storage::Frozen(p) => p.values.body_bytes(),
        }
    }

    fn trim(&mut self, retained: usize) -> usize {
        let Storage::Frozen(p) = &mut self.0 else {
            return 0;
        };
        p.materialized.take();
        p.values.trim_pages(retained)
    }

    pub fn len(&self) -> usize {
        match &self.0 {
            Storage::Mutable(m) => m.len(),
            Storage::Frozen(p) => p.keys.len(),
        }
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    pub fn contains_key(&self, site: &HirExprId) -> bool {
        match &self.0 {
            Storage::Mutable(m) => m.contains_key(site),
            Storage::Frozen(p) => p.keys.binary_search(site).is_ok(),
        }
    }
}

fn native<T>(read: impl FnOnce() -> T) -> T {
    RevisionTypeMap::with_native_ids(|| {
        if RevisionRelocation::changes_identity() {
            RevisionRelocation::default().decode(read)
        } else {
            read()
        }
    })
}

impl<V: DeserializeOwned> BodyColumn<V> {
    pub fn get(&self, site: &HirExprId) -> Option<&V> {
        match &self.0 {
            Storage::Mutable(m) => m.get(site),
            Storage::Frozen(p) => {
                let slot = p.keys.binary_search(site).ok()?;
                Some(native(|| p.values.get(slot)).expect("checked body fact page"))
            }
        }
    }
    pub fn iter(&self) -> BodyRows<'_, V> {
        BodyRows(match &self.0 {
            Storage::Mutable(m) => Iter::Mutable(m.iter()),
            Storage::Frozen(p) => Iter::Frozen(p.keys.iter().enumerate(), &p.values),
        })
    }
    pub fn values(&self) -> impl ExactSizeIterator<Item = &V> {
        self.iter().map(|(_, v)| v)
    }
    pub fn keys(&self) -> impl ExactSizeIterator<Item = &HirExprId> {
        match &self.0 {
            Storage::Mutable(m) => Keys::Mutable(m.keys()),
            Storage::Frozen(p) => Keys::Frozen(p.keys.iter()),
        }
    }
    pub fn into_map(self) -> Rows<V> {
        match self.0 {
            Storage::Mutable(m) => m,
            Storage::Frozen(p) => {
                let Pages {
                    keys,
                    values,
                    materialized,
                } = *p;
                if let Some(map) = materialized.into_inner() {
                    return map;
                }
                native(|| {
                    keys.into_iter()
                        .zip(
                            values
                                .into_pages()
                                .flat_map(|page| page.expect("checked fact page").into_vec()),
                        )
                        .collect()
                })
            }
        }
    }
}

enum Keys<'a, V> {
    Mutable(hash_map::Keys<'a, HirExprId, V>),
    Frozen(std::slice::Iter<'a, HirExprId>),
}

impl<'a, V> Iterator for Keys<'a, V> {
    type Item = &'a HirExprId;
    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::Mutable(iter) => iter.next(),
            Self::Frozen(keys) => keys.next(),
        }
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        match self {
            Self::Mutable(iter) => iter.size_hint(),
            Self::Frozen(keys) => keys.size_hint(),
        }
    }
}
impl<V> ExactSizeIterator for Keys<'_, V> {}

pub struct BodyRows<'a, V>(Iter<'a, V>);
enum Iter<'a, V> {
    Mutable(hash_map::Iter<'a, HirExprId, V>),
    Frozen(
        std::iter::Enumerate<std::slice::Iter<'a, HirExprId>>,
        &'a PagedTable<V, 32>,
    ),
}
impl<'a, V: DeserializeOwned> Iterator for BodyRows<'a, V> {
    type Item = (&'a HirExprId, &'a V);
    fn next(&mut self) -> Option<Self::Item> {
        match &mut self.0 {
            Iter::Mutable(iter) => iter.next(),
            Iter::Frozen(keys, values) => {
                let (i, key) = keys.next()?;
                Some((
                    key,
                    native(|| values.get(i)).expect("checked body fact page"),
                ))
            }
        }
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        match &self.0 {
            Iter::Mutable(iter) => iter.size_hint(),
            Iter::Frozen(keys, _) => keys.size_hint(),
        }
    }
}
impl<V: DeserializeOwned> ExactSizeIterator for BodyRows<'_, V> {}

impl<V: DeserializeOwned> Index<&HirExprId> for BodyColumn<V> {
    type Output = V;
    fn index(&self, key: &HirExprId) -> &V {
        self.get(key).expect("missing expression fact")
    }
}
impl<'a, V: DeserializeOwned> IntoIterator for &'a BodyColumn<V> {
    type Item = (&'a HirExprId, &'a V);
    type IntoIter = BodyRows<'a, V>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}
impl<V: DeserializeOwned> IntoIterator for BodyColumn<V> {
    type Item = (HirExprId, V);
    type IntoIter = hash_map::IntoIter<HirExprId, V>;
    fn into_iter(self) -> Self::IntoIter {
        self.into_map().into_iter()
    }
}
impl<V: DeserializeOwned + Clone> Deref for BodyColumn<V> {
    type Target = Rows<V>;
    fn deref(&self) -> &Rows<V> {
        match &self.0 {
            Storage::Mutable(m) => m,
            Storage::Frozen(p) => p.materialized.get_or_init(|| {
                compiler_memory::count("types.materialized_column_rows", p.keys.len());
                self.iter().map(|(&k, v)| (k, v.clone())).collect()
            }),
        }
    }
}
impl<V: DeserializeOwned + Clone> DerefMut for BodyColumn<V> {
    fn deref_mut(&mut self) -> &mut Rows<V> {
        if matches!(self.0, Storage::Frozen(_)) {
            self.0 = Storage::Mutable(std::mem::take(self).into_map());
        }
        let Storage::Mutable(m) = &mut self.0 else {
            unreachable!()
        };
        m
    }
}
impl<V: Serialize + DeserializeOwned> Serialize for BodyColumn<V> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        if let Storage::Mutable(m) = &self.0 {
            return etas_utils::serde_ordered::map(m, serializer);
        }
        let mut out = serializer.serialize_map(Some(self.len()))?;
        for (key, value) in self {
            out.serialize_entry(key, value)?;
        }
        out.end()
    }
}
impl<'de, V: Deserialize<'de>> Deserialize<'de> for BodyColumn<V> {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        Rows::deserialize(d).map(Self::from)
    }
}

macro_rules! body_columns {
    ($($field:ident),+ $(,)?) => {
        impl TypeFacts {
            pub fn freeze_body_columns(&mut self) -> Result<(),String> {
                let _stage=compiler_memory::stage("types.freeze_body_columns");
                let budget=CompilerExecutor::current_budget().unwrap_or_else(||MemoryBudget::new(usize::MAX));
                $(self.$field.freeze(&budget)?;)+
                Ok(())
            }

            pub fn body_column_bytes(&self)->usize {0 $( + self.$field.live_bytes())+}

            pub fn trim_body_columns(&mut self, retained:usize) {
                let total=self.body_column_bytes();
                if total == 0{return;}
                $(self.$field.trim(retained.saturating_mul(self.$field.live_bytes())/total);)+
            }
        }
    };
}

body_columns!(
    checked_method_calls,
    std_intrinsic_calls,
    library_flow_calls,
    generic_instantiations,
    declared_call_arguments,
    action_calls,
    field_projections
);
