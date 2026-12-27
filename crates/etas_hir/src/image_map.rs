//! A mutable compiler lookup table and its immutable execution representation.
//! Ordered page boundaries let a lookup decode only the page containing its key.
use crate::{HirImageMode, PagedTable};
use serde::{Deserialize, Deserializer, Serialize, Serializer, de::DeserializeOwned};
use std::{collections::HashMap, hash::Hash, ops::Index};

const WIDTH: usize = 64;

#[derive(Debug, Clone, etas_core::RetainedSize)]
pub enum ImageMap<K, V> {
    Building(HashMap<K, V>),
    Loaded {
        first: Vec<K>,
        pages: PagedTable<(K, V), WIDTH>,
        len: usize,
    },
}

impl<K: Serialize + Copy, V: Serialize> ImageMap<K, V> {
    pub(crate) fn from_sorted_rows(rows: &[(K, V)]) -> Result<Self, String> {
        Ok(Self::Loaded {
            first: rows.chunks(WIDTH).map(|chunk| chunk[0].0).collect(),
            pages: PagedTable::encode(rows.iter())?,
            len: rows.len(),
        })
    }
}

impl<K, V> Default for ImageMap<K, V> {
    fn default() -> Self {
        Self::Building(HashMap::new())
    }
}
impl<K, V> From<HashMap<K, V>> for ImageMap<K, V> {
    fn from(map: HashMap<K, V>) -> Self {
        Self::Building(map)
    }
}

impl<K: Eq + Hash + Ord + DeserializeOwned, V: DeserializeOwned> ImageMap<K, V> {
    pub fn get(&self, key: &K) -> Option<&V> {
        match self {
            Self::Building(map) => map.get(key),
            Self::Loaded { first, pages, .. } => {
                let page = first.partition_point(|start| start <= key).checked_sub(1)?;
                let slice = pages.page(page)?;
                let slot = slice.binary_search_by(|(k, _)| k.cmp(key)).ok()?;
                Some(&slice[slot].1)
            }
        }
    }
    /// Consume a checked image in key order, including rows from sparse pages.
    pub fn into_sorted_rows(self) -> Vec<(K, V)> {
        match self {
            Self::Loaded { pages, .. } => pages.into_vec(),
            Self::Building(map) => {
                let mut rows: Vec<_> = map.into_iter().collect();
                rows.sort_unstable_by(|a, b| a.0.cmp(&b.0));
                rows
            }
        }
    }
    pub fn contains_key(&self, key: &K) -> bool {
        self.get(key).is_some()
    }
    pub fn len(&self) -> usize {
        match self {
            Self::Building(map) => map.len(),
            Self::Loaded { len, .. } => *len,
        }
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    pub fn iter(&self) -> Box<dyn Iterator<Item = (&K, &V)> + '_> {
        match self {
            Self::Building(map) => Box::new(map.iter()),
            Self::Loaded { first, pages, .. } => Box::new(
                (0..first.len())
                    .flat_map(move |i| pages.page(i).expect("validated map page"))
                    .map(|(k, v)| (k, v)),
            ),
        }
    }
    pub fn values(&self) -> impl Iterator<Item = &V> {
        self.iter().map(|(_, value)| value)
    }
    pub fn editable(&mut self) -> &mut HashMap<K, V> {
        if let Self::Loaded { .. } = self {
            let Self::Loaded { pages, .. } = std::mem::take(self) else {
                unreachable!()
            };
            *self = Self::Building(pages.into_vec().into_iter().collect());
        }
        let Self::Building(map) = self else {
            unreachable!()
        };
        map
    }
    pub fn insert(&mut self, key: K, value: V) -> Option<V> {
        self.editable().insert(key, value)
    }
}
impl<K: Eq + Hash + Ord + DeserializeOwned, V: DeserializeOwned> Index<&K> for ImageMap<K, V> {
    type Output = V;
    fn index(&self, key: &K) -> &V {
        self.get(key).expect("known table key")
    }
}
impl<K: Eq + Hash + Ord + Serialize + DeserializeOwned, V: Serialize + DeserializeOwned> Serialize
    for ImageMap<K, V>
{
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        if HirImageMode::current() == HirImageMode::Compiler {
            return match self {
                Self::Building(map) => crate::serde_ordered::map(map, s),
                Self::Loaded { .. } => s.collect_map(self.iter().collect::<Vec<_>>()),
            };
        }
        match self {
            Self::Loaded { first, pages, .. } => (first, pages).serialize(s),
            Self::Building(map) => {
                let mut rows: Vec<_> = map.iter().collect();
                rows.sort_unstable_by(|(a, _), (b, _)| a.cmp(b));
                serialize_sorted_image_map(&rows, s)
            }
        }
    }
}
/// Serialize ordered key/value rows using the current compiler or runtime map format.
pub fn serialize_sorted_image_map<K: Serialize, V: Serialize, S: Serializer>(
    rows: &[(K, V)],
    s: S,
) -> Result<S::Ok, S::Error> {
    if crate::image::compiler_indexes() {
        return s.collect_map(rows.iter().map(|(k, v)| (k, v)));
    }
    let first: Vec<_> = rows.chunks(WIDTH).map(|chunk| &chunk[0].0).collect();
    let pages = PagedTable::<_, WIDTH>::encode(rows.iter()).map_err(serde::ser::Error::custom)?;
    (first, pages).serialize(s)
}

fn ordered_page<K: Ord, V>(first: &[K], i: usize, rows: &[(K, V)]) -> bool {
    first.get(i) == rows.first().map(|(k, _)| k)
        && rows.windows(2).all(|w| w[0].0 < w[1].0)
        && first
            .get(i + 1)
            .is_none_or(|next| rows.last().is_some_and(|(k, _)| k < next))
}

impl<K: Ord + DeserializeOwned, V: DeserializeOwned> ImageMap<K, V> {
    /// Load the ordered map wire directly into an immutable runtime index.
    pub fn decode_sorted_rows<'de, D: Deserializer<'de>>(d: D) -> Result<Vec<(K, V)>, D::Error> {
        let (first, pages): (Vec<K>, PagedTable<(K, V), WIDTH>) = Deserialize::deserialize(d)?;
        pages
            .into_checked_rows(|i, rows| ordered_page(&first, i, rows))
            .filter(|rows| rows.len().div_ceil(WIDTH) == first.len())
            .ok_or_else(|| serde::de::Error::custom("invalid image map page directory"))
    }
}

impl<'de, K: Eq + Hash + Ord + DeserializeOwned, V: DeserializeOwned> Deserialize<'de>
    for ImageMap<K, V>
{
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        if HirImageMode::current() == HirImageMode::Compiler {
            return HashMap::deserialize(d).map(Self::Building);
        }
        let (first, pages): (Vec<K>, PagedTable<(K, V), WIDTH>) = Deserialize::deserialize(d)?;
        let len = pages
            .validate(|i, rows| ordered_page(&first, i, rows))
            .filter(|len| len.div_ceil(WIDTH) == first.len())
            .ok_or_else(|| serde::de::Error::custom("invalid image map page directory"))?;
        Ok(Self::Loaded { first, pages, len })
    }
}
