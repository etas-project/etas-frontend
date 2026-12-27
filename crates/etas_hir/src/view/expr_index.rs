//! Checked expression IDs are often consecutive, and an entire function can
//! share one owner. Keep ranges when they are smaller than individual slots.
use crate::{HirExprId, ImageMap};
use serde::{Deserialize, Deserializer, Serialize, Serializer, de::DeserializeOwned};
use std::{collections::HashMap, hash::Hash, ops::Index};

#[derive(Clone, Debug, etas_core::RetainedSize)]
pub struct ExprIndex<V>(Storage<V>);

#[derive(Clone, Debug, etas_core::RetainedSize)]
enum Storage<V> {
    Building(HashMap<HirExprId, V>),
    Runs {
        len: usize,
        runs: Box<[Run<V>]>,
    },
    Indexed {
        keys: crate::id_directory::IdDirectory,
        slots: Box<[u32]>,
        values: Box<[V]>,
    },
}

#[derive(Clone, Debug, etas_core::RetainedSize)]
struct Run<V> {
    first: u32,
    last: u32,
    value: V,
}

fn find_run<V>(runs: &[Run<V>], id: HirExprId) -> Option<&Run<V>> {
    let i = runs.partition_point(|r| r.last < id.0);
    runs.get(i).filter(|r| r.first <= id.0)
}

impl<V> Default for ExprIndex<V> {
    fn default() -> Self {
        Self(Storage::Building(HashMap::new()))
    }
}

impl<V> ExprIndex<V> {
    pub fn len(&self) -> usize {
        match &self.0 {
            Storage::Building(map) => map.len(),
            Storage::Runs { len, .. } => *len,
            Storage::Indexed { slots, .. } => slots.len(),
        }
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    pub fn get(&self, id: &HirExprId) -> Option<&V> {
        match &self.0 {
            Storage::Building(map) => map.get(id),
            Storage::Runs { runs, .. } => Some(&find_run(runs, *id)?.value),
            Storage::Indexed {
                keys,
                slots,
                values,
            } => Some(&values[slots[keys.position(id.0)?] as usize]),
        }
    }
    pub fn contains_key(&self, id: &HirExprId) -> bool {
        self.get(id).is_some()
    }
    pub fn iter(&self) -> Box<dyn Iterator<Item = (HirExprId, &V)> + '_> {
        match &self.0 {
            Storage::Building(map) => Box::new(map.iter().map(|(&id, v)| (id, v))),
            Storage::Runs { runs, .. } => Box::new(
                runs.iter()
                    .flat_map(|r| (r.first..=r.last).map(|id| (HirExprId(id), &r.value))),
            ),
            Storage::Indexed {
                keys,
                slots,
                values,
            } => Box::new(
                keys.iter()
                    .map(HirExprId)
                    .zip(slots.iter().map(|&i| &values[i as usize])),
            ),
        }
    }
}

impl<V: Copy> ExprIndex<V> {
    fn editable(&mut self) -> &mut HashMap<HirExprId, V> {
        if !matches!(self.0, Storage::Building(_)) {
            self.0 = Storage::Building(self.iter().map(|(k, &v)| (k, v)).collect());
        }
        let Storage::Building(map) = &mut self.0 else {
            unreachable!()
        };
        map
    }
    pub(crate) fn retain(&mut self, mut keep: impl FnMut(&HirExprId) -> bool) {
        self.editable().retain(|id, _| keep(id));
    }
    pub fn insert(&mut self, id: HirExprId, value: V) -> Option<V> {
        self.editable().insert(id, value)
    }
}

impl<V> Index<&HirExprId> for ExprIndex<V> {
    type Output = V;
    fn index(&self, id: &HirExprId) -> &V {
        self.get(id).expect("known expression")
    }
}

impl<V: Copy + Serialize> Serialize for ExprIndex<V> {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        let mut rows: Vec<_> = self.iter().collect();
        if matches!(self.0, Storage::Building(_)) {
            rows.sort_unstable_by_key(|row| row.0);
        }
        crate::serialize_sorted_image_map(&rows, s)
    }
}

impl<'de, V: Copy + Eq + Hash + DeserializeOwned> Deserialize<'de> for ExprIndex<V> {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        if crate::image::compiler_indexes() {
            return HashMap::deserialize(d).map(|m| Self(Storage::Building(m)));
        }
        let rows = ImageMap::<HirExprId, V>::decode_sorted_rows(d)?;
        Ok(Self::from_sorted(rows))
    }
}
impl<V: Copy + Hash + Eq> ExprIndex<V> {
    pub(crate) fn freeze(&mut self) {
        if let Storage::Building(map) = &mut self.0 {
            let mut rows = std::mem::take(map).into_iter().collect::<Vec<_>>();
            rows.sort_unstable_by_key(|r| r.0);
            *self = Self::from_sorted(rows);
        }
    }
    fn from_sorted(rows: Vec<(HirExprId, V)>) -> Self {
        let run_count = usize::from(!rows.is_empty())
            + rows
                .windows(2)
                .filter(|pair| {
                    pair[0].0.0.checked_add(1) != Some(pair[1].0.0) || pair[0].1 != pair[1].1
                })
                .count();
        let run_bytes = run_count * size_of::<Run<V>>();
        let runs = || {
            let mut runs: Vec<Run<V>> = Vec::with_capacity(run_count);
            for &(id, value) in &rows {
                if let Some(last) = runs.last_mut()
                    && last.value == value
                    && last.last.checked_add(1) == Some(id.0)
                {
                    last.last = id.0;
                } else {
                    runs.push(Run {
                        first: id.0,
                        last: id.0,
                        value,
                    });
                }
            }
            Self(Storage::Runs {
                len: rows.len(),
                runs: runs.into_boxed_slice(),
            })
        };
        if run_bytes <= rows.len() * size_of::<u32>() {
            return runs();
        }
        let keys = crate::id_directory::IdDirectory::from_sorted(rows.iter().map(|r| r.0.0));
        let mut slots = Vec::with_capacity(rows.len());
        let mut values = Vec::new();
        let mut interned = HashMap::new();
        for &(_, v) in &rows {
            let slot = *interned.entry(v).or_insert_with(|| {
                let i = values.len() as u32;
                values.push(v);
                i
            });
            slots.push(slot);
        }
        let indexed_bytes =
            keys.bytes() + slots.len() * size_of::<u32>() + values.len() * size_of::<V>();
        if run_bytes <= indexed_bytes {
            runs()
        } else {
            Self(Storage::Indexed {
                keys,
                slots: slots.into_boxed_slice(),
                values: values.into_boxed_slice(),
            })
        }
    }
}
