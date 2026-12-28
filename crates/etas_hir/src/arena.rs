//! HIR arenas support linked subsets without changing checked node identities.
mod ids;
use crate::ImageRows as Values;
use etas_core::Idx;
use ids::ArenaIds;
use std::{marker::PhantomData, ops::Index};

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize, etas_core::RetainedSize)]
#[serde(bound(deserialize = "T: serde::de::DeserializeOwned"))]
pub struct Arena<Id, T> {
    values: Values<T>,
    ids: Option<ArenaIds>,
    extent: usize,
    marker: PhantomData<fn() -> Id>,
}
impl<Id, T> Default for Arena<Id, T> {
    fn default() -> Self {
        Self {
            values: Values::default(),
            ids: None,
            extent: 0,
            marker: PhantomData,
        }
    }
}
impl<Id: Idx, T> Arena<Id, T> {
    pub(crate) fn storage_bytes(&self) -> usize {
        self.values.storage_bytes()
    }

    pub(crate) fn node_bytes(&self) -> usize {
        self.values.len() * std::mem::size_of::<T>()
    }

    pub(crate) fn freeze_body(&mut self, budget: &etas_utils::MemoryBudget) -> Result<(), String>
    where
        T: serde::Serialize + serde::de::DeserializeOwned,
    {
        self.values.freeze_body(budget)?;
        if let Some(ArenaIds::Building(ids)) = &self.ids {
            self.ids = Some(ArenaIds::Installed(
                crate::id_directory::IdDirectory::from_sorted(ids.iter().copied()),
            ));
        }
        Ok(())
    }

    pub(crate) fn body_bytes(&self) -> usize {
        self.values.body_bytes()
    }

    pub(crate) fn sweep_body(&mut self, sweep: &mut crate::paged_table::BodySweep) -> usize {
        self.values.sweep_body(sweep)
    }

    /// Project the stored rows while preserving holes in the checked ID space.
    pub(crate) fn map_rows<U>(&self, project: impl FnMut(&T) -> U) -> Arena<Id, U> {
        Arena {
            values: Values::Editable(self.values.iter().map(project).collect()),
            ids: self.ids.clone(),
            extent: self.extent,
            marker: PhantomData,
        }
    }

    pub fn alloc(&mut self, value: T) -> Id {
        let id = self.len() as u32;
        if let Some(ids) = &mut self.ids {
            ids.push(id);
            self.extent += 1;
        }
        self.values.editable().push(value);
        Id::from_u32(id)
    }
    pub fn alloc_with_id(&mut self, make: impl FnOnce(Id) -> T) -> Id {
        let id = Id::from_u32(self.len() as u32);
        self.alloc(make(id))
    }
    pub fn iter(&self) -> impl Iterator<Item = (Id, &T)> {
        ids::StoredIds::new(self.ids.as_ref(), self.values.len())
            .map(Id::from_u32)
            .zip(self.values.iter())
    }
    pub fn iter_mut(&mut self) -> impl Iterator<Item = (Id, &mut T)> {
        ids::StoredIds::new(self.ids.as_ref(), self.values.len())
            .map(Id::from_u32)
            .zip(self.values.editable().iter_mut())
    }
    fn position(&self, id: Id) -> Option<usize> {
        match &self.ids {
            Some(ids) => ids.position(id.into_usize() as u32),
            None => Some(id.into_usize()),
        }
    }
    pub fn get(&self, id: Id) -> Option<&T> {
        self.values.get(self.position(id)?)
    }
    pub fn get_mut(&mut self, id: Id) -> Option<&mut T> {
        let index = self.position(id)?;
        self.values.edit_row(index)
    }
    /// Link disjoint checked objects while preserving their original IDs.
    pub fn extend_linked(&mut self, values: impl IntoIterator<Item = (Id, T)>) {
        let mut extent = self.len();
        let old_ids = self.ids.take();
        let mut entries = ids::StoredIds::new(old_ids.as_ref(), self.values.len())
            .zip(std::mem::take(self.values.editable()))
            .collect::<Vec<_>>();
        entries.extend(
            values
                .into_iter()
                .map(|(id, value)| (id.into_usize() as u32, value)),
        );
        entries.sort_unstable_by_key(|(id, _)| *id);
        if let Some((last, _)) = entries.last() {
            extent = extent.max(*last as usize + 1);
        }
        let (ids, values) = entries.into_iter().unzip();
        self.ids = Some(ArenaIds::Building(ids));
        self.values = Values::Editable(values);
        self.extent = extent;
    }

    /// The ID address space remains stable when linked nodes are removed.
    pub fn len(&self) -> usize {
        if self.ids.is_some() {
            self.extent
        } else {
            self.values.len()
        }
    }
    pub fn is_empty(&self) -> bool {
        self.values.len() == 0
    }
    pub fn retain(&mut self, mut keep: impl FnMut(Id, &T) -> bool) {
        let extent = self.len();
        let old_ids = self.ids.take();
        let mut ids = Vec::new();
        let values = ids::StoredIds::new(old_ids.as_ref(), self.values.len())
            .zip(std::mem::take(self.values.editable()))
            .filter_map(|(id, value)| {
                if keep(Id::from_u32(id), &value) {
                    ids.push(id);
                    Some(value)
                } else {
                    None
                }
            })
            .collect();
        self.values = Values::Editable(values);
        self.ids = Some(ArenaIds::Building(ids));
        self.extent = extent;
    }
}
impl<Id: Idx, T> Index<Id> for Arena<Id, T> {
    type Output = T;
    fn index(&self, id: Id) -> &T {
        self.get(id).expect("linked HIR node")
    }
}

impl<Id: Idx, T> std::ops::IndexMut<Id> for Arena<Id, T> {
    fn index_mut(&mut self, id: Id) -> &mut T {
        self.get_mut(id).expect("linked HIR node")
    }
}
