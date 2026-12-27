//! Compiler arenas are editable vectors. Runtime images keep checked nodes in
//! independently addressable pages and expand only pages the entry touches.
use crate::PagedTable;
use etas_core::memory::{MemoryVisitor, RetainedSize};
use serde::{Deserialize, Deserializer, Serialize, Serializer, de::DeserializeOwned};

type Pages<T> = PagedTable<T, 32>;

#[derive(Debug, Clone)]
pub enum ImageRows<T> {
    Editable(Vec<T>),
    Archived {
        len: usize,
        pages: Pages<T>,
        get: fn(&Pages<T>, usize) -> Option<&T>,
        into_vec: fn(Pages<T>) -> Vec<T>,
    },
}

impl<T> Default for ImageRows<T> {
    fn default() -> Self {
        Self::Editable(Vec::new())
    }
}

impl<T> ImageRows<T> {
    pub(crate) fn body_bytes(&self) -> usize {
        match self {
            Self::Archived { pages, .. } => pages.body_bytes(),
            Self::Editable(_) => 0,
        }
    }

    pub(crate) fn sweep_body(&mut self, sweep: &mut crate::paged_table::BodySweep) -> usize {
        match self {
            Self::Archived { pages, .. } => pages.sweep_body(sweep),
            Self::Editable(_) => 0,
        }
    }

    pub fn len(&self) -> usize {
        match self {
            Self::Editable(values) => values.len(),
            Self::Archived { len, .. } => *len,
        }
    }
    pub fn get(&self, index: usize) -> Option<&T> {
        match self {
            Self::Editable(values) => values.get(index),
            Self::Archived { pages, get, .. } => get(pages, index),
        }
    }
    pub fn iter(&self) -> impl ExactSizeIterator<Item = &T> {
        (0..self.len()).map(|index| self.get(index).expect("stored arena position"))
    }
    pub fn editable(&mut self) -> &mut Vec<T> {
        if matches!(self, Self::Archived { .. }) {
            let Self::Archived {
                pages, into_vec, ..
            } = std::mem::take(self)
            else {
                unreachable!()
            };
            *self = Self::Editable(into_vec(pages));
        }
        let Self::Editable(values) = self else {
            unreachable!()
        };
        values
    }
}

impl<T: Serialize + DeserializeOwned> ImageRows<T> {
    pub(crate) fn freeze_body(&mut self, budget: &etas_utils::MemoryBudget) -> Result<(), String> {
        if let Self::Editable(rows) = self {
            if rows.is_empty() {
                return Ok(());
            }
            let len = rows.len();
            let pages = Pages::encode(rows.iter())?;
            *self = Self::Archived {
                len,
                pages,
                get: Pages::get,
                into_vec: Pages::into_vec,
            };
        }
        if let Self::Archived { pages, .. } = self {
            pages.track_body(budget.clone());
        }
        Ok(())
    }
}

impl<T: Serialize> Serialize for ImageRows<T> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        if crate::image::compiler_indexes() {
            return match self {
                Self::Editable(rows) => rows.serialize(serializer),
                Self::Archived { .. } => serializer.collect_seq(self.iter()),
            };
        }
        match self {
            Self::Archived { pages, .. } => pages.serialize(serializer),
            Self::Editable(rows) => Pages::encode(rows.iter())
                .map_err(serde::ser::Error::custom)?
                .serialize(serializer),
        }
    }
}

impl<'de, T: DeserializeOwned> Deserialize<'de> for ImageRows<T> {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        if crate::image::compiler_indexes() {
            let mut values = Vec::<T>::deserialize(deserializer)?;
            values.shrink_to_fit();
            return Ok(Self::Editable(values));
        }
        let pages = Pages::<T>::deserialize(deserializer)?;
        let len = pages
            .validate(|_, _| true)
            .ok_or_else(|| serde::de::Error::custom("invalid HIR arena page"))?;
        Ok(Self::Archived {
            len,
            pages,
            get: Pages::get,
            into_vec: Pages::into_vec,
        })
    }
}

impl<T: RetainedSize> RetainedSize for ImageRows<T> {
    fn visit_retained<'a>(&'a self, visitor: &mut MemoryVisitor<'a>) {
        match self {
            Self::Editable(values) => values.visit_retained(visitor),
            Self::Archived { pages, .. } => pages.visit_retained(visitor),
        }
    }
}
