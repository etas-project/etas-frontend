//! The same remapping walk serves body imports, eager substitutions and
//! deferred try-capture completion. Only the last path sees published facts.
//! Stage its changed rows until every owner and payload type has checked.
use super::TypeIdRemapper;
use crate::{TypeFacts, TypeId};
use std::{collections::HashMap, hash::Hash, sync::Arc};

type Edit = Box<dyn FnOnce(&mut TypeFacts)>;

pub(super) enum FactTarget<'a> {
    Owned(&'a mut TypeFacts),
    Checked(&'a TypeFacts, Vec<Edit>),
}

impl FactTarget<'_> {
    pub(super) fn finish(self) -> impl FnOnce(&mut Arc<TypeFacts>) + use<> {
        let Self::Checked(_, edits) = self else {
            unreachable!()
        };
        move |output| {
            if !edits.is_empty() {
                let output = Arc::make_mut(output);
                for edit in edits {
                    edit(output);
                }
            }
        }
    }

    pub(super) fn map<K: Clone + Eq + Hash + 'static, V: Clone + 'static>(
        &mut self,
        read: fn(&TypeFacts) -> &HashMap<K, V>,
        write: fn(&mut TypeFacts) -> &mut HashMap<K, V>,
        ids: &mut TypeIdRemapper<'_, '_>,
        mut apply: impl FnMut(&mut V, &mut TypeIdRemapper<'_, '_>),
    ) {
        match self {
            Self::Owned(facts) => {
                for row in write(facts).values_mut() {
                    apply(row, ids);
                }
            }
            Self::Checked(facts, edits) => {
                let mut changes = Vec::new();
                for (key, row) in read(facts) {
                    let before = ids.changes;
                    let mut value = row.clone();
                    apply(&mut value, ids);
                    if before != ids.changes {
                        changes.push((key.clone(), value));
                    }
                }
                if !changes.is_empty() {
                    edits.push(Box::new(move |out| {
                        let map = write(out);
                        for (key, row) in changes {
                            *map.get_mut(&key).unwrap() = row;
                        }
                    }));
                }
            }
        }
    }

    pub(super) fn list<V: Clone + 'static>(
        &mut self,
        read: fn(&TypeFacts) -> &Vec<V>,
        write: fn(&mut TypeFacts) -> &mut Vec<V>,
        ids: &mut TypeIdRemapper<'_, '_>,
        mut apply: impl FnMut(&mut V, &mut TypeIdRemapper<'_, '_>),
    ) {
        match self {
            Self::Owned(facts) => {
                for row in write(facts) {
                    apply(row, ids);
                }
            }
            Self::Checked(facts, edits) => {
                let mut changes = Vec::new();
                for (index, row) in read(facts).iter().enumerate() {
                    let before = ids.changes;
                    let mut value = row.clone();
                    apply(&mut value, ids);
                    if before != ids.changes {
                        changes.push((index, value));
                    }
                }
                if !changes.is_empty() {
                    edits.push(Box::new(move |out| {
                        let rows = write(out);
                        for (index, row) in changes {
                            rows[index] = row;
                        }
                    }));
                }
            }
        }
    }

    // Preserve the original iteration order for collisions after rebinding
    // map keys. Only rebuild the key index if at least one key moved.
    pub(super) fn keyed<V: Clone + 'static>(
        &mut self,
        read: fn(&TypeFacts) -> &HashMap<TypeId, V>,
        write: fn(&mut TypeFacts) -> &mut HashMap<TypeId, V>,
        ids: &mut TypeIdRemapper<'_, '_>,
        mut apply: impl FnMut(&mut V, &mut TypeIdRemapper<'_, '_>),
    ) {
        match self {
            Self::Owned(facts) => {
                let map = write(facts);
                *map = std::mem::take(map)
                    .into_iter()
                    .map(|(key, mut row)| {
                        apply(&mut row, ids);
                        (ids.ty(key), row)
                    })
                    .collect();
            }
            Self::Checked(facts, edits) => {
                let mut changes = Vec::new();
                let mut moved = HashMap::new();
                for (&key, row) in read(facts) {
                    let before = ids.changes;
                    let mut value = row.clone();
                    apply(&mut value, ids);
                    if before != ids.changes {
                        changes.push((key, value));
                    }
                    let next = ids.ty(key);
                    if next != key {
                        moved.insert(key, next);
                    }
                }
                if !changes.is_empty() || !moved.is_empty() {
                    edits.push(Box::new(move |out| {
                        let rows = write(out);
                        for (key, row) in changes {
                            *rows.get_mut(&key).unwrap() = row;
                        }
                        if !moved.is_empty() {
                            *rows = std::mem::take(rows)
                                .into_iter()
                                .map(|(key, row)| (moved.get(&key).copied().unwrap_or(key), row))
                                .collect();
                        }
                    }));
                }
            }
        }
    }

    pub(super) fn field<V: Clone + 'static>(
        &mut self,
        read: fn(&TypeFacts) -> &V,
        write: fn(&mut TypeFacts) -> &mut V,
        ids: &mut TypeIdRemapper<'_, '_>,
        apply: impl FnOnce(&mut V, &mut TypeIdRemapper<'_, '_>),
    ) {
        match self {
            Self::Owned(facts) => apply(write(facts), ids),
            Self::Checked(facts, edits) => {
                let before = ids.changes;
                let mut value = read(facts).clone();
                apply(&mut value, ids);
                if before != ids.changes {
                    edits.push(Box::new(move |out| *write(out) = value));
                }
            }
        }
    }
}
