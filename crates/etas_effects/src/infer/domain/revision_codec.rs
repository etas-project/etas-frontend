//! Source Agent exits also carry private receiver origins. Preserve them
//! only inside an unchanged, compiler-local FIR revision. SDK and execution
//! artifacts retain the public CallableExitSummary encoding.
use crate::CallableExitSummary;
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use std::cell::{Cell, RefCell};

thread_local! {
    static PRIVATE: Cell<bool> = const { Cell::new(false) };
    static ROWS: RefCell<Option<shared::Tables>> = const { RefCell::new(None) };
}

pub fn with_receiver_origins<T>(f: impl FnOnce() -> T) -> T {
    struct Reset(bool);
    impl Drop for Reset {
        fn drop(&mut self) {
            PRIVATE.set(self.0);
        }
    }
    let _reset = Reset(PRIVATE.replace(true));
    f()
}

/// Bind both private receiver projections and the row dictionaries to this
/// snapshot only. Portable artifacts keep their ordinary serde representation.
pub fn with_shared_rows<T>(f: impl FnOnce() -> T) -> T {
    struct Reset(Option<shared::Tables>);
    impl Drop for Reset {
        fn drop(&mut self) {
            ROWS.set(self.0.take());
        }
    }
    let _reset = Reset(ROWS.replace(Some(shared::Tables::default())));
    with_receiver_origins(f)
}

pub(super) fn serialize<S: Serializer>(
    exits: &Option<CallableExitSummary>,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    if PRIVATE.get() {
        exits
            .as_ref()
            .map(|e| (e, &e.receiver_projections))
            .serialize(serializer)
    } else {
        exits.serialize(serializer)
    }
}

pub(super) fn deserialize<'de, D: Deserializer<'de>>(
    deserializer: D,
) -> Result<Option<CallableExitSummary>, D::Error> {
    if PRIVATE.get() {
        Ok(
            Option::<(CallableExitSummary, _)>::deserialize(deserializer)?.map(
                |(mut e, origins)| {
                    e.receiver_projections = origins;
                    e
                },
            ),
        )
    } else {
        Option::deserialize(deserializer)
    }
}

// A request list occurs both in the direct summary and in the guarded
// footprints, then again at the caller's next expression. Preserve their
// immutable backing storage across the entire private revision. Definition
// numbers follow the canonical traversal, independent of Arc addresses.
pub(crate) mod shared {
    use super::*;
    use crate::{
        Effect, SharedSet,
        infer::{ActionRequestInstance, DefaultBehavior, ParameterRequest},
    };
    use std::{
        collections::HashMap,
        hash::{Hash, Hasher},
        sync::Arc,
    };

    type Defaults = Option<Arc<DefaultBehavior>>;
    #[derive(Default)]
    pub(crate) struct Tables {
        effects: Pool<SharedSet<Effect>>,
        requests: Pool<SharedSet<ActionRequestInstance>>,
        parameters: Pool<SharedSet<ParameterRequest>>,
        defaults: Pool<Defaults>,
        nodes: Pool<Arc<crate::EffectSummary>>,
    }

    #[derive(Default)]
    pub(crate) struct Pool<T> {
        encoded: HashMap<Key<T>, u32>,
        decoded: Vec<T>,
    }

    // Select a bucket using inexpensive fields. Equality always compares
    // the full checked value, including type arguments and request ABI.
    #[derive(PartialEq, Eq)]
    struct Key<T>(T);
    pub(crate) trait Shared: Sized + Clone + Eq {
        fn pool(tables: &mut Tables) -> &mut Pool<Self>;
        fn hash_key(&self, state: &mut impl Hasher);
    }
    impl<T: Shared> Hash for Key<T> {
        fn hash<H: Hasher>(&self, state: &mut H) {
            self.0.hash_key(state);
        }
    }

    impl Tables {
        // Publication uses the same equality as the wire dictionary, with
        // no dependency on serialization order or thread-local state.
        pub(crate) fn intern<T: Shared>(&mut self, value: &mut T) {
            use std::collections::hash_map::Entry;
            let pool = &mut T::pool(self).encoded;
            match pool.entry(Key(value.clone())) {
                Entry::Occupied(e) => value.clone_from(&e.key().0),
                Entry::Vacant(e) => {
                    e.insert(0);
                }
            }
        }
    }

    impl Shared for SharedSet<Effect> {
        fn pool(tables: &mut Tables) -> &mut Pool<Self> {
            &mut tables.effects
        }
        fn hash_key(&self, state: &mut impl Hasher) {
            self.hash(state);
        }
    }
    impl Shared for SharedSet<ActionRequestInstance> {
        fn pool(tables: &mut Tables) -> &mut Pool<Self> {
            &mut tables.requests
        }
        fn hash_key(&self, state: &mut impl Hasher) {
            self.len().hash(state);
            for request in self {
                request.action.hash(state);
                request.type_bindings.hash(state);
            }
        }
    }
    impl Shared for SharedSet<ParameterRequest> {
        fn pool(tables: &mut Tables) -> &mut Pool<Self> {
            &mut tables.parameters
        }
        fn hash_key(&self, state: &mut impl Hasher) {
            for request in self {
                request.target.hash(state);
                request.parameter.hash(state);
            }
        }
    }
    pub(crate) fn active() -> bool {
        ROWS.with_borrow(Option::is_some)
    }

    impl Shared for Arc<crate::EffectSummary> {
        fn pool(tables: &mut Tables) -> &mut Pool<Self> {
            &mut tables.nodes
        }
        fn hash_key(&self, state: &mut impl Hasher) {
            self.requested_actions.hash(state);
            self.action_trace.hash(state);
            self.escaping_effects.hash(state);
            // Several unrelated pure expressions can still carry distinct
            // normal completions. Keep them out of the same hash bucket.
            if let Some(exits) = &self.exits {
                use crate::CallableOutcome;
                exits.exits.len().hash(state);
                for exit in &exits.exits {
                    match &exit.outcome {
                        CallableOutcome::Returned { ty, .. }
                        | CallableOutcome::HandlerFinished { ty, .. }
                        | CallableOutcome::HandlerResumed { ty, .. }
                        | CallableOutcome::Raised { error: ty } => ty.hash(state),
                        CallableOutcome::NonReturn => {}
                    }
                }
            }
        }
    }

    impl Shared for Defaults {
        fn pool(tables: &mut Tables) -> &mut Pool<Self> {
            &mut tables.defaults
        }
        fn hash_key(&self, state: &mut impl Hasher) {
            if let Some(value) = self {
                value.direct.requested_actions.hash(state);
                value.direct.escaping_effects.hash(state);
                value.guarded.len().hash(state);
            }
        }
    }

    #[derive(Serialize, Deserialize)]
    enum Entry<T> {
        Reference(u32),
        Definition(T),
    }

    pub(crate) fn serialize<S: Serializer, T: Shared + Serialize>(
        value: &T,
        serializer: S,
    ) -> Result<S::Ok, S::Error> {
        let entry = ROWS.with_borrow_mut(|tables| {
            let map = &mut T::pool(tables.as_mut()?).encoded;
            let id = map.len() as u32;
            Some(match map.entry(Key(value.clone())) {
                std::collections::hash_map::Entry::Occupied(slot) => Entry::Reference(*slot.get()),
                std::collections::hash_map::Entry::Vacant(slot) => {
                    slot.insert(id);
                    Entry::Definition(value)
                }
            })
        });
        match entry {
            None => value.serialize(serializer),
            Some(entry) => entry.serialize(serializer),
        }
    }

    pub(crate) fn deserialize<'de, D: Deserializer<'de>, T: Shared + Deserialize<'de>>(
        d: D,
    ) -> Result<T, D::Error> {
        if !ROWS.with_borrow(Option::is_some) {
            return T::deserialize(d);
        }
        // A definition may contain entries in another table. Finish that
        // decode before borrowing the parent table.
        let entry = Entry::<T>::deserialize(d)?;
        ROWS.with_borrow_mut(|tables| {
            let rows = &mut T::pool(tables.as_mut().unwrap()).decoded;
            match entry {
                Entry::Reference(id) => rows
                    .get(id as usize)
                    .cloned()
                    .ok_or_else(|| serde::de::Error::custom("unknown Effect row")),
                Entry::Definition(value) => {
                    rows.push(value.clone());
                    Ok(value)
                }
            }
        })
    }
}
