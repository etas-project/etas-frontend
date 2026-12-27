//! Source Agent exits also carry private receiver origins. Preserve them
//! only inside an unchanged, compiler-local FIR revision. SDK and execution
//! artifacts retain the public CallableExitSummary encoding.
use crate::CallableExitSummary;
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use std::cell::Cell;

thread_local! {
    static PRIVATE: Cell<bool> = const { Cell::new(false) };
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
