//! Keep collection and reuse on the same candidate set. In particular, the
//! selected method alone does not describe negative or ambiguous lookups.
use std::collections::BTreeSet;

use super::{MethodIndex, MethodOwner, MethodReceiver, MethodSignatureFact, MethodTarget};
use crate::{Type, TypeId, TypeStore};

#[derive(
    Clone,
    Copy,
    Debug,
    PartialEq,
    Eq,
    PartialOrd,
    Ord,
    serde::Serialize,
    serde::Deserialize,
    etas_core::RetainedSize,
)]
pub(crate) enum Selection {
    Associated,
    Instance,
    Binding,
}

#[derive(
    Clone,
    Copy,
    Debug,
    PartialEq,
    Eq,
    PartialOrd,
    Ord,
    serde::Serialize,
    serde::Deserialize,
    etas_core::RetainedSize,
)]
pub(crate) struct Lookup {
    nominal: Option<TypeId>,
    selection: Selection,
}

fn nominal(store: &TypeStore, ty: TypeId) -> Option<TypeId> {
    match store.get(ty) {
        Some(Type::Applied { constructor, .. }) => Some(TypeId(constructor.0)),
        Some(Type::Nominal(_) | Type::Enum(_)) => Some(ty),
        _ => None,
    }
}

impl Lookup {
    pub(crate) fn new(store: &TypeStore, receiver: Option<TypeId>, selection: Selection) -> Self {
        // A receiver may itself need argument hints from the candidates.
        // In that case retain the full name bucket, including generic owners.
        Self {
            nominal: receiver.and_then(|ty| nominal(store, ty)),
            selection,
        }
    }

    pub(crate) fn candidates<'a>(
        self,
        index: &'a MethodIndex,
        store: &'a TypeStore,
        name: &'a str,
    ) -> impl Iterator<Item = (u32, &'a MethodSignatureFact)> + 'a {
        index.member(name).filter(move |(_, entry)| {
            if let Some(owner) = self.nominal
                && nominal(store, entry.receiver_type).is_some_and(|other| owner != other)
            {
                return false;
            }
            match self.selection {
                Selection::Associated => entry.receiver == MethodReceiver::Associated,
                Selection::Instance => entry.receiver != MethodReceiver::Associated,
                Selection::Binding => {
                    (matches!(entry.receiver, MethodReceiver::Value { .. })
                        || (entry.receiver.is_updating()
                            && matches!(entry.owner, MethodOwner::Agent(_))))
                        && !matches!(entry.target, MethodTarget::Standard { .. })
                }
            }
        })
    }
}

impl MethodSignatureFact {
    /// Witnesses, agent dispatch and SDK contracts also have implicit readers.
    /// Only explicit source lookups can be removed from the shared environment.
    pub fn is_local_inherent(&self) -> bool {
        matches!(self.owner, MethodOwner::Inherent(_))
            && matches!(self.target, MethodTarget::Source { .. })
    }
}

#[derive(Clone, Debug, Default, serde::Serialize, serde::Deserialize, etas_core::RetainedSize)]
pub(crate) struct MethodReads {
    queries: BTreeSet<(Lookup, String)>,
    digest: Option<[u8; 32]>,
}

impl MethodReads {
    pub(crate) fn record(&mut self, lookup: Lookup, name: &str) {
        self.queries.insert((lookup, name.to_owned()));
    }

    pub(crate) fn seal(mut self, env: &crate::SignatureEnvironment) -> Self {
        self.digest = self.fingerprint(env);
        self
    }

    pub(crate) fn matches(&self, env: &crate::SignatureEnvironment) -> bool {
        self.digest.is_some() && self.digest == self.fingerprint(env)
    }

    fn fingerprint(&self, env: &crate::SignatureEnvironment) -> Option<[u8; 32]> {
        if self.queries.is_empty() {
            return Some([0; 32]);
        }
        let store = TypeStore::with_base(env.types.clone());
        let mut hash = blake3::Hasher::new();
        let mut scratch = Vec::new();
        for (lookup, name) in &self.queries {
            // Hash the declaration (including visibility and defining module),
            // never its transient method table offset. Inaccessible candidates
            // can also affect contextual hints and private-access diagnostics.
            hash.update(&[0]);
            for (_, entry) in lookup.candidates(&env.facts.methods, &store, name) {
                if entry.is_local_inherent() {
                    scratch.clear();
                    serde_json::to_writer(&mut scratch, entry).ok()?;
                    hash.update(&scratch);
                }
            }
        }
        Some(*hash.finalize().as_bytes())
    }
}
