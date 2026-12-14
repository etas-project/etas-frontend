use crate::SharedSet;

use super::LimitRequirement;

#[derive(
    Clone,
    Debug,
    PartialEq,
    Eq,
    PartialOrd,
    Ord,
    Hash,
    serde::Serialize,
    serde::Deserialize,
    etas_core::RetainedSize,
)]
pub enum RequirementFact {
    Limit(LimitRequirement),
    TraceSpec(crate::TraceSpecClauseFact),
    /// An admission right required by a native default. This is not an action event.
    HostAuthority(crate::Effect),
}

#[derive(
    Clone,
    Debug,
    Default,
    PartialEq,
    Eq,
    serde::Serialize,
    serde::Deserialize,
    etas_core::RetainedSize,
)]
pub struct RequirementSet {
    facts: SharedSet<RequirementFact>,
}

impl RequirementSet {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn one(fact: RequirementFact) -> Self {
        Self::from_iter([fact])
    }

    pub fn insert(&mut self, fact: RequirementFact) -> bool {
        self.facts.insert(fact)
    }

    pub fn contains(&self, fact: &RequirementFact) -> bool {
        self.facts.contains(fact)
    }

    pub fn iter(&self) -> impl Iterator<Item = &RequirementFact> {
        self.facts.iter()
    }

    pub fn union_assign(&mut self, other: &RequirementSet) -> bool {
        self.facts.union_assign(&other.facts)
    }
}

impl FromIterator<RequirementFact> for RequirementSet {
    fn from_iter<T: IntoIterator<Item = RequirementFact>>(iter: T) -> Self {
        Self {
            facts: iter.into_iter().collect(),
        }
    }
}
