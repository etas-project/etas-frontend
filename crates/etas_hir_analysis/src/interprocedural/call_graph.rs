use std::collections::{BTreeMap, BTreeSet};

use etas_utils::GraphView;

use super::AnalysisUnit;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallGraph<U>
where
    U: AnalysisUnit,
{
    dependencies: BTreeMap<U, BTreeSet<U>>,
    dependents: BTreeMap<U, BTreeSet<U>>,
}

impl<U> Default for CallGraph<U>
where
    U: AnalysisUnit,
{
    fn default() -> Self {
        Self {
            dependencies: BTreeMap::new(),
            dependents: BTreeMap::new(),
        }
    }
}

impl<U> CallGraph<U>
where
    U: AnalysisUnit,
{
    pub fn new() -> Self {
        Self::default()
    }

    pub fn add_unit(&mut self, unit: U) {
        self.dependencies.entry(unit).or_default();
        self.dependents.entry(unit).or_default();
    }

    pub fn add_call(&mut self, caller: U, callee: U) {
        self.add_unit(caller);
        self.add_unit(callee);
        self.dependencies.entry(caller).or_default().insert(callee);
        self.dependents.entry(callee).or_default().insert(caller);
    }

    pub fn has_call(&self, caller: U, callee: U) -> bool {
        self.dependencies
            .get(&caller)
            .is_some_and(|edges| edges.contains(&callee))
    }

    pub(super) fn clear_dependencies(&mut self, unit: U) -> BTreeSet<U> {
        let prior = std::mem::take(self.dependencies.entry(unit).or_default());
        for dependency in &prior {
            self.dependents.get_mut(dependency).unwrap().remove(&unit);
        }
        prior
    }

    pub(super) fn has_dependencies(&self, unit: U, previous: &BTreeSet<U>) -> bool {
        self.dependencies.get(&unit) == Some(previous)
    }

    pub(super) fn same_units(&self, units: &[U]) -> bool {
        self.dependencies.len() == units.len() && self.dependencies.keys().eq(units)
    }

    pub fn units(&self) -> Vec<U> {
        self.dependencies.keys().copied().collect()
    }

    pub fn iter_dependencies(&self, unit: U) -> impl Iterator<Item = U> + '_ {
        self.dependencies.get(&unit).into_iter().flatten().copied()
    }

    pub fn dependencies(&self, unit: U) -> Vec<U> {
        self.iter_dependencies(unit).collect()
    }

    pub fn iter_dependents(&self, unit: U) -> impl Iterator<Item = U> + '_ {
        self.dependents.get(&unit).into_iter().flatten().copied()
    }

    pub fn dependents(&self, unit: U) -> Vec<U> {
        self.iter_dependents(unit).collect()
    }
}

impl<U> GraphView for CallGraph<U>
where
    U: AnalysisUnit + Eq,
{
    type Node = U;

    fn nodes(&self) -> Vec<Self::Node> {
        self.units()
    }

    fn successors(&self, node: &Self::Node) -> Vec<Self::Node> {
        self.dependencies(*node)
    }
}
