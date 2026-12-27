//! The object index uses the canonical ordered dependency map wire format.
//! Avoid building a tree (and allocating a node per tiny adjacency set) until
//! a selected checked image actually needs its own, projected dependency graph.
use crate::{SemanticDependency as Node, project::CheckedSemanticDependencies};
use etas_hir::HirItemId;
use serde::{Deserialize, Serialize, de::MapAccess, ser::SerializeMap};
use std::{collections::BTreeSet, sync::OnceLock};

#[derive(Debug, Default)]
pub struct DependencyIndex {
    // Source, exclusive end offset in the concatenated target array.
    offsets: Vec<(Node, u32)>,
    targets: Vec<Node>,
    complete: OnceLock<CheckedSemanticDependencies>,
}

impl DependencyIndex {
    pub(super) fn build(graph: &CheckedSemanticDependencies) -> Result<Self, &'static str> {
        let mut index = Self::default();
        for (&source, targets) in &graph.edges {
            // Empty type leaves have no traversal semantics. Empty
            // declaration-expression entries, however, are significant.
            if !matches!(source, Node::Type(_)) || !targets.is_empty() {
                index.push(source, targets.iter().copied())?;
            }
        }
        Ok(index)
    }

    fn push(
        &mut self,
        source: Node,
        targets: impl IntoIterator<Item = Node>,
    ) -> Result<(), &'static str> {
        if self.offsets.last().is_some_and(|(last, _)| *last >= source) {
            return Err("unordered dependency sources");
        }
        self.targets.extend(targets);
        let end = u32::try_from(self.targets.len()).map_err(|_| "too many dependency edges")?;
        self.offsets.push((source, end));
        Ok(())
    }

    fn row(&self, i: usize) -> &[Node] {
        let start = if i == 0 { 0 } else { self.offsets[i - 1].1 };
        &self.targets[start as usize..self.offsets[i].1 as usize]
    }
    fn get(&self, node: &Node) -> Option<&[Node]> {
        self.offsets
            .binary_search_by_key(node, |(id, _)| *id)
            .ok()
            .map(|i| self.row(i))
    }

    fn reachable(&self, roots: impl IntoIterator<Item = HirItemId>) -> BTreeSet<Node> {
        CheckedSemanticDependencies::walk(roots.into_iter().map(Node::Definition), true, |node| {
            self.get(node)
        })
    }

    pub(super) fn execution_definitions(
        &self,
        roots: impl IntoIterator<Item = HirItemId>,
    ) -> BTreeSet<HirItemId> {
        self.reachable(roots)
            .into_iter()
            .filter_map(|node| match node {
                Node::Definition(id) => Some(id),
                _ => None,
            })
            .collect()
    }

    pub(super) fn project(&self, definitions: &BTreeSet<HirItemId>) -> CheckedSemanticDependencies {
        let closure = self.reachable(definitions.iter().copied());
        CheckedSemanticDependencies {
            edges: closure
                .into_iter()
                .filter_map(|id| Some((id, self.get(&id)?.iter().copied().collect())))
                .collect(),
        }
    }
}

// Full public catalog queries retain the complete checked map semantics.
impl std::ops::Deref for DependencyIndex {
    type Target = CheckedSemanticDependencies;
    fn deref(&self) -> &Self::Target {
        self.complete.get_or_init(|| CheckedSemanticDependencies {
            edges: self
                .offsets
                .iter()
                .enumerate()
                .map(|(i, (id, _))| (*id, self.row(i).iter().copied().collect()))
                .collect(),
        })
    }
}

impl Serialize for DependencyIndex {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut map = serializer.serialize_map(Some(self.offsets.len()))?;
        for (i, (source, _)) in self.offsets.iter().enumerate() {
            map.serialize_entry(source, self.row(i))?;
        }
        map.end()
    }
}

impl<'de> Deserialize<'de> for DependencyIndex {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct Edges;
        impl<'de> serde::de::Visitor<'de> for Edges {
            type Value = DependencyIndex;
            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("a sorted checked dependency map")
            }
            fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
                let mut index = DependencyIndex::default();
                while let Some((node, targets)) = map.next_entry::<Node, Vec<Node>>()? {
                    index
                        .push(node, targets)
                        .map_err(serde::de::Error::custom)?;
                }
                index.offsets.shrink_to_fit();
                index.targets.shrink_to_fit();
                Ok(index)
            }
        }
        deserializer.deserialize_map(Edges)
    }
}
