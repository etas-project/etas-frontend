//! Request-local body directory for the one-shot compiler. Never serialize
//! these ordinals. A directory belongs to its ProjectContext (one package,
//! source set and revision), and cannot be shared with its linked SDK.
//!
//! UnitId selects the source identity in UnitTree and the dependency proof
//! in the cache. HirItemId is the common key of HIR item_bodies (including
//! nested units), TypeFacts, EffectFacts and the semantic dependency graph.
//! Reification and effect solving update those tables in place. Retaining
//! their keys instead of pointers keeps a lookup on the current revision.
use crate::{AstBodyRef, HirBodyBindings, ProjectContext, UnitId, UnitTarget, UnitTree};
use etas_hir::{HirBlockId, HirExprId, HirItemId};
use etas_utils::compiler_memory as memory;

pub(crate) struct BodyIndex {
    entries: Vec<Entry>,
    blocks: Vec<HirBlockId>,
    expressions: Vec<HirExprId>,
}

struct Entry {
    source: UnitId,
    item: HirItemId,
    block_end: usize,
    expr_end: usize,
}

impl ProjectContext {
    /// Source capture is the final reader of root blocks. The cache proof
    /// also needs the original node order and expression owners. Once both
    /// consumers are done the AST-keyed maps no longer have any users on
    /// this path. Leave full/interactive projects and overlays untouched.
    pub(crate) fn freeze_body_index(&mut self) {
        if !self.streams_type_bodies() {
            return;
        }
        let (Some(tree), Some(mut bindings)) = (&self.units, self.hir_body_bindings.take()) else {
            return;
        };
        let _stage = memory::stage("frontend.freeze_body_index");
        if memory::enabled() {
            let mut visitor = etas_core::memory::MemoryVisitor::default();
            visitor.enqueue(&bindings);
            memory::count(
                "body_index.retired_binding_bytes",
                visitor.retained_bytes() as usize,
            );
        }
        let mut index = BodyIndex {
            entries: Vec::with_capacity(bindings.body_items.len()),
            blocks: Vec::with_capacity(bindings.body_blocks.values().map(Vec::len).sum()),
            expressions: Vec::with_capacity(bindings.body_exprs.values().map(Vec::len).sum()),
        };
        for (unit, node) in tree.nodes.iter() {
            let UnitTarget::AstBody(body) = &node.target else {
                continue;
            };
            let Some(&item) = bindings.body_items.get(body) else {
                continue;
            };
            // Ranges index the packed lists, not HIR. Node IDs need not be
            // consecutive, and traversal order is significant for rewrites.
            if let Some(blocks) = bindings.body_blocks.remove(body) {
                index.blocks.extend(blocks);
            }
            if let Some(expressions) = bindings.body_exprs.remove(body) {
                index.expressions.extend(expressions);
            }
            index.entries.push(Entry {
                source: unit,
                item,
                block_end: index.blocks.len(),
                expr_end: index.expressions.len(),
            });
        }
        memory::count("body_index.owners", index.entries.len());
        memory::count(
            "body_index.directory_bytes",
            index.entries.capacity() * size_of::<Entry>()
                + index.blocks.capacity() * size_of::<HirBlockId>()
                + index.expressions.capacity() * size_of::<HirExprId>(),
        );
        self.body_index = Some(index);
    }
}

impl BodyIndex {
    fn position(&self, unit: UnitId) -> Option<usize> {
        self.entries
            .binary_search_by_key(&unit, |entry| entry.source)
            .ok()
    }

    pub(crate) fn item(&self, unit: UnitId) -> Option<HirItemId> {
        Some(self.entries[self.position(unit)?].item)
    }

    pub(crate) fn owners(&self) -> impl Iterator<Item = (UnitId, HirItemId)> + '_ {
        self.entries.iter().map(|entry| (entry.source, entry.item))
    }

    pub(crate) fn nodes(&self, unit: UnitId) -> (&[HirBlockId], &[HirExprId]) {
        let Some(slot) = self.position(unit) else {
            return (&[], &[]);
        };
        let current = &self.entries[slot];
        let (b, e) = if slot == 0 {
            (0, 0)
        } else {
            let previous = &self.entries[slot - 1];
            (previous.block_end, previous.expr_end)
        };
        (
            &self.blocks[b..current.block_end],
            &self.expressions[e..current.expr_end],
        )
    }

    // Only needed while forming persistent dependency fingerprints. Preserve
    // the same last-owner rule as HirBodyBindings, even for shared nodes.
    pub(crate) fn expression_owners<'a>(
        tree: &'a UnitTree,
        bindings: &HirBodyBindings,
        len: usize,
    ) -> Vec<Option<&'a AstBodyRef>> {
        let mut owners = vec![None; len];
        for (_, node) in tree.nodes.iter() {
            if let UnitTarget::AstBody(body) = &node.target
                && let Some(expressions) = bindings.body_exprs.get(body)
            {
                for expr in expressions {
                    owners[expr.0 as usize] = Some(body);
                }
            }
        }
        memory::count(
            "body_index.fingerprint_owner_bytes",
            owners.capacity() * size_of::<Option<&AstBodyRef>>(),
        );
        owners
    }
}
