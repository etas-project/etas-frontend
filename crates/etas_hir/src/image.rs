//! Export views of the same HIR. Compiler images preserve syntax query
//! indexes. Execution images use paged nodes and keep the origins used by evaluation.
use std::cell::Cell;

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub enum HirImageMode {
    #[default]
    Compiler,
    Runtime,
}

thread_local! {
    static MODE: Cell<HirImageMode> = const { Cell::new(HirImageMode::Compiler) };
}

/// Selects the wire representation for a synchronous encode or decode. Nested
/// codecs restore the surrounding image mode on return.
pub fn with_hir_image_mode<T>(mode: HirImageMode, encode: impl FnOnce() -> T) -> T {
    struct Restore(HirImageMode);
    impl Drop for Restore {
        fn drop(&mut self) {
            MODE.set(self.0);
        }
    }
    let _restore = Restore(MODE.replace(mode));
    encode()
}

impl HirImageMode {
    pub fn current() -> Self {
        MODE.get()
    }
}

pub(crate) fn compiler_indexes() -> bool {
    HirImageMode::current() == HirImageMode::Compiler
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Arena, HirExprId, ImageMap, view::ExprIndex};

    #[test]
    fn scope_images_keep_frame_symbols_and_export_names_only_for_the_compiler() {
        use crate::{HirModuleId, ScopeOwner, ScopeTree, SymbolId};
        let mut scopes = ScopeTree::default();
        let root = scopes.alloc(
            None,
            ScopeOwner::Module(HirModuleId(0)),
            etas_core::Span::empty(etas_core::SourceId(0), etas_core::TextSize(0)),
        );
        let symbol = SymbolId(7);
        scopes.insert(root, "value".into(), symbol);
        for (mode, binding) in [
            (HirImageMode::Compiler, Some(symbol)),
            (HirImageMode::Runtime, None),
        ] {
            let loaded: ScopeTree = with_hir_image_mode(mode, || {
                let config = bincode::config::standard();
                let bytes = bincode::serde::encode_to_vec(&scopes, config).unwrap();
                bincode::serde::decode_from_slice(&bytes, config).unwrap().0
            });
            assert_eq!(loaded.get(root).unwrap().symbols, [symbol]);
            assert_eq!(loaded.lookup_local(root, "value"), binding);
        }
    }

    #[test]
    fn installed_node_table_preserves_ids_across_masks_and_edits() {
        let ids = (4..130).filter(|id| id % 3 != 0).chain([4096, 4100]);
        let mut source = crate::ImageIdMap::default();
        for id in ids.clone() {
            source.insert(HirExprId(id), id + 1);
        }
        let mut table = with_hir_image_mode(HirImageMode::Runtime, || {
            let config = bincode::config::standard();
            let bytes = bincode::serde::encode_to_vec(&source, config).unwrap();
            let (table, used): (crate::ImageIdMap<HirExprId, u32>, _) =
                bincode::serde::decode_from_slice(&bytes, config).unwrap();
            assert_eq!(used, bytes.len());
            table
        });
        assert!(
            table
                .iter()
                .map(|(id, v)| (id.0, *v))
                .eq(ids.clone().map(|id| (id, id + 1)))
        );
        for id in ids {
            assert_eq!(table.get(&HirExprId(id)), Some(&(id + 1)));
        }
        assert_eq!(table.get(&HirExprId(63)), None);
        table.insert(HirExprId(63), 23);
        assert_eq!(table[&HirExprId(63)], 23);
    }

    #[test]
    fn installed_parent_links_preserve_compound_bodies_and_full_width_ids() {
        use crate::{HirBodyKind, HirBodyRef, HirItemId, HirOwner, HirStmtId, view::OwnerMap};
        let owners = [
            HirOwner::Stmt(HirStmtId(42)),
            HirOwner::Expr(HirExprId(u32::MAX)),
            HirOwner::Body(HirBodyRef::new(
                HirItemId(9),
                HirBodyKind::MatchArm {
                    expr: HirExprId(3),
                    arm: 1,
                },
            )),
        ];
        let mut source = ImageMap::default();
        for (i, owner) in owners.into_iter().enumerate() {
            source.insert(HirExprId(i as u32), owner);
        }
        with_hir_image_mode(HirImageMode::Runtime, || {
            let cfg = bincode::config::standard();
            let bytes = bincode::serde::encode_to_vec(&source, cfg).unwrap();
            let (links, used): (OwnerMap<HirExprId>, _) =
                bincode::serde::decode_from_slice(&bytes, cfg).unwrap();
            assert_eq!(used, bytes.len());
            for (i, owner) in owners.into_iter().enumerate() {
                assert_eq!(links.get(&HirExprId(i as u32)), Some(owner));
            }
            assert_eq!(bincode::serde::encode_to_vec(&links, cfg).unwrap(), bytes);
        });
    }

    #[test]
    fn installed_ownership_preserves_contiguous_functions_and_gaps() {
        let mut index = ExprIndex::default();
        for (first, owner) in [(8, 3_u32), (160, 5)] {
            for id in first..first + 96 {
                index.insert(HirExprId(id), owner);
            }
        }
        let mut loaded = with_hir_image_mode(HirImageMode::Runtime, || {
            let config = bincode::config::standard();
            let bytes = bincode::serde::encode_to_vec(&index, config).unwrap();
            let (restored, _): (ExprIndex<u32>, _) =
                bincode::serde::decode_from_slice(&bytes, config).unwrap();
            assert_eq!(
                bincode::serde::encode_to_vec(&restored, config).unwrap(),
                bytes
            );
            restored
        });
        for id in 0..256 {
            assert_eq!(loaded.get(&HirExprId(id)), index.get(&HirExprId(id)));
        }
        loaded.insert(HirExprId(128), 9);
        assert_eq!(loaded.get(&HirExprId(128)), Some(&9));
    }

    #[test]
    fn runtime_pages_preserve_sparse_ids_and_edits_across_page_boundaries() {
        let mut arena = Arena::default();
        arena.extend_linked((0..150).map(|i| (HirExprId(3 * i), format!("expr-{i}"))));
        let mut owners = ImageMap::default();
        for i in (0..150).rev() {
            owners.insert(HirExprId(3 * i), i / 4);
        }
        let (mut loaded, loaded_owners): (Arena<HirExprId, String>, ImageMap<HirExprId, u32>) =
            with_hir_image_mode(HirImageMode::Runtime, || {
                let config = bincode::config::standard();
                let bytes = bincode::serde::encode_to_vec((&arena, &owners), config).unwrap();
                bincode::serde::decode_from_slice(&bytes, config).unwrap().0
            });
        let installed = with_hir_image_mode(HirImageMode::Runtime, || {
            let config = bincode::config::standard();
            let bytes = bincode::serde::encode_to_vec(&owners, config).unwrap();
            let (index, _): (ExprIndex<u32>, _) =
                bincode::serde::decode_from_slice(&bytes, config).unwrap();
            assert_eq!(
                bincode::serde::encode_to_vec(&index, config).unwrap(),
                bytes
            );
            index
        });
        for (id, value) in arena.iter() {
            assert_eq!(loaded.get(id), Some(value));
            assert_eq!(loaded_owners.get(&id), owners.get(&id));
            assert_eq!(installed.get(&id), owners.get(&id));
            assert_eq!(installed.get(&HirExprId(id.0 + 1)), None);
            assert!(loaded.get(HirExprId(id.0 + 1)).is_none());
        }
        let last = HirExprId(447);
        loaded[last].push('!');
        let added = loaded.alloc("next".to_owned());
        assert_eq!(added, HirExprId(448));
        assert_eq!(loaded[last], "expr-149!");
    }
}
