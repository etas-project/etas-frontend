use etas_core::Span;

use crate::{
    Arena, HirItemId, HirModuleId, PathSegment, ResolvedPath, ScopeId, SymbolId, Visibility,
};

pub type HirModuleArena = Arena<HirModuleId, HirModule>;

#[derive(Clone, Debug, etas_core::RetainedSize, serde::Serialize, serde::Deserialize)]
pub struct HirModule {
    pub id: HirModuleId,
    pub name: Option<ResolvedPath>,
    pub imports: Vec<HirImport>,
    pub items: Vec<HirItemId>,
    pub scope: ScopeId,
    pub span: Span,
}

#[derive(Clone, Debug, etas_core::RetainedSize, serde::Serialize, serde::Deserialize)]
pub struct HirImport {
    pub source: HirImportSource,
    pub kind: HirImportKind,
    pub target: ResolvedPath,
    pub binding: Option<HirImportBinding>,
    pub visibility: Visibility,
    pub span: Span,
}

#[derive(
    Clone, Copy, Debug, PartialEq, Eq, etas_core::RetainedSize, serde::Serialize, serde::Deserialize,
)]
pub enum HirImportKind {
    Single,
    GroupMember,
    Wildcard,
}

#[derive(Clone, Debug, etas_core::RetainedSize, serde::Serialize, serde::Deserialize)]
pub enum HirImportSource {
    Single {
        path_span: Span,
    },
    GroupMember {
        prefix: Vec<PathSegment>,
        member: PathSegment,
        group_span: Span,
    },
    Wildcard {
        prefix: Vec<PathSegment>,
        star_span: Span,
    },
}

#[derive(Clone, Debug, etas_core::RetainedSize, serde::Serialize, serde::Deserialize)]
pub struct HirImportBinding {
    pub symbol: SymbolId,
    pub local_name: String,
    pub local_name_span: Span,
    pub is_alias: bool,
}

/// Execution resolves imports through the checked symbol and dispatch tables.
/// The compiler image retains the source declarations for resolution and reflection.
pub(super) fn serialize_modules<S: serde::Serializer>(
    modules: &HirModuleArena,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    use serde::Serialize;
    if crate::image::compiler_indexes() {
        return modules.serialize(serializer);
    }
    modules
        .map_rows(|module| HirModule {
            id: module.id,
            name: module.name.clone(),
            imports: Vec::new(),
            items: module.items.clone(),
            scope: module.scope,
            span: module.span,
        })
        .serialize(serializer)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{HirImageMode, HirProgram, with_hir_image_mode};

    #[test]
    fn source_imports_remain_in_the_compiler_image() {
        let mut program = HirProgram::default();
        let span = Span::empty(etas_core::SourceId(0), etas_core::TextSize(0));
        let id = program.modules_arena.alloc_with_id(|id| HirModule {
            id,
            span,
            scope: ScopeId(0),
            name: None,
            items: vec![HirItemId(7)],
            imports: vec![HirImport {
                source: HirImportSource::Single { path_span: span },
                kind: HirImportKind::Single,
                target: crate::unresolved_path_from_segments(&["some", "helper"], span),
                binding: None,
                visibility: Visibility::Private,
                span,
            }],
        });
        for (mode, count) in [(HirImageMode::Compiler, 1), (HirImageMode::Runtime, 0)] {
            let restored: HirProgram = with_hir_image_mode(mode, || {
                let config = bincode::config::standard();
                let bytes = bincode::serde::encode_to_vec(&program, config).unwrap();
                bincode::serde::decode_from_slice(&bytes, config).unwrap().0
            });
            assert_eq!(restored.modules_arena[id].imports.len(), count);
            assert_eq!(restored.modules_arena[id].items, [HirItemId(7)]);
        }
    }
}
