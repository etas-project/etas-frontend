use std::collections::HashMap;

use etas_core::{SourceId, Span};

use crate::{
    HirBlockId, HirExprId, HirHandlerArmId, HirItemId, HirPatId, HirStmtId, HirTypeId, SymbolId,
};

etas_core::id_type!(SyntaxNodeId);

#[derive(Clone, Debug, Default, etas_core::RetainedSize, serde::Serialize, serde::Deserialize)]
pub struct SourceMap {
    #[serde(serialize_with = "crate::serde_ordered::sources")]
    pub lexical_sources: HashMap<SourceId, SourceId>,
    #[serde(serialize_with = "crate::serde_ordered::compiler_map")]
    pub item_sources: HashMap<HirItemId, HirOrigin>,
    #[serde(serialize_with = "crate::source_map::expression_origins")]
    pub expr_sources: HashMap<HirExprId, HirOrigin>,
    #[serde(serialize_with = "crate::serde_ordered::compiler_map")]
    pub handler_arm_sources: HashMap<HirHandlerArmId, HirOrigin>,
    #[serde(serialize_with = "crate::serde_ordered::compiler_map")]
    pub stmt_sources: HashMap<HirStmtId, HirOrigin>,
    #[serde(serialize_with = "crate::serde_ordered::compiler_map")]
    pub pat_sources: HashMap<HirPatId, HirOrigin>,
    #[serde(serialize_with = "crate::serde_ordered::compiler_map")]
    pub type_sources: HashMap<HirTypeId, HirOrigin>,
    #[serde(serialize_with = "crate::serde_ordered::compiler_map")]
    pub block_sources: HashMap<HirBlockId, HirOrigin>,
    pub symbol_sources: crate::ImageIdMap<SymbolId, HirOrigin>,
    #[serde(serialize_with = "crate::serde_ordered::compiler_map")]
    pub syntax_nodes: HashMap<SyntaxNodeId, SyntaxNodeRef>,
    #[serde(serialize_with = "crate::serde_ordered::compiler_map")]
    pub syntax_to_hir: HashMap<SyntaxNodeId, Vec<HirNodeRef>>,
}

// Runtime nodes already carry their diagnostic span. Constant evaluation also
// needs to distinguish a lowered collection literal from an ordinary call.
fn expression_origins<S: serde::Serializer>(
    origins: &HashMap<HirExprId, HirOrigin>,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    if crate::image::compiler_indexes() {
        return crate::serde_ordered::map(origins, serializer);
    }
    let markers: std::collections::BTreeMap<_, _> = origins
        .iter()
        .filter(|(_, origin)| origin.is_collection_literal())
        .collect();
    serde::Serialize::serialize(&markers, serializer)
}

impl SourceMap {
    pub fn is_collection_literal(&self, expr: HirExprId) -> bool {
        self.expr_sources
            .get(&expr)
            .is_some_and(HirOrigin::is_collection_literal)
    }

    pub fn mark_collection_literal(&mut self, expr: HirExprId, span: Span) {
        let origin = match self
            .expr_sources
            .get(&expr)
            .and_then(HirOrigin::primary_syntax)
        {
            Some(primary) => HirOrigin::Desugared {
                primary: Box::new(primary),
                related: Vec::new(),
                desugaring: DesugaringKind::CollectionLiteral,
            },
            None => HirOrigin::Synthetic {
                span,
                reason: SyntheticOriginReason::CollectionLiteral,
            },
        };
        self.expr_sources.insert(expr, origin);
    }
    /// Generated body locations retain their own diagnostic source while name
    /// lookup uses the definition's original module-part environment.
    pub fn lexical_source(&self, source: SourceId) -> SourceId {
        self.lexical_sources.get(&source).copied().unwrap_or(source)
    }
}

#[derive(
    Clone, Copy, Debug, PartialEq, Eq, etas_core::RetainedSize, serde::Serialize, serde::Deserialize,
)]
pub struct SyntaxNodeRef {
    pub id: SyntaxNodeId,
    pub span: Span,
    pub kind: SyntaxNodeKind,
    pub parent: Option<SyntaxNodeId>,
    pub child_index: u32,
}

#[derive(
    Clone,
    Copy,
    Debug,
    PartialEq,
    Eq,
    Hash,
    etas_core::RetainedSize,
    serde::Serialize,
    serde::Deserialize,
)]
pub enum SyntaxNodeKind {
    Item,
    Expr,
    HandlerArm,
    Stmt,
    Pattern,
    Type,
    Block,
    Symbol,
}

#[derive(
    Clone, Debug, PartialEq, Eq, etas_core::RetainedSize, serde::Serialize, serde::Deserialize,
)]
pub enum HirOrigin {
    Direct(SyntaxNodeRef),
    Desugared {
        primary: Box<SyntaxNodeRef>,
        related: Vec<SyntaxNodeRef>,
        desugaring: DesugaringKind,
    },
    Synthetic {
        span: Span,
        reason: SyntheticOriginReason,
    },
    Error {
        span: Span,
    },
}

impl HirOrigin {
    fn is_collection_literal(&self) -> bool {
        matches!(
            self,
            Self::Desugared {
                desugaring: DesugaringKind::CollectionLiteral,
                ..
            } | Self::Synthetic {
                reason: SyntheticOriginReason::CollectionLiteral,
                ..
            }
        )
    }

    pub fn span(&self) -> Span {
        match self {
            Self::Direct(source) => source.span,
            Self::Desugared { primary, .. } => primary.span,
            Self::Synthetic { span, .. } | Self::Error { span } => *span,
        }
    }

    pub fn primary_syntax(&self) -> Option<SyntaxNodeRef> {
        match self {
            Self::Direct(source) => Some(*source),
            Self::Desugared { primary, .. } => Some(**primary),
            Self::Synthetic { .. } | Self::Error { .. } => None,
        }
    }
}

#[derive(
    Clone, Copy, Debug, PartialEq, Eq, etas_core::RetainedSize, serde::Serialize, serde::Deserialize,
)]
pub enum DesugaringKind {
    MatchStatementExpr,
    CollectionLiteral,
    ConstructorInjection,
    TypeStage,
}

#[derive(
    Clone, Copy, Debug, PartialEq, Eq, etas_core::RetainedSize, serde::Serialize, serde::Deserialize,
)]
pub enum SyntheticOriginReason {
    LoweringGenerated,
    CollectionLiteral,
    Recovery,
}

#[derive(
    Clone, Copy, Debug, PartialEq, Eq, etas_core::RetainedSize, serde::Serialize, serde::Deserialize,
)]
pub enum HirNodeRef {
    Item(HirItemId),
    Expr(HirExprId),
    HandlerArm(HirHandlerArmId),
    Stmt(HirStmtId),
    Pat(HirPatId),
    Type(HirTypeId),
    Block(HirBlockId),
    Symbol(SymbolId),
}

#[derive(Clone, Debug, Default, etas_core::RetainedSize)]
pub struct SourceMapBuilder {
    source_map: SourceMap,
    syntax_node_ids: HashMap<SyntaxNodeKey, SyntaxNodeId>,
    forward_only: bool,
}

impl SourceMapBuilder {
    pub(crate) fn retain_forward_origins_only(&mut self) {
        self.forward_only = true;
        self.source_map.syntax_nodes = Default::default();
        self.source_map.syntax_to_hir = Default::default();
    }

    pub fn mark_collection_literal(&mut self, expr: HirExprId, span: Span) {
        self.source_map.mark_collection_literal(expr, span);
    }
    pub fn bind_lexical_source(&mut self, generated: SourceId, definition: SourceId) -> bool {
        if generated == definition {
            return true;
        }
        if self.source_map.lexical_sources.contains_key(&definition)
            || self
                .source_map
                .lexical_sources
                .values()
                .any(|origin| *origin == generated)
            || self
                .source_map
                .lexical_sources
                .get(&generated)
                .is_some_and(|existing| *existing != definition)
        {
            return false;
        }
        self.source_map
            .lexical_sources
            .insert(generated, definition);
        true
    }
    pub fn finish(self) -> SourceMap {
        self.source_map
    }

    pub fn map_item(&mut self, id: HirItemId, span: Span) {
        let origin = self.direct_origin(SyntaxNodeKind::Item, span);
        self.record(&origin, HirNodeRef::Item(id));
        self.source_map.item_sources.insert(id, origin);
    }

    pub fn map_expr(&mut self, id: HirExprId, span: Span) {
        let origin = self.direct_origin(SyntaxNodeKind::Expr, span);
        self.record(&origin, HirNodeRef::Expr(id));
        self.source_map.expr_sources.insert(id, origin);
    }

    pub fn map_handler_arm(&mut self, id: HirHandlerArmId, span: Span) {
        let origin = self.direct_origin(SyntaxNodeKind::HandlerArm, span);
        self.record(&origin, HirNodeRef::HandlerArm(id));
        self.source_map.handler_arm_sources.insert(id, origin);
    }

    pub fn map_stmt(&mut self, id: HirStmtId, span: Span) {
        let origin = self.direct_origin(SyntaxNodeKind::Stmt, span);
        self.record(&origin, HirNodeRef::Stmt(id));
        self.source_map.stmt_sources.insert(id, origin);
    }

    pub fn map_pat(&mut self, id: HirPatId, span: Span) {
        let origin = self.direct_origin(SyntaxNodeKind::Pattern, span);
        self.record(&origin, HirNodeRef::Pat(id));
        self.source_map.pat_sources.insert(id, origin);
    }

    pub fn map_type(&mut self, id: HirTypeId, span: Span) {
        let origin = self.direct_origin(SyntaxNodeKind::Type, span);
        self.record(&origin, HirNodeRef::Type(id));
        self.source_map.type_sources.insert(id, origin);
    }

    pub fn map_block(&mut self, id: HirBlockId, span: Span) {
        let origin = self.direct_origin(SyntaxNodeKind::Block, span);
        self.record(&origin, HirNodeRef::Block(id));
        self.source_map.block_sources.insert(id, origin);
    }

    pub fn map_symbol(&mut self, id: SymbolId, span: Span) {
        let origin = self.direct_origin(SyntaxNodeKind::Symbol, span);
        self.record(&origin, HirNodeRef::Symbol(id));
        self.source_map.symbol_sources.insert(id, origin);
    }

    fn direct_origin(&mut self, kind: SyntaxNodeKind, span: Span) -> HirOrigin {
        HirOrigin::Direct(self.syntax_ref(kind, span))
    }

    fn syntax_ref(&mut self, kind: SyntaxNodeKind, span: Span) -> SyntaxNodeRef {
        let key = SyntaxNodeKey { kind, span };
        // IDs are allocated in first-use order, independently of whether
        // consumers need the inverse syntax index.
        let next = SyntaxNodeId(self.syntax_node_ids.len().min(u32::MAX as usize) as u32);
        let id = *self.syntax_node_ids.entry(key).or_insert(next);
        let source = SyntaxNodeRef {
            id,
            span,
            kind,
            parent: None,
            child_index: 0,
        };
        if !self.forward_only && id == next {
            self.source_map.syntax_nodes.insert(id, source);
        }
        source
    }

    fn record(&mut self, origin: &HirOrigin, node: HirNodeRef) {
        if !self.forward_only
            && let Some(source) = origin.primary_syntax()
        {
            self.source_map
                .syntax_to_hir
                .entry(source.id)
                .or_default()
                .push(node);
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, etas_core::RetainedSize)]
struct SyntaxNodeKey {
    kind: SyntaxNodeKind,
    span: Span,
}

#[cfg(test)]
mod tests;
