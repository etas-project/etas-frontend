use std::collections::HashMap;

use crate::{
    HirBlockId, HirExprId, HirHandlerArmId, HirItemId, HirModuleId, HirPatId, HirStmtId, ScopeId,
};

#[derive(Clone, Debug, Default, serde::Serialize, serde::Deserialize, etas_core::RetainedSize)]
pub struct HirTreeIndex {
    #[serde(serialize_with = "crate::serde_ordered::compiler_tree_map")]
    pub item_children: HashMap<HirItemId, Vec<HirItemId>>,
    #[serde(serialize_with = "crate::serde_ordered::compiler_tree_map")]
    pub module_items: HashMap<HirModuleId, Vec<HirItemId>>,
    #[serde(serialize_with = "crate::serde_ordered::compiler_tree_map")]
    pub item_module: HashMap<HirItemId, HirModuleId>,
    pub item_body: HashMap<HirItemId, HirBodyRef>,
    #[serde(serialize_with = "crate::serde_ordered::compiler_tree_map")]
    pub item_bodies: HashMap<HirItemId, Vec<HirBodyRef>>,
    pub body_owner: HashMap<HirBodyRef, HirOwner>,
    #[serde(serialize_with = "crate::serde_ordered::compiler_tree_map")]
    pub owned_bodies: HashMap<HirOwner, Vec<HirBodyRef>>,
    pub body_blocks: HashMap<HirBodyRef, Vec<HirBlockId>>,
    #[serde(serialize_with = "crate::serde_ordered::compiler_tree_map")]
    pub body_exprs: HashMap<HirBodyRef, Vec<HirExprId>>,
    pub block_owner: super::OwnerMap<HirBlockId>,
    pub stmt_block: crate::ImageIdMap<HirStmtId, HirBlockId>,
    #[serde(serialize_with = "crate::serde_ordered::compiler_tree_map")]
    pub stmt_item: HashMap<HirStmtId, HirItemId>,
    pub expr_owner: super::OwnerMap<HirExprId>,
    pub expr_item: super::ExprIndex<HirItemId>,
    pub handler_arm_owner: HashMap<HirHandlerArmId, HirOwner>,
    pub pat_owner: super::OwnerMap<HirPatId>,
    #[serde(serialize_with = "crate::serde_ordered::compiler_tree_map")]
    pub scope_children: HashMap<ScopeId, Vec<ScopeId>>,
    #[serde(serialize_with = "crate::serde_ordered::compiler_tree_map")]
    pub scope_by_owner: HashMap<HirOwner, Vec<ScopeId>>,
}

#[derive(Clone, Debug, PartialEq, Eq, etas_core::RetainedSize)]
pub struct HirTreeIndexError {
    pub diagnostics: Vec<HirTreeIndexDiagnostic>,
}

impl std::fmt::Display for HirTreeIndexError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "invalid HIR tree index")?;
        for diagnostic in &self.diagnostics {
            write!(f, "\n  - {diagnostic:?}")?;
        }
        Ok(())
    }
}

impl std::error::Error for HirTreeIndexError {}

#[derive(Clone, Debug, PartialEq, Eq, etas_core::RetainedSize)]
pub enum HirTreeIndexDiagnostic {
    MissingNode {
        kind: HirTreeNodeKind,
        id: u32,
        owner: Option<HirOwner>,
    },
    DuplicateOwner {
        kind: HirTreeNodeKind,
        id: u32,
        previous: HirOwner,
        next: HirOwner,
    },
    OrphanNode {
        kind: HirTreeNodeKind,
        id: u32,
    },
    MissingScope {
        scope: ScopeId,
        owner: Option<HirOwner>,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, etas_core::RetainedSize)]
pub enum HirTreeNodeKind {
    Module,
    Item,
    Body,
    Block,
    Statement,
    Expr,
    HandlerArm,
    Pattern,
    Scope,
}

#[derive(
    Clone,
    Copy,
    Debug,
    PartialEq,
    Eq,
    Hash,
    serde::Serialize,
    serde::Deserialize,
    etas_core::RetainedSize,
)]
pub struct HirBodyRef {
    pub item: HirItemId,
    pub kind: HirBodyKind,
}

impl HirBodyRef {
    pub fn new(item: HirItemId, kind: HirBodyKind) -> Self {
        Self { item, kind }
    }
}

#[derive(
    Clone,
    Copy,
    Debug,
    PartialEq,
    Eq,
    Hash,
    serde::Serialize,
    serde::Deserialize,
    etas_core::RetainedSize,
)]
pub enum HirBodyKind {
    Flow,
    Tool,
    Agent,
    TopLevelLet,
    ImplFlow(u32),
    AnnotationArg {
        annotation: u32,
        arg: u32,
    },
    ParameterDefault {
        parameter: crate::SymbolId,
    },
    Lambda(HirExprId),
    HandlerArm(HirHandlerArmId),
    MatchArm {
        expr: HirExprId,
        arm: u32,
    },
    FieldAnnotation {
        field: crate::SymbolId,
        annotation: u32,
        arg: u32,
    },
}

#[derive(
    Clone,
    Copy,
    Debug,
    PartialEq,
    Eq,
    Hash,
    serde::Serialize,
    serde::Deserialize,
    etas_core::RetainedSize,
)]
pub enum HirOwner {
    Module(HirModuleId),
    Item(HirItemId),
    Body(HirBodyRef),
    Block(HirBlockId),
    Stmt(HirStmtId),
    Expr(HirExprId),
    HandlerArm(HirHandlerArmId),
    Pattern(HirPatId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, etas_core::RetainedSize)]
pub enum HirTreeChild {
    Expr(HirExprId),
    Block(HirBlockId),
    Stmt(HirStmtId),
    HandlerArm(HirHandlerArmId),
    Pattern(HirPatId),
}
