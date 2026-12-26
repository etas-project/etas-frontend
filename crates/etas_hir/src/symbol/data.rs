use etas_core::Span;

use crate::{
    HirExprId, HirItemId, HirModuleId, HirPatId, HirStmtId, HirTypeId, HirTypeParamBound, SymbolId,
    Visibility,
};

#[derive(
    Clone, Debug, PartialEq, Eq, etas_core::RetainedSize, serde::Serialize, serde::Deserialize,
)]
pub struct Symbol {
    pub id: SymbolId,
    pub name: crate::HirText,
    pub kind: SymbolKind,
    pub visibility: Visibility,
    pub defining_module: HirModuleId,
    pub defining_item: Option<HirItemId>,
    pub def: SymbolDef,
    pub declared_type: Option<HirTypeId>,
    pub definition_span: Span,
}

#[derive(
    Clone, Debug, PartialEq, Eq, etas_core::RetainedSize, serde::Serialize, serde::Deserialize,
)]
pub struct SymbolData {
    pub name: String,
    pub kind: SymbolKind,
    pub visibility: Visibility,
    pub defining_module: HirModuleId,
    pub defining_item: Option<HirItemId>,
    pub def: SymbolDef,
    pub declared_type: Option<HirTypeId>,
    pub definition_span: Span,
}

#[derive(
    Clone, Copy, Debug, PartialEq, Eq, etas_core::RetainedSize, serde::Serialize, serde::Deserialize,
)]
pub enum SymbolKind {
    Module,
    TypeAlias,
    Type,
    Enum,
    Spec,
    EnumVariant,
    Flow,
    Agent,
    Tool,
    TopLevelLet,
    Protocol,
    Effect,
    EffectAction,
    Param,
    Local,
    Field,
    TypeParam,
    EffectParam,
    Import,
    StdPreludeAlias,
}

#[derive(
    Clone, Debug, PartialEq, Eq, etas_core::RetainedSize, serde::Serialize, serde::Deserialize,
)]
pub enum SymbolDef {
    Module {
        module: HirModuleId,
    },
    Item {
        item: HirItemId,
    },
    TopLevelLet {
        item: HirItemId,
        ty: Option<HirTypeId>,
        initializer: HirExprId,
        classification: TopLevelLetClassification,
    },
    Param {
        owner: HirItemId,
        param_index: u32,
        pattern: Option<HirPatId>,
        ty: Option<HirTypeId>,
    },
    Local {
        binding: HirStmtId,
        pattern: HirPatId,
        ty: Option<HirTypeId>,
        initializer: Option<HirExprId>,
    },
    PatternBinding {
        owner: PatternBindingOwner,
        pattern: HirPatId,
        ty: Option<HirTypeId>,
        initializer: Option<HirExprId>,
    },
    Field {
        owner: HirItemId,
        field_index: u32,
        ty: HirTypeId,
    },
    EffectAction {
        declaring_item: HirItemId,
        owner_effect: Option<SymbolId>,
        action_index: u32,
    },
    TypeParam {
        owner: HirItemId,
        param_index: u32,
        bounds: Vec<HirTypeParamBound>,
    },
    EffectParam {
        owner: HirItemId,
        param_index: u32,
    },
    EnumVariant {
        enum_item: HirItemId,
        variant_index: u32,
    },
    ExternalEnumVariant {
        enum_path: Vec<String>,
        variant_index: u32,
    },
    ImportAlias {
        path: Vec<String>,
        origin: ImportAliasOrigin,
    },
    Synthetic {
        reason: SyntheticSymbolReason,
    },
    Error,
}

#[derive(
    Clone, Copy, Debug, PartialEq, Eq, etas_core::RetainedSize, serde::Serialize, serde::Deserialize,
)]
pub enum ImportAliasOrigin {
    SourceImport,
    StdPrelude,
    /// Compiler-created reference to a verified primitive ABI in std source.
    NativeBinding,
    /// Imported constructor of the session's checked standard enum layout.
    StdEnumVariant {
        variant_index: u32,
    },
}

#[derive(
    Clone, Copy, Debug, PartialEq, Eq, etas_core::RetainedSize, serde::Serialize, serde::Deserialize,
)]
pub enum PatternBindingOwner {
    MatchArm { expr: HirExprId },
    Handler { expr: HirExprId },
    For { stmt: HirStmtId },
}

#[derive(
    Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub enum TopLevelLetClassification {
    Unknown,
    Const,
    Handler,
    ResourceHandle(ResourceKind),
    Invalid,
}

#[derive(
    Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub enum ResourceKind {
    MemoryRegion,
    ExternalTool,
    Other,
}

#[derive(
    Clone, Debug, PartialEq, Eq, etas_core::RetainedSize, serde::Serialize, serde::Deserialize,
)]
pub enum SyntheticSymbolReason {
    ConstructorTypeParameter,
    ImportAlias,
    QualifiedEffectAction,
    ExternalEffectAction,
    Recovery,
}
