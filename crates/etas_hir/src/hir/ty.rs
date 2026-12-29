use etas_core::Span;
use etas_syntax::ast;

use crate::{Arena, HirExprId, HirTypeId, ResolvedPath, SymbolId};

pub type HirTypeArena = Arena<HirTypeId, HirType>;
pub use ast::PrimitiveType as HirPrimitiveType;

#[derive(Clone, Debug, etas_core::RetainedSize, serde::Serialize, serde::Deserialize)]
pub enum HirType {
    /// Checked definition-owned type template from an imported constructor.
    Metadata {
        ty: Box<etas_package_metadata::Type>,
        parameters: Vec<SymbolId>,
        span: Span,
    },
    Existential {
        bounds: Vec<HirTypeParamBound>,
        span: Span,
    },
    Handler {
        handled: HirEffectRow,
        produced: HirHandlerProducedEffects,
        result: Option<HirTypeId>,
        span: Span,
    },
    Arrow {
        effect: Option<HirEffectRow>,
        input: HirTypeId,
        output: HirTypeId,
        span: Span,
    },
    Primitive {
        kind: HirPrimitiveType,
        span: Span,
    },
    Path {
        path: ResolvedPath,
        args: Vec<HirTypeId>,
        span: Span,
    },
    Record {
        fields: Vec<HirFieldDecl>,
        span: Span,
    },
    Array {
        element: HirTypeId,
        span: Span,
    },
    Tuple {
        elems: Vec<HirTypeId>,
        span: Span,
    },
    Refined {
        base: HirTypeId,
        predicate: HirExprId,
        span: Span,
    },
    Error {
        span: Span,
    },
}

impl HirType {
    pub fn span(&self) -> Span {
        match self {
            Self::Metadata { span, .. }
            | Self::Arrow { span, .. }
            | Self::Existential { span, .. }
            | Self::Handler { span, .. }
            | Self::Primitive { span, .. }
            | Self::Path { span, .. }
            | Self::Record { span, .. }
            | Self::Array { span, .. }
            | Self::Tuple { span, .. }
            | Self::Refined { span, .. }
            | Self::Error { span } => *span,
        }
    }
}

#[derive(Clone, Debug, etas_core::RetainedSize, serde::Serialize, serde::Deserialize)]
pub struct HirFieldDecl {
    pub default_bool: Option<bool>,
    pub annotations: Vec<crate::HirAnnotation>,
    pub symbol: SymbolId,
    pub ty: HirTypeId,
    pub visibility: ast::Visibility,
    pub span: Span,
}

impl HirFieldDecl {
    pub fn is_public(&self) -> bool {
        self.visibility == ast::Visibility::Public
    }
}

#[derive(
    Clone, Debug, PartialEq, Eq, etas_core::RetainedSize, serde::Serialize, serde::Deserialize,
)]
pub struct HirTypeParamBound {
    pub path: ResolvedPath,
    pub args: Vec<HirTypeId>,
    pub span: Span,
}

#[derive(Clone, Debug, etas_core::RetainedSize, serde::Serialize, serde::Deserialize)]
pub struct HirEffectRow {
    pub effects: Vec<HirEffectRef>,
    pub tail: Option<Box<ResolvedPath>>,
    pub span: Span,
}

#[derive(Clone, Debug, etas_core::RetainedSize, serde::Serialize, serde::Deserialize)]
pub enum HirGenericArg {
    Type(HirTypeId),
    EffectRow(Box<HirEffectRow>),
    Wildcard { span: Span },
}

#[derive(
    Clone, Debug, PartialEq, Eq, etas_core::RetainedSize, serde::Serialize, serde::Deserialize,
)]
pub struct HirEffectRef {
    pub path: ResolvedPath,
    pub args: Vec<HirEffectArg>,
    pub span: Span,
}

#[derive(
    Clone, Debug, PartialEq, Eq, etas_core::RetainedSize, serde::Serialize, serde::Deserialize,
)]
pub enum HirEffectArg {
    Type(HirTypeId),
    Path(ResolvedPath),
    PatternBinding {
        name: String,
        bounds: Vec<HirTypeParamBound>,
        span: Span,
    },
    Wildcard {
        span: Span,
    },
    String {
        value: String,
        span: Span,
    },
    Int {
        text: String,
        span: Span,
    },
}

#[derive(Clone, Debug, etas_core::RetainedSize, serde::Serialize, serde::Deserialize)]
pub enum HirHandlerProducedEffects {
    Infer,
    Explicit(Box<HirEffectRow>),
}
