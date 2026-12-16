use crate::{Span, ast::expr::Expr, ast::name::Path};

#[derive(Clone, Debug, PartialEq, etas_core::RetainedSize, etas_syntax_derive::SpanNodes)]
pub enum TypeExpr {
    Existential {
        bounds: Vec<super::TypeParamBound>,
        span: Span,
    },
    Handler(HandlerType),
    Arrow {
        effect: Option<EffectRow>,
        input: Box<TypeExpr>,
        output: Box<TypeExpr>,
        span: Span,
    },
    Primitive {
        kind: PrimitiveType,
        span: Span,
    },
    Path {
        path: Path,
        args: Vec<TypeExpr>,
        span: Span,
    },
    Record(RecordType),
    Array {
        element: Box<TypeExpr>,
        span: Span,
    },
    Tuple {
        elems: Vec<TypeExpr>,
        span: Span,
    },
    Refined {
        base: Box<TypeExpr>,
        predicate: Box<Expr>,
        span: Span,
    },
    Error(Span),
}

impl TypeExpr {
    pub fn span(&self) -> Span {
        match self {
            Self::Handler(handler) => handler.span,
            Self::Arrow { span, .. }
            | Self::Existential { span, .. }
            | Self::Primitive { span, .. }
            | Self::Path { span, .. }
            | Self::Array { span, .. }
            | Self::Tuple { span, .. }
            | Self::Refined { span, .. }
            | Self::Error(span) => *span,
            Self::Record(record) => record.span,
        }
    }
}

#[derive(Clone, Debug, PartialEq, etas_core::RetainedSize, etas_syntax_derive::SpanNodes)]
pub enum GenericArg {
    Type(TypeExpr),
    EffectRow(EffectRow),
    Wildcard { span: Span },
}

impl GenericArg {
    pub fn span(&self) -> Span {
        match self {
            Self::Type(ty) => ty.span(),
            Self::EffectRow(row) => row.span,
            Self::Wildcard { span } => *span,
        }
    }
}

#[derive(Clone, Debug, PartialEq, etas_core::RetainedSize, etas_syntax_derive::SpanNodes)]
pub struct HandlerType {
    pub handled: EffectRow,
    pub produced: HandlerProducedEffects,
    pub result: Option<Box<TypeExpr>>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, etas_core::RetainedSize, etas_syntax_derive::SpanNodes)]
pub enum HandlerProducedEffects {
    Infer,
    Explicit(EffectRow),
}

#[derive(
    Clone,
    Copy,
    Debug,
    PartialEq,
    Eq,
    etas_core::RetainedSize,
    etas_syntax_derive::SpanNodes,
    serde::Serialize,
    serde::Deserialize,
)]
pub enum PrimitiveType {
    Bool,
    I8,
    I16,
    I32,
    I64,
    I128,
    Isize,
    U8,
    U16,
    U32,
    U64,
    U128,
    Usize,
    F32,
    F64,
    Char,
    String,
    Bytes,
    Unit,
    Never,
}

impl PrimitiveType {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Bool => "bool",
            Self::I8 => "i8",
            Self::I16 => "i16",
            Self::I32 => "i32",
            Self::I64 => "i64",
            Self::I128 => "i128",
            Self::Isize => "isize",
            Self::U8 => "u8",
            Self::U16 => "u16",
            Self::U32 => "u32",
            Self::U64 => "u64",
            Self::U128 => "u128",
            Self::Usize => "usize",
            Self::F32 => "f32",
            Self::F64 => "f64",
            Self::Char => "char",
            Self::String => "string",
            Self::Bytes => "bytes",
            Self::Unit => "unit",
            Self::Never => "never",
        }
    }

    pub fn from_name(name: &str) -> Option<Self> {
        Some(match name {
            "bool" => Self::Bool,
            "i8" => Self::I8,
            "i16" => Self::I16,
            "i32" => Self::I32,
            "i64" => Self::I64,
            "i128" => Self::I128,
            "isize" => Self::Isize,
            "u8" => Self::U8,
            "u16" => Self::U16,
            "u32" => Self::U32,
            "u64" => Self::U64,
            "u128" => Self::U128,
            "usize" => Self::Usize,
            "f32" => Self::F32,
            "f64" => Self::F64,
            "char" => Self::Char,
            "string" => Self::String,
            "bytes" => Self::Bytes,
            "unit" => Self::Unit,
            "never" => Self::Never,
            _ => return None,
        })
    }
}

#[derive(Clone, Debug, PartialEq, etas_core::RetainedSize, etas_syntax_derive::SpanNodes)]
pub struct RecordType {
    pub fields: Vec<FieldDecl>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, etas_core::RetainedSize, etas_syntax_derive::SpanNodes)]
pub struct FieldDecl {
    pub annotations: Vec<super::Annotation>,
    pub visibility: Option<Visibility>,
    pub name: crate::ast::Name,
    pub ty: TypeExpr,
    pub span: Span,
}

#[derive(
    Clone,
    Copy,
    Debug,
    PartialEq,
    Eq,
    etas_core::RetainedSize,
    etas_syntax_derive::SpanNodes,
    serde::Serialize,
    serde::Deserialize,
)]
pub enum Visibility {
    Private,
    Public,
}

#[derive(Clone, Debug, PartialEq, etas_core::RetainedSize, etas_syntax_derive::SpanNodes)]
pub struct EffectRow {
    pub effects: Vec<EffectRef>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, etas_core::RetainedSize, etas_syntax_derive::SpanNodes)]
pub struct EffectRef {
    /// An empty path marks an omitted action owner in a perform or handler arm.
    /// Its span points at the action name until name resolution supplies the owner.
    pub path: Path,
    pub args: Vec<EffectArg>,
    pub span: Span,
}

impl EffectRef {
    /// Canonical action head for constructor injection and typed handler arms.
    pub fn typed_injection(ty: TypeExpr, span: Span) -> (Self, super::Name) {
        let name = |text: &str| super::Name {
            text: text.into(),
            span,
        };
        let effect = Self {
            path: Path {
                member: false,
                segments: ["std", "effects", "Inject"].into_iter().map(name).collect(),
                span,
            },
            args: vec![EffectArg::Type(ty)],
            span,
        };
        (effect, name("get"))
    }
}

#[derive(Clone, Debug, PartialEq, etas_core::RetainedSize, etas_syntax_derive::SpanNodes)]
pub enum EffectArg {
    Type(TypeExpr),
    Path(Path),
    PatternBinding {
        name: super::Name,
        bounds: Vec<super::TypeParamBound>,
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

impl EffectArg {
    pub fn span(&self) -> Span {
        match self {
            Self::Type(ty) => ty.span(),
            Self::Path(path) => path.span,
            Self::PatternBinding { span, .. }
            | Self::Wildcard { span }
            | Self::String { span, .. }
            | Self::Int { span, .. } => *span,
        }
    }
}
