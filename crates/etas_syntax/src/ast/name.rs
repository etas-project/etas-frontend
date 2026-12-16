use crate::Span;

#[derive(
    Clone,
    Debug,
    PartialEq,
    Eq,
    etas_core::RetainedSize,
    etas_syntax_derive::SpanNodes,
    serde::Serialize,
    serde::Deserialize,
)]
pub struct Name {
    pub text: String,
    pub span: Span,
}

#[derive(
    Clone,
    Debug,
    PartialEq,
    Eq,
    etas_core::RetainedSize,
    etas_syntax_derive::SpanNodes,
    serde::Serialize,
    serde::Deserialize,
)]
pub struct Path {
    /// The final segment was selected with a double colon.
    // Only meaningful during lowering. The HIR wire format keeps the
    // resolved declaration identity and the original source spans.
    #[serde(skip)]
    pub member: bool,
    pub segments: Vec<Name>,
    pub span: Span,
}
