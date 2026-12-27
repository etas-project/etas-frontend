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
    // Parse snapshots are lowered again, so they must preserve this bit.
    pub member: bool,
    pub segments: Vec<Name>,
    pub span: Span,
}
