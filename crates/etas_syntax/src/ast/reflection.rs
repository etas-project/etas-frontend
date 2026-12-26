use etas_core::RetainedSize;
use etas_syntax_derive::SpanNodes;
use serde::{Deserialize, Serialize};

use crate::Span;

use super::{Name, Path, TypeExpr};

#[derive(Clone, Debug, PartialEq, RetainedSize, SpanNodes, Serialize, Deserialize)]
pub struct ReflectExpr {
    pub target: ReflectTarget,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, RetainedSize, SpanNodes, Serialize, Deserialize)]
pub enum ReflectTarget {
    Path(Path),
    SpecMethod {
        receiver: Path,
        spec: Path,
        spec_args: Vec<TypeExpr>,
        method: Name,
    },
}
