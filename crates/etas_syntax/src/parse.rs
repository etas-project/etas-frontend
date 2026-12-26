use etas_core::RetainedSize;
use serde::{Deserialize, Serialize};

use crate::{Diagnostic, TokenStream};

#[derive(Clone, Debug, RetainedSize, Serialize, Deserialize)]
pub struct Parse<T> {
    pub value: T,
    pub diagnostics: Vec<Diagnostic>,
    pub tokens: TokenStream,
}
