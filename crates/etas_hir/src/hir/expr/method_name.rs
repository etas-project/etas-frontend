//! A checked method call needs its spelling for diagnostics and suspension.
//! Its executable target lives in the dispatch table.
use crate::HirText;
use std::{fmt, ops::Deref, sync::Arc};

#[derive(
    Debug, Clone, PartialEq, Eq, etas_core::RetainedSize, serde::Serialize, serde::Deserialize,
)]
#[serde(transparent)]
pub struct HirMethodName(Arc<HirText>);

impl From<&str> for HirMethodName {
    fn from(name: &str) -> Self {
        Self(Arc::new(name.into()))
    }
}
impl From<String> for HirMethodName {
    fn from(name: String) -> Self {
        Self(Arc::new(name.into()))
    }
}
impl Deref for HirMethodName {
    type Target = HirText;
    fn deref(&self) -> &HirText {
        &self.0
    }
}
impl PartialEq<str> for HirMethodName {
    fn eq(&self, other: &str) -> bool {
        self.as_str() == other
    }
}
impl fmt::Display for HirMethodName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}
