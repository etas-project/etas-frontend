pub use crate::arena::Arena;

etas_core::id_type!(HirModuleId);
etas_core::id_type!(HirItemId);
mod relocation;
pub use relocation::{HirExprId, RevisionRelocation, deserialize_revision_span};
etas_core::id_type!(HirHandlerArmId);
etas_core::id_type!(HirStmtId);
etas_core::id_type!(HirPatId);
etas_core::id_type!(HirTypeId);
etas_core::id_type!(HirBlockId);
etas_core::id_type!(ScopeId);
etas_core::id_type!(SymbolId);
