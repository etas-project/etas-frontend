pub mod alias;
pub use etas_hir::closures;
pub mod context;
pub mod interprocedural;
pub mod intraprocedural;
pub mod static_string;
pub mod unit;

pub use context::HirAnalysisContext;
