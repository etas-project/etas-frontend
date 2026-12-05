mod arena;
mod constructor_injection;
pub mod db;
pub mod diagnostic;
pub mod dump;
pub mod hir;
pub mod ids;
mod image;
pub mod lower;
pub mod resolve;
pub mod scope;
mod serde_ordered;
pub mod source_map;
pub mod symbol;
mod type_stage;
pub mod view;

pub use db::HirDb;
pub use diagnostic::HirDiagnostics;
pub use dump::{HirDumpOptions, dump_hir};
pub use hir::*;
pub use ids::*;
pub use image::{HirImageMode, with_hir_image_mode};
pub use lower::{
    HirProjectLowering, HirProjectModule, HirProjectNamespace, HirSourcePreludeBinding,
    HirSourcePreludeTarget, lower_program, lower_project, lower_source,
};
pub use resolve::*;
pub use scope::*;
pub use source_map::*;
pub use symbol::*;
pub use view::*;
