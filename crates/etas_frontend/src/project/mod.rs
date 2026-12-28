pub(crate) mod callable_application;
mod callable_graph;
mod method_requirements;
mod storage_layout;
pub use callable_application::{
    AppliedCallableBehavior, CallableApplicationError, CallableBehaviorError,
    CheckedCallableApplication, CheckedCallableInstance,
};
pub(crate) use method_requirements::lower as lower_method_requirements;
pub use storage_layout::{StorageLayoutDescription, StorageLayoutDescriptionError};
mod checked_reachability;
mod entry_interface;
pub(crate) use callable_graph::{
    lower_callable_graph, lower_callable_graph_in_scope, lower_callable_objects,
    lower_callable_objects_in_scope, lower_callable_request_target,
    lower_callable_request_target_in_scope, lower_default_behavior, lower_parameter_binding,
};
pub(crate) use checked_reachability::trace_defers_method;
pub(crate) use entry_interface::EntryInterfaces;
mod context;
mod dependency_namespaces;
mod external_anchors;
mod standard_library;
pub use checked_reachability::{
    CheckedCallableRoot, CheckedExecutionReachability, CheckedReachabilityError,
};
pub(crate) use dependency_namespaces::DependencyModuleNamespaces;
pub(crate) use external_anchors::ExternalImportAnchorIndex;
pub(crate) use standard_library::LinkImage;
pub(crate) use standard_library::catalog;
pub(crate) mod body_index;
mod hir_bindings;
mod import_graph;
mod incremental;
pub(crate) mod instantiation;
mod loader;
mod module_catalog;
mod module_index;
mod reachability;
mod resolution_facts;
mod runtime_source;
mod source;
mod unit_tree;

pub use context::ProjectContext;
pub(crate) use context::{ANALYZED_BODY_UNIT_FILTER, ProjectHirLoweringState};
pub use hir_bindings::{HirBodyBindings, HirExternalImportMember, HirItemBindings};
pub use import_graph::{ImportEdge, ImportGraph, ModuleTopoOrder};
pub use incremental::AffectedModuleSet;
pub use loader::{
    FsSourceLoader, LoadedProjectInput, ProjectSourceLoadOptions, ProjectSourceLoadScope,
    ProjectSourceLoader, SourceLoader,
};
pub use module_catalog::{
    ModuleCatalog, ModuleExport, ModuleExportTable, ModuleExportTarget, ModuleKey,
    ModuleNamespaceNode, ModuleNamespaceTree, ModuleOrigin as CatalogModuleOrigin,
    ModuleOriginKind as CatalogModuleOriginKind, ModuleRecord,
};
pub use module_index::{
    AstBodyRef, AstImportRef, AstItemKind, AstItemRef, ExportTable, ExportedItem, ModuleIndex,
    ModuleInfo, ModuleOrigin, ModulePart, ReExport,
};
pub use reachability::ReachabilityFacts;
pub use resolution_facts::{
    HirExprPathResolution, HirPathResolution, ImportTarget, ResolvedImport, ResolvedImports,
    ResolvedModulePath, ResolvedModuleTarget, ResolvedPaths, ResolvedWildcardImport,
};
pub use runtime_source::{
    RuntimeSourceReason, RuntimeSourceReasonKind, RuntimeSourceRequirement,
    RuntimeSourceRequirements,
};
pub(crate) use source::source_root_for_project_input;
pub use source::{
    HirOutput, ParseOutput, ParsedSource, SourceBundle, SourceFile, SourceInput, SourceKind,
    SourceSet,
};
pub use unit_tree::{UnitKind, UnitNode, UnitTarget, UnitTree};

mod semantic_dependencies;
pub use semantic_dependencies::{CheckedSemanticDependencies, SemanticDependency};
mod execution_lowering;
pub use execution_lowering::{
    CheckedApplicationStats, CheckedCompilation, CheckedCompilationSession,
    CheckedExecutionBindings, ExecutionLoweringInputs,
};
