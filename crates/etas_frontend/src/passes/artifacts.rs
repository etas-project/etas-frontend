use etas_utils::{ArtifactKey, ArtifactRef, ArtifactSet, UnitKindKey};

pub(crate) const SOURCE_SET: ArtifactKey = ArtifactKey::new("frontend", "source_set");
pub(crate) const PARSED_SOURCE_SET: ArtifactKey = ArtifactKey::new("frontend", "parsed_source_set");
pub(crate) const ADMITTED_STD_LIBRARY_SOURCES: ArtifactKey =
    ArtifactKey::new("frontend", "admitted_std_library_sources");
pub(crate) const CHECKED_STD_LIBRARY_IMPLEMENTATIONS: ArtifactKey =
    ArtifactKey::new("frontend", "checked_std_library_implementations");
pub(crate) const MODULE_INDEX: ArtifactKey = ArtifactKey::new("frontend", "module_index");
pub(crate) const MODULE_CATALOG: ArtifactKey = ArtifactKey::new("frontend", "module_catalog");
pub(crate) const UNIT_TREE: ArtifactKey = ArtifactKey::new("frontend", "unit_tree");
pub(crate) const IMPORT_GRAPH: ArtifactKey = ArtifactKey::new("frontend", "import_graph");
pub(crate) const MODULE_TOPO_ORDER: ArtifactKey = ArtifactKey::new("frontend", "module_topo_order");
pub(crate) const AFFECTED_MODULE_SET: ArtifactKey =
    ArtifactKey::new("frontend", "affected_module_set");
pub(crate) const COMPACT_SOURCE_DECLARATIONS: ArtifactKey =
    ArtifactKey::new("frontend", "compact_source_declarations");
pub(crate) const PENDING_MODULE_SYNTAX: ArtifactKey =
    ArtifactKey::new("frontend", "pending_module_syntax");
pub(crate) const PREDECLARED_PROJECT_SYMBOLS: ArtifactKey =
    ArtifactKey::new("frontend", "predeclared_project_symbols");
pub(crate) const NORMALIZED_MODULE_IMPORTS: ArtifactKey =
    ArtifactKey::new("frontend", "normalized_module_imports");
pub(crate) const LOWERED_MODULE_ITEMS: ArtifactKey =
    ArtifactKey::new("frontend", "lowered_module_items");
pub(crate) const HIR_OUTPUT: ArtifactKey = ArtifactKey::new("frontend", "hir");
pub(crate) const RESOLVED_IMPORTS: ArtifactKey = ArtifactKey::new("frontend", "resolved_imports");
pub(crate) const VALIDATED_EXTERNAL_ENVIRONMENT: ArtifactKey =
    ArtifactKey::new("frontend", "validated_external_environment");
pub(crate) const RESOLVED_PATHS: ArtifactKey = ArtifactKey::new("frontend", "resolved_paths");
pub(crate) const SIGNATURE_FACTS: ArtifactKey = ArtifactKey::new("frontend", "signature_facts");
pub(crate) const CALLABLE_OUTPUT_FACTS: ArtifactKey =
    ArtifactKey::new("frontend", "callable_output_facts");
pub(crate) const TYPE_ENVIRONMENT: ArtifactKey = ArtifactKey::new("frontend", "type_environment");
pub(crate) const PREPARED_EFFECT_REGISTRY: ArtifactKey =
    ArtifactKey::new("frontend", "prepared_effect_registry");
pub(crate) const BOUND_METHOD_ORIGINS: ArtifactKey =
    ArtifactKey::new("frontend", "bound_method_origins");
pub(crate) const TOP_LEVEL_LET_FACTS: ArtifactKey =
    ArtifactKey::new("frontend", "top_level_let_facts");
pub(crate) const VALIDATED_ITEM_ANNOTATIONS: ArtifactKey =
    ArtifactKey::new("frontend", "validated_item_annotations");
pub(crate) const TYPE_OUTPUT: ArtifactKey = ArtifactKey::new("frontend", "type_facts");
pub(crate) const DIRECT_APPLICATIONS: ArtifactKey =
    ArtifactKey::new("frontend", "direct_applications");
pub(crate) const CHECKED_REFLECTION_TARGETS: ArtifactKey =
    ArtifactKey::new("frontend", "checked_reflection_targets");
pub(crate) const GENERIC_EFFECT_BINDINGS: ArtifactKey =
    ArtifactKey::new("frontend", "generic_effect_bindings");
pub(crate) const HANDLER_INSTANTIATIONS: ArtifactKey =
    ArtifactKey::new("frontend", "handler_instantiations");
pub(crate) const CALLABLE_INSTANTIATIONS: ArtifactKey =
    ArtifactKey::new("frontend", "callable_instantiations");
pub(crate) const EFFECT_OUTPUT: ArtifactKey = ArtifactKey::new("frontend", "effect_facts");
pub(crate) const HIR_OPTIMIZATION_LEGALITY: ArtifactKey =
    ArtifactKey::new("frontend", "hir_optimization_legality");
pub(crate) const CONCURRENCY_FACTS: ArtifactKey = ArtifactKey::new("frontend", "concurrency_facts");
pub(crate) const CPU_PARALLEL_ELIGIBILITY: ArtifactKey =
    ArtifactKey::new("frontend", "cpu_parallel_eligibility");
pub(crate) const VERIFIED_RESIDUAL_PLANS: ArtifactKey =
    ArtifactKey::new("frontend", "verified_residual_plans");
pub(crate) const RESIDUAL_BACKEND_SUPPORT: ArtifactKey =
    ArtifactKey::new("frontend", "residual_backend_support");
pub(crate) const INTERPRETER_SUPPORT: ArtifactKey =
    ArtifactKey::new("frontend", "interpreter_support");
pub(crate) const PROJECT_ENTRY: ArtifactKey = ArtifactKey::new("frontend", "project_entry");
pub(crate) const PROJECT_ANALYSIS_ROOTS: ArtifactKey =
    ArtifactKey::new("frontend", "project_analysis_roots");
pub(crate) const REACHABILITY_FACTS: ArtifactKey =
    ArtifactKey::new("frontend", "reachability_facts");
pub(crate) const ANALYSIS_REACHABILITY_FACTS: ArtifactKey =
    ArtifactKey::new("frontend", "analysis_reachability_facts");
pub(crate) const RUNTIME_SOURCE_REQUIREMENTS: ArtifactKey =
    ArtifactKey::new("frontend", "runtime_source_requirements");
pub(crate) const CHECKED_PROJECT: ArtifactKey = ArtifactKey::new("frontend", "checked_project");
pub(crate) const DEFINITION_SOURCES: ArtifactKey =
    ArtifactKey::new("frontend", "definition_sources");
pub(crate) const DIAGNOSTICS: ArtifactKey = ArtifactKey::new("frontend", "diagnostics");

pub(crate) fn global_with_diagnostics<const N: usize>(keys: [ArtifactKey; N]) -> ArtifactSet {
    let mut artifacts = ArtifactSet::from(keys);
    artifacts.insert(DIAGNOSTICS);
    artifacts
}

pub(crate) fn unit_kind_with_diagnostics(key: ArtifactKey, unit_kind: UnitKindKey) -> ArtifactSet {
    ArtifactSet::from_iter([
        ArtifactRef::unit_kind(key, unit_kind),
        ArtifactRef::unit_kind(DIAGNOSTICS, unit_kind),
    ])
}
pub(crate) const CHECKED_KERNELS: ArtifactKey = ArtifactKey::new("frontend", "checked_kernels");
