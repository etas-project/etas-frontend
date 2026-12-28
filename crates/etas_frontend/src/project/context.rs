use std::{
    collections::{HashMap, HashSet},
    sync::Arc,
};

use crate::SharedEffectOutput;
use etas_cache::{ArtifactKey as CacheArtifactKey, ProjectRevision};
use etas_core::{Diagnostic, SourceId};
use etas_effects::EffectPipelineArtifacts;
use etas_types::TypeOutput;
use etas_utils::{UnitFilterKey, UnitKey, UnitKindKey, UnitOrder, UnitProvider, UnitSelector};

use crate::artifact::FrontendArtifactManifest;
use crate::incremental::BodyArtifactReuseInput;
use crate::incremental::CheckScope;
use crate::output::TopLevelLetFacts;
use crate::passes::artifacts::{EFFECT_OUTPUT, TYPE_OUTPUT};
use crate::{
    AffectedModuleSet, BLOCK_UNIT_KIND, BODY_UNIT_KIND, CheckedProject, EXPRESSION_UNIT_KIND,
    HirBodyBindings, HirItemBindings, HirOutput, ITEM_UNIT_KIND, MODULE_PART_UNIT_KIND,
    MODULE_UNIT_KIND, ModuleCatalog, ModuleIndex, ModulePartId, ModuleTopoOrder, PROJECT_UNIT_KIND,
    ProjectEntryFact, ProjectInput, ReachabilityFacts, ResolvedImports, ResolvedPaths,
    RuntimeSourceRequirements, SOURCE_FILE_UNIT_KIND, SourceFile, SourceSet, UnitId, UnitKind,
    UnitNode, UnitTarget, UnitTree, ValidatedExternalEnvironment,
};

pub const ANALYZED_BODY_UNIT_FILTER: UnitFilterKey =
    UnitFilterKey::new("frontend", "analyzed_body");

/// One-shot checks commit bodies as they are consumed. Retain only
/// diagnostics that may need sorting after a later discovery round.
#[derive(Default)]
pub(crate) struct TypeBodyStream {
    pub(crate) active: Option<etas_types::BodyCommit>,
    pub(crate) diagnostics: std::collections::BTreeMap<UnitId, Vec<Diagnostic>>,
    pub(crate) reused_cursor: Option<usize>,
    pub(crate) committed: usize,
    pub(crate) prefix: usize,
    pub(crate) last: Option<UnitId>,
}

pub struct ProjectContext {
    pub(crate) reflection_targets: Option<Arc<crate::code::reflection::CheckedReflectionTargets>>,
    pub(crate) native_instantiations: Option<Arc<super::instantiation::NativeInstantiationPlan>>,
    pub(crate) candidate: Option<crate::code::pipeline::CandidatePipelineContext>,
    pub input: ProjectInput,
    pub std_registry: Arc<etas_std::StdRegistry>,
    pub standard_library: Option<Arc<crate::StandardLibrary>>,
    pub(crate) standard_library_interface: Option<Arc<crate::StandardLibraryInterface>>,
    pub(crate) standard_requirements: Option<crate::standard_requirements::PreparedRequirements>,
    pub(crate) standard_method_loader: Option<Arc<crate::session::StandardMethodLoader>>,
    pub(crate) deferred_standard_library: Option<Arc<crate::session::StandardLibraryLoader>>,
    pub incremental: bool,
    pub check_scope: CheckScope,
    pub(crate) collect_body_artifacts: bool,
    pub(crate) for_fir: bool,
    pub(crate) body_counts: crate::BodyCheckCounts,
    pub(crate) effect_revision: Option<Arc<crate::session::effect_revision::Session>>,
    pub(crate) fir_cache: Option<crate::session::fir_cache::EntryCache>,
    pub project_wide_change: bool,
    pub(crate) pipeline_plan_change: bool,
    pub changed_sources: Vec<SourceId>,
    pub(crate) body_artifact_reuse: BodyArtifactReuseInput,
    pub(crate) parsed_source_reuse: HashMap<SourceId, crate::ParsedSource>,
    pub(crate) reused_cache_artifacts: Vec<CacheArtifactKey>,
    pub sources: Option<std::sync::Arc<SourceSet>>,
    pub parsed_sources: Vec<crate::ParsedSource>,
    pub(crate) fir_source_declarations: Option<Vec<crate::code::identity::SourceDeclaration>>,
    pub reused_parsed_sources: usize,
    pub(crate) admitted_std_library_sources:
        Option<Arc<crate::passes::AdmittedStandardLibrarySources>>,
    pub(crate) checked_std_library_implementations:
        Option<Arc<crate::passes::CheckedStandardLibraryImplementations>>,
    pub modules: Option<std::sync::Arc<ModuleIndex>>,
    pub module_catalog: Option<ModuleCatalog>,
    pub units: Option<std::sync::Arc<UnitTree>>,
    pub import_graph: Option<Arc<crate::ImportGraph>>,
    pub module_topo_order: Option<ModuleTopoOrder>,
    pub affected_modules: Option<AffectedModuleSet>,
    pub resolved_imports: Option<std::sync::Arc<ResolvedImports>>,
    pub(crate) validated_external_environment: Option<Arc<ValidatedExternalEnvironment>>,
    pub(crate) definition_sources: Option<Arc<crate::code::definition::DefinitionSources>>,
    pub resolved_paths: Option<std::sync::Arc<ResolvedPaths>>,
    pub hir_item_bindings: Option<HirItemBindings>,
    pub hir_body_bindings: Option<HirBodyBindings>,
    pub(crate) body_index: Option<super::body_index::BodyIndex>,
    pub hir: Option<HirOutput>,
    pub(crate) signature_types: Option<TypeOutput>,
    pub(crate) type_environment: Option<etas_types::SignatureEnvironment>,
    pub(crate) prepared_effect_registry: Option<etas_effects::PreparedEffectRegistry>,
    pub(crate) library_effect_analysis: Option<crate::library_hir::LibraryEffectAnalysisMode>,
    pub top_level_lets: Option<TopLevelLetFacts>,
    pub(crate) type_stream: TypeBodyStream,
    pub(crate) type_body_outputs: HashMap<UnitId, Arc<etas_types::BodyTypeOutput>>,
    pub(crate) effect_body_outputs: HashMap<UnitId, Arc<etas_effects::BodyEffectOutput>>,
    pub(crate) effect_pipeline_artifacts: Option<Arc<EffectPipelineArtifacts>>,
    /// Residual plans verified against this run's trace analysis.
    pub(crate) residual_plans: Option<Arc<etas_effects::residual::VerifiedResidualPlans>>,
    /// Selected-target support for every verified plan.
    pub(crate) residual_support: Option<Arc<crate::passes::execution::ResidualBackendSupportFacts>>,
    /// Identity index of the same run's canonical residual projections.
    pub(crate) residual_identities: Option<Arc<crate::code::identity::DefinitionIdentityIndex>>,
    pub types: Option<TypeOutput>,
    pub effects: Option<SharedEffectOutput>,
    pub concurrency: Option<Arc<crate::ConcurrencyFacts>>,
    pub(crate) cpu_parallel: Option<Arc<crate::CpuParallelEligibilityFacts>>,
    pub entry: Option<ProjectEntryFact>,
    pub(crate) analysis_roots: Vec<etas_hir::HirItemId>,
    pub reachability: Option<ReachabilityFacts>,
    pub runtime_source_requirements: Option<RuntimeSourceRequirements>,
    pub checked: Option<CheckedProject>,
    pub diagnostics: Vec<Diagnostic>,
    pub(crate) hir_lowering: Option<ProjectHirLoweringState>,
    pub(crate) optimization_legality: Option<crate::AgentEffectLegalityFacts>,
    pub kernels: std::sync::Arc<crate::kernels::ArithmeticPrograms>,
    pub(crate) optimization_report: crate::HirOptimizationReport,
}

impl ProjectContext {
    pub(crate) fn standard_library_interface(&self) -> Option<&crate::StandardLibraryInterface> {
        self.standard_library_interface.as_deref().or_else(|| {
            self.standard_library
                .as_ref()
                .map(|library| library.interface.as_ref())
        })
    }

    pub(crate) fn load_standard_method_behaviors(&mut self) -> Result<(), String> {
        let Some(load) = &self.standard_method_loader else {
            return Ok(());
        };
        let types = self
            .types
            .as_ref()
            .ok_or("method behavior loading requires checked types")?;
        let hir = &self.hir.as_ref().expect("checked HIR").hir;
        let facts = crate::standard_requirements::PreparedRequirements::new(
            hir,
            types,
            &self.std_registry,
            self.reachability.as_ref().expect("analysis reachability"),
        );
        let behaviors = load(Some((hir, types, &facts.facts)))?;
        self.standard_requirements = Some(facts);
        // The type checker is finished with the unfiltered environment.
        // Reuse it when uniquely owned, leaving session snapshots untouched.
        let current = self
            .validated_external_environment
            .take()
            .expect("validated external environment");
        let mut environment = Arc::unwrap_or_clone(current).into_environment();
        let library = self
            .standard_library_interface()
            .expect("installed standard interface");
        let package = environment
            .external_packages
            .iter()
            .find(|package| package.import_root == library.package.import_root)
            .expect("installed package")
            .id;
        let metadata = environment
            .external_public_metadata
            .iter_mut()
            .find(|metadata| metadata.package == package)
            .expect("installed metadata");
        metadata.methods = behaviors.methods;
        metadata.effect_summaries = library.metadata.effect_summaries.clone();
        metadata.effect_summaries.extend(behaviors.summaries);
        // Name and overload discovery already used the complete prepared
        // signatures. Effect analysis consumes the loaded semantic closure.
        let mut paths = HashSet::new();
        let mut definitions = HashSet::new();
        for summary in &metadata.effect_summaries {
            paths.insert(&summary.item);
            definitions.extend(summary.definition.as_ref());
        }
        metadata.flows.retain(|flow| {
            paths.contains(&flow.path)
                || flow
                    .definition
                    .as_ref()
                    .is_some_and(|identity| definitions.contains(identity))
        });
        self.validated_external_environment = Some(Arc::new(
            ValidatedExternalEnvironment::with_library(environment, Some(library)),
        ));
        Ok(())
    }

    #[cfg(test)]
    pub fn new(input: ProjectInput) -> Self {
        Self::new_with_std_registry(input, Arc::new(etas_std::standard_registry()))
    }

    pub(crate) fn new_with_std_registry(
        input: ProjectInput,
        std_registry: Arc<etas_std::StdRegistry>,
    ) -> Self {
        let std_registry =
            if input.options.standard_library_mode == crate::StandardLibraryMode::SourceBootstrap {
                Arc::new(std_registry.native_bootstrap())
            } else {
                std_registry
            };
        let optimization_report =
            crate::HirOptimizationReport::new(input.options.optimization_level);
        Self {
            reflection_targets: None,
            native_instantiations: None,
            candidate: None,
            input,
            std_registry,
            standard_library: None,
            standard_library_interface: None,
            standard_requirements: None,
            standard_method_loader: None,
            deferred_standard_library: None,
            incremental: false,
            check_scope: CheckScope::FullProject,
            collect_body_artifacts: true,
            for_fir: false,
            body_counts: Default::default(),
            effect_revision: None,
            fir_cache: None,
            project_wide_change: false,
            pipeline_plan_change: false,
            changed_sources: Vec::new(),
            body_artifact_reuse: BodyArtifactReuseInput::default(),
            parsed_source_reuse: HashMap::new(),
            reused_cache_artifacts: Vec::new(),
            sources: None,
            parsed_sources: Vec::new(),
            fir_source_declarations: None,
            reused_parsed_sources: 0,
            admitted_std_library_sources: None,
            checked_std_library_implementations: None,
            modules: None,
            module_catalog: None,
            units: None,
            import_graph: None,
            module_topo_order: None,
            affected_modules: None,
            resolved_imports: None,
            validated_external_environment: None,
            definition_sources: None,
            resolved_paths: None,
            hir_item_bindings: None,
            hir_body_bindings: None,
            body_index: None,
            hir: None,
            signature_types: None,
            type_environment: None,
            prepared_effect_registry: None,
            library_effect_analysis: None,
            top_level_lets: None,
            type_stream: Default::default(),
            type_body_outputs: HashMap::new(),
            effect_body_outputs: HashMap::new(),
            effect_pipeline_artifacts: None,
            residual_plans: None,
            residual_support: None,
            residual_identities: None,
            types: None,
            effects: None,
            concurrency: None,
            cpu_parallel: None,
            entry: None,
            analysis_roots: Vec::new(),
            reachability: None,
            runtime_source_requirements: None,
            checked: None,
            diagnostics: Vec::new(),
            hir_lowering: None,
            optimization_legality: None,
            kernels: Default::default(),
            optimization_report,
        }
    }

    #[cfg(test)]
    pub fn new_incremental(
        input: ProjectInput,
        changed_sources: Vec<SourceId>,
        project_wide_change: bool,
    ) -> Self {
        let mut context = Self::new(input);
        context.incremental = true;
        context.project_wide_change = project_wide_change;
        context.changed_sources = changed_sources;
        context
    }

    #[cfg(test)]
    pub(crate) fn new_incremental_with_reuse(
        input: ProjectInput,
        changed_sources: Vec<SourceId>,
        project_wide_change: bool,
        body_artifact_reuse: BodyArtifactReuseInput,
        parsed_source_reuse: HashMap<SourceId, crate::ParsedSource>,
    ) -> Self {
        let mut context = Self::new_incremental(input, changed_sources, project_wide_change);
        context.body_artifact_reuse = body_artifact_reuse;
        context.parsed_source_reuse = parsed_source_reuse;
        context
    }

    pub(crate) fn new_incremental_with_reuse_and_std_registry(
        input: ProjectInput,
        changed_sources: Vec<SourceId>,
        project_wide_change: bool,
        body_artifact_reuse: BodyArtifactReuseInput,
        parsed_source_reuse: HashMap<SourceId, crate::ParsedSource>,
        std_registry: Arc<etas_std::StdRegistry>,
    ) -> Self {
        let mut context = Self::new_with_std_registry(input, std_registry);
        context.incremental = true;
        context.project_wide_change = project_wide_change;
        context.changed_sources = changed_sources;
        context.body_artifact_reuse = body_artifact_reuse;
        context.parsed_source_reuse = parsed_source_reuse;
        context
    }

    pub(crate) fn with_check_scope(mut self, check_scope: CheckScope) -> Self {
        self.check_scope = check_scope;
        self
    }

    pub fn into_project_output(self) -> crate::ProjectOutput {
        crate::ProjectOutput {
            checked: self.checked,
            diagnostics: self.diagnostics,
            sources: self.sources,
            parsed_sources: self.parsed_sources,
            reused_parsed_sources: self.reused_parsed_sources,
            modules: self.modules,
            units: self.units,
            import_graph: self.import_graph,
            module_topo_order: self.module_topo_order,
            affected_modules: self.affected_modules,
            resolved_imports: self.resolved_imports,
            resolved_paths: self.resolved_paths,
            hir_item_bindings: self.hir_item_bindings,
            hir_body_bindings: self.hir_body_bindings,
            hir: self.hir,
            signature_types: self.signature_types,
            top_level_lets: self.top_level_lets,
            type_body_outputs: self.type_body_outputs,
            types: self.types,
            effect_body_outputs: self.effect_body_outputs,
            effect_pipeline_artifacts: self.effect_pipeline_artifacts,
            effects: self.effects,
            concurrency: self.concurrency,
            entry: self.entry,
            reachability: self.reachability,
            runtime_source_requirements: self.runtime_source_requirements,
        }
    }

    pub(crate) fn current_artifact_manifest(&self) -> Result<FrontendArtifactManifest, String> {
        FrontendArtifactManifest::from_input(
            ProjectRevision(0),
            &crate::artifact::ArtifactManifestInput::from(self),
        )
    }

    pub fn source_file_for_unit(&self, unit: UnitKey) -> Option<&SourceFile> {
        if unit.kind != SOURCE_FILE_UNIT_KIND {
            return None;
        }
        self.sources.as_ref().and_then(|sources| {
            sources
                .files
                .iter()
                .find(|source| source.id.0 as u64 == unit.id)
        })
    }

    fn affected_units(
        &self,
        kind: UnitKindKey,
        artifact: Option<etas_utils::ArtifactKey>,
        filter: Option<UnitFilterKey>,
        order: UnitOrder,
    ) -> Vec<UnitKey> {
        let mut units = self
            .affected_modules
            .as_ref()
            .map(|affected| {
                if kind == MODULE_UNIT_KIND {
                    affected.modules.clone()
                } else if kind == MODULE_PART_UNIT_KIND {
                    affected.module_parts.clone()
                } else if kind == ITEM_UNIT_KIND {
                    affected.items.clone()
                } else if kind == BODY_UNIT_KIND {
                    affected.bodies.clone()
                } else {
                    Vec::new()
                }
            })
            .unwrap_or_default();
        match order {
            UnitOrder::ReverseDependencyOrder => units.reverse(),
            UnitOrder::AffectedFirst | UnitOrder::DependencyOrder => {}
            _ => units.sort_by_key(|unit| unit.id),
        }
        if kind == BODY_UNIT_KIND && self.incremental {
            // An edited module can still contain many unchanged, checked bodies.
            if artifact == Some(TYPE_OUTPUT) {
                units.retain(|unit| !self.type_body_outputs.contains_key(&UnitId(unit.id as u32)));
            }
            let mut seen = units
                .iter()
                .copied()
                .collect::<std::collections::HashSet<_>>();
            for body in self.units_by_kind(UnitKind::Body, BODY_UNIT_KIND) {
                let unit = UnitId(body.id as u32);
                if self.body_artifact_missing(unit, artifact) && seen.insert(body) {
                    units.push(body);
                }
            }
            if !matches!(
                order,
                UnitOrder::ReverseDependencyOrder | UnitOrder::AffectedFirst
            ) {
                units.sort_by_key(|unit| unit.id);
            }
        }
        self.apply_unit_filter(kind, filter, units)
    }

    fn apply_unit_filter(
        &self,
        kind: UnitKindKey,
        filter: Option<UnitFilterKey>,
        units: Vec<UnitKey>,
    ) -> Vec<UnitKey> {
        match filter {
            Some(filter) if filter == ANALYZED_BODY_UNIT_FILTER => {
                if kind != BODY_UNIT_KIND {
                    panic!("entry-reachable unit filter only supports body units, got {kind:?}");
                }
                if self.check_scope != CheckScope::EntryReachable {
                    return units;
                }
                let reachability = self
                    .reachability
                    .as_ref()
                    .expect("entry-reachable unit filter requires reachability facts");
                units
                    .into_iter()
                    .filter(|unit| {
                        reachability
                            .analysis_bodies
                            .contains(&UnitId(unit.id as u32))
                    })
                    .collect()
            }
            Some(filter) => panic!("unsupported project unit filter {filter:?}"),
            None => units,
        }
    }

    fn body_artifact_missing(
        &self,
        unit: UnitId,
        artifact: Option<etas_utils::ArtifactKey>,
    ) -> bool {
        match artifact {
            Some(artifact) if artifact == TYPE_OUTPUT => {
                !self.type_body_outputs.contains_key(&unit)
            }
            Some(artifact) if artifact == EFFECT_OUTPUT => {
                !self.effect_body_outputs.contains_key(&unit)
            }
            Some(_) | None => false,
        }
    }

    fn units_by_kind(&self, kind: UnitKind, unit_kind: UnitKindKey) -> Vec<UnitKey> {
        self.units
            .as_ref()
            .map(|tree| {
                tree.nodes
                    .iter()
                    .filter_map(|(id, node)| {
                        (node.kind == kind).then_some(UnitKey::new(unit_kind, id.0 as u64))
                    })
                    .collect()
            })
            .unwrap_or_default()
    }

    fn module_parts_in_dependency_order(&self, modules: &ModuleIndex) -> Vec<UnitKey> {
        let Some(order) = self.module_topo_order.as_ref() else {
            return modules
                .parts
                .iter()
                .map(|(id, _)| UnitKey::new(MODULE_PART_UNIT_KIND, id.0 as u64))
                .collect();
        };
        order
            .modules
            .iter()
            .filter_map(|module| modules.modules.get(*module))
            .flat_map(|module| module.parts.iter())
            .map(|part| UnitKey::new(MODULE_PART_UNIT_KIND, part.0 as u64))
            .collect()
    }
}

pub(crate) struct ProjectHirLoweringState {
    pub lowering: etas_hir::HirProjectLowering,
    pub programs: HashMap<ModulePartId, Arc<etas_syntax::Parse<etas_syntax::ast::Program>>>,
    pub module_part_to_module_index: HashMap<ModulePartId, usize>,
    pub normalized_parts: std::collections::HashSet<ModulePartId>,
    pub lowered_parts: std::collections::HashSet<ModulePartId>,
    pub item_bindings: HirItemBindings,
    pub total_parts: usize,
}

impl UnitProvider for ProjectContext {
    fn units(&self, selector: &UnitSelector, order: UnitOrder) -> Vec<UnitKey> {
        if let UnitSelector::Affected(kind) = selector {
            return self.affected_units(*kind, None, None, order);
        }
        if let UnitSelector::AffectedArtifact {
            kind,
            artifact,
            filter,
        } = selector
        {
            return self.affected_units(*kind, Some(*artifact), *filter, order);
        }
        let kind = match selector {
            UnitSelector::Kind(kind) => *kind,
            UnitSelector::Affected(_) | UnitSelector::AffectedArtifact { .. } => {
                unreachable!("affected selector should be handled above")
            }
        };
        let mut units = if kind == SOURCE_FILE_UNIT_KIND {
            self.sources
                .as_ref()
                .map(|sources| {
                    sources
                        .files
                        .iter()
                        .map(|source| UnitKey::new(SOURCE_FILE_UNIT_KIND, source.id.0 as u64))
                        .collect::<Vec<_>>()
                })
                .unwrap_or_default()
        } else if kind == MODULE_PART_UNIT_KIND {
            self.modules
                .as_ref()
                .map(|modules| {
                    if order == UnitOrder::DependencyOrder {
                        self.module_parts_in_dependency_order(modules)
                    } else {
                        modules
                            .parts
                            .iter()
                            .map(|(id, _)| UnitKey::new(MODULE_PART_UNIT_KIND, id.0 as u64))
                            .collect::<Vec<_>>()
                    }
                })
                .unwrap_or_default()
        } else if kind == BODY_UNIT_KIND {
            self.units_by_kind(UnitKind::Body, BODY_UNIT_KIND)
        } else if kind == MODULE_UNIT_KIND {
            self.units_by_kind(UnitKind::Module, MODULE_UNIT_KIND)
        } else if kind == ITEM_UNIT_KIND {
            self.units_by_kind(UnitKind::Item, ITEM_UNIT_KIND)
        } else if kind == BLOCK_UNIT_KIND {
            self.units_by_kind(UnitKind::Block, BLOCK_UNIT_KIND)
        } else if kind == EXPRESSION_UNIT_KIND {
            self.units_by_kind(UnitKind::Expression, EXPRESSION_UNIT_KIND)
        } else {
            Vec::new()
        };

        if order == UnitOrder::ReverseDependencyOrder {
            units.reverse();
        }
        units
    }

    fn parent(&self, unit: UnitKey) -> Option<UnitKey> {
        let tree = self.units.as_ref()?;
        let node = unit_node(tree, self.sources.as_deref(), unit)?;
        let parent = node.parent?;
        let parent_node = tree.nodes.get(parent)?;
        Some(unit_key_for_node(parent_node))
    }

    fn children(&self, unit: UnitKey, kind: Option<UnitKindKey>) -> Vec<UnitKey> {
        let Some(tree) = self.units.as_ref() else {
            return Vec::new();
        };
        let Some(node) = unit_node(tree, self.sources.as_deref(), unit) else {
            return Vec::new();
        };
        node.children
            .iter()
            .filter_map(|child| tree.nodes.get(*child))
            .map(unit_key_for_node)
            .filter(|child| kind.is_none_or(|kind| child.kind == kind))
            .collect()
    }
}

fn unit_node<'a>(
    tree: &'a UnitTree,
    sources: Option<&SourceSet>,
    unit: UnitKey,
) -> Option<&'a UnitNode> {
    let id = if unit.kind == SOURCE_FILE_UNIT_KIND {
        let source = sources?
            .files
            .iter()
            .find(|source| source.id.0 as u64 == unit.id)?;
        *tree.by_target.get(&UnitTarget::Source(source.id))?
    } else {
        UnitId(unit.id as u32)
    };
    tree.nodes.get(id)
}

fn unit_key_for_node(node: &UnitNode) -> UnitKey {
    let kind = match node.kind {
        UnitKind::Project => PROJECT_UNIT_KIND,
        UnitKind::SourceFile => SOURCE_FILE_UNIT_KIND,
        UnitKind::Module => MODULE_UNIT_KIND,
        UnitKind::ModulePart => MODULE_PART_UNIT_KIND,
        UnitKind::Item => ITEM_UNIT_KIND,
        UnitKind::Body => BODY_UNIT_KIND,
        UnitKind::Block => BLOCK_UNIT_KIND,
        UnitKind::Expression => EXPRESSION_UNIT_KIND,
    };
    let id = match node.target {
        UnitTarget::Source(source) => source.0 as u64,
        _ => node.id.0 as u64,
    };
    UnitKey::new(kind, id)
}

#[cfg(test)]
mod tests {
    use etas_utils::{PassManager, UnitKey, UnitOrder, UnitProvider, UnitSelector};

    use crate::passes::artifacts::TYPE_OUTPUT;
    use crate::pipeline::project_pipeline;
    use crate::{
        AffectedModuleSet, BODY_UNIT_KIND, ProjectInput, SourceInput, UnitKind,
        project::ProjectContext,
    };

    #[test]
    fn affected_body_selector_does_not_fallback_to_missing_artifacts() {
        let input = ProjectInput::single_source(SourceInput::anonymous(
            r#"
flow helper() -> i64 {
  return 1;
}

flow main() -> i64 {
  return helper();
}
"#,
        ));
        let mut full_context = ProjectContext::new(input.clone());
        let plan = crate::optimization::OptimizationPlan::from_options(&full_context.input.options);
        let mut pipeline = project_pipeline(&plan);
        let mut manager = PassManager::new();
        let run = manager.run_pipeline(&mut pipeline, &mut full_context);
        assert!(matches!(run.control, etas_utils::PassControl::Continue));

        let units = full_context.units.clone().expect("unit tree");
        let mut body_units = units
            .nodes
            .iter()
            .filter_map(|(unit, node)| {
                (node.kind == UnitKind::Body).then_some(UnitKey::new(BODY_UNIT_KIND, unit.0 as u64))
            })
            .collect::<Vec<_>>();
        body_units.sort_by_key(|unit| unit.id);
        assert_eq!(body_units.len(), 2);

        let explicitly_affected = vec![body_units[0]];
        let mut incremental_context = ProjectContext::new(input);
        incremental_context.incremental = true;
        incremental_context.units = Some(units);
        incremental_context.affected_modules = Some(AffectedModuleSet {
            bodies: explicitly_affected.clone(),
            ..AffectedModuleSet::default()
        });

        let affected_bodies =
            incremental_context.units(&UnitSelector::Affected(BODY_UNIT_KIND), UnitOrder::Stable);
        assert_eq!(affected_bodies, explicitly_affected);

        let type_missing_bodies = incremental_context.units(
            &UnitSelector::AffectedArtifact {
                kind: BODY_UNIT_KIND,
                artifact: TYPE_OUTPUT,
                filter: None,
            },
            UnitOrder::Stable,
        );
        assert_eq!(type_missing_bodies, body_units);
    }
}
