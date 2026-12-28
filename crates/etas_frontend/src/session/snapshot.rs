use std::{collections::HashMap, sync::Arc};

mod generic_signature;
mod overloads;
use overloads::Overloads;
mod type_environment;
mod type_fingerprint;
use type_fingerprint::{effect_row_part, type_part as type_fingerprint_part};

use etas_cache::{ArtifactFingerprint, ProjectRevision};
use etas_core::{SourceFile as CoreSourceFile, SourceId, Span};
use etas_hir::{
    HirBlockId, HirEffectArg, HirExpr, HirExprId, HirItem, HirItemId, HirNodeRef, HirOrigin,
    HirPat, HirPatId, HirProgram, HirStmt, HirType, HirTypeId, ResolveResult, SymbolDef, SymbolId,
    SymbolTable, SyntaxNodeId, SyntaxNodeRef,
};
use etas_types::{ItemSignature, TypeId, TypeStore};

use crate::artifact::{
    ArtifactManifestInput, FrontendArtifactDependency, FrontendArtifactKey, FrontendArtifactKind,
    FrontendArtifactManifest, FrontendArtifactRecord, fingerprint_text,
};
use crate::incremental::{BodyArtifactIdentity, DiagnosticSet};
use crate::{
    BODY_UNIT_KIND, HirPathResolution, ImportGraph, ImportTarget, ModuleIndex, ProjectOutput,
    ResolvedImports, ResolvedModuleTarget, ResolvedPaths, SourceSet, UnitId, UnitKind, UnitTarget,
    UnitTree,
};

struct ManifestBody {
    key: FrontendArtifactKey,
    digest: blake3::Hash,
    references: Vec<HirItemId>,
}

struct BodyFactDependencyInputs<'a> {
    common: &'a [FrontendArtifactKey],
    body_hir: &'a mut HashMap<UnitId, ManifestBody>,
    item_signatures: &'a [FrontendArtifactKey],
    overloads: &'a Overloads,
}

#[derive(Clone, Debug, etas_core::RetainedSize)]
pub struct ProjectSemanticSnapshot(Arc<ProjectSemanticSnapshotData>);

#[derive(Debug, etas_core::RetainedSize)]
pub struct ProjectSemanticSnapshotData {
    pub revision: ProjectRevision,
    pub sources: Arc<SourceSet>,
    pub modules: Arc<ModuleIndex>,
    pub units: Arc<UnitTree>,
    pub import_graph: Arc<ImportGraph>,
    pub resolved_imports: Arc<ResolvedImports>,
    pub resolved_paths: Arc<ResolvedPaths>,
    pub checked: crate::CheckedProject,
    pub definition_targets: SnapshotDefinitionTargets,
    pub diagnostics: DiagnosticSet,
}

impl std::ops::Deref for ProjectSemanticSnapshot {
    type Target = ProjectSemanticSnapshotData;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl std::ops::Deref for ProjectSemanticSnapshotData {
    type Target = crate::CheckedProgramData;

    fn deref(&self) -> &Self::Target {
        &self.checked
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq, etas_core::RetainedSize)]
pub struct SnapshotDefinitionTargets {
    pub symbols: HashMap<SymbolId, DefinitionTarget>,
    pub exprs: HashMap<HirExprId, DefinitionTarget>,
}

#[derive(Clone, Debug, PartialEq, Eq, etas_core::RetainedSize)]
pub enum DefinitionTarget {
    SourceSymbol {
        symbol: SymbolId,
        item: Option<HirItemId>,
        span: Span,
    },
    Import(ImportTarget),
}

impl ProjectSemanticSnapshot {
    pub(crate) fn from_output(revision: ProjectRevision, output: &ProjectOutput) -> Option<Self> {
        let checked = output.checked.as_ref()?;
        let resolved_paths = output.resolved_paths.clone()?;
        let definition_targets =
            SnapshotDefinitionTargets::from_parts(&checked.symbols, &resolved_paths);
        Some(Self(Arc::new(ProjectSemanticSnapshotData {
            revision,
            sources: output.sources.clone()?,
            modules: output.modules.clone()?,
            units: output.units.clone()?,
            import_graph: output.import_graph.clone()?,
            resolved_imports: output.resolved_imports.clone()?,
            resolved_paths,
            checked: checked.clone(),
            definition_targets,
            diagnostics: DiagnosticSet {
                diagnostics: output.diagnostics.clone(),
            },
        })))
    }

    pub fn definition_target_for_symbol(&self, symbol: SymbolId) -> Option<&DefinitionTarget> {
        self.definition_targets.symbols.get(&symbol)
    }

    pub fn definition_target_for_expr(&self, expr: HirExprId) -> Option<&DefinitionTarget> {
        self.definition_targets.exprs.get(&expr)
    }

    pub fn syntax_node(&self, syntax: SyntaxNodeId) -> Option<&SyntaxNodeRef> {
        self.source_map.syntax_nodes.get(&syntax)
    }

    pub fn hir_nodes_for_syntax(&self, syntax: SyntaxNodeId) -> &[HirNodeRef] {
        self.source_map
            .syntax_to_hir
            .get(&syntax)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    pub fn hir_origin(&self, node: HirNodeRef) -> Option<&HirOrigin> {
        match node {
            HirNodeRef::Item(id) => self.source_map.item_sources.get(&id),
            HirNodeRef::Expr(id) => self.source_map.expr_sources.get(&id),
            HirNodeRef::HandlerArm(id) => self.source_map.handler_arm_sources.get(&id),
            HirNodeRef::Stmt(id) => self.source_map.stmt_sources.get(&id),
            HirNodeRef::Pat(id) => self.source_map.pat_sources.get(&id),
            HirNodeRef::Type(id) => self.source_map.type_sources.get(&id),
            HirNodeRef::Block(id) => self.source_map.block_sources.get(&id),
            HirNodeRef::Symbol(id) => self.source_map.symbol_sources.get(&id),
        }
    }
}

impl SnapshotDefinitionTargets {
    fn from_parts(symbols: &SymbolTable, resolved_paths: &ResolvedPaths) -> Self {
        let symbol_targets = symbols
            .iter()
            .map(|symbol| {
                (
                    symbol.id,
                    DefinitionTarget::SourceSymbol {
                        symbol: symbol.id,
                        item: symbol.defining_item,
                        span: symbol.definition_span,
                    },
                )
            })
            .collect::<HashMap<_, _>>();
        let expr_targets = resolved_paths
            .expr_paths
            .iter()
            .filter_map(|path| {
                definition_target_for_path_resolution(&path.result, &symbol_targets)
                    .map(|target| (path.expr, target))
            })
            .collect::<HashMap<_, _>>();
        Self {
            symbols: symbol_targets,
            exprs: expr_targets,
        }
    }
}

fn definition_target_for_path_resolution(
    resolution: &HirPathResolution,
    symbols: &HashMap<SymbolId, DefinitionTarget>,
) -> Option<DefinitionTarget> {
    match resolution {
        HirPathResolution::DirectSymbol(symbol) => symbols.get(symbol).cloned(),
        HirPathResolution::ExplicitImport { target } => {
            Some(DefinitionTarget::Import(target.clone()))
        }
        HirPathResolution::PartialImport { target, .. } => {
            Some(DefinitionTarget::Import(target.clone()))
        }
        HirPathResolution::WildcardImport { item, .. } => {
            Some(DefinitionTarget::Import(item.clone()))
        }
        HirPathResolution::PartialSymbol { prefix, .. } => symbols.get(prefix).cloned(),
        HirPathResolution::AmbiguousWildcard { .. }
        | HirPathResolution::PartiallyResolved { .. }
        | HirPathResolution::Unresolved => None,
    }
}

impl FrontendArtifactManifest {
    pub(crate) fn from_output(
        revision: ProjectRevision,
        output: &ProjectOutput,
    ) -> Result<Self, String> {
        Self::from_input(revision, &ArtifactManifestInput::from(output))
    }

    pub(crate) fn from_input(
        revision: ProjectRevision,
        output: &ArtifactManifestInput<'_>,
    ) -> Result<Self, String> {
        let mut manifest = Self::new();
        for parsed in output.parsed_sources {
            let key =
                FrontendArtifactKey::source(FrontendArtifactKind::ParsedSource, parsed.source);
            manifest.record(FrontendArtifactRecord {
                fingerprint: source_fingerprint(&parsed.source_file),
                key,
                revision,
                dependencies: Vec::new(),
                diagnostics: vec![parsed.source],
            });
        }

        if let Some(sources) = output.sources {
            let key = FrontendArtifactKey::project(FrontendArtifactKind::SourceSet);
            manifest.record(FrontendArtifactRecord {
                fingerprint: source_set_fingerprint(sources),
                key,
                revision,
                dependencies: Vec::new(),
                diagnostics: Vec::new(),
            });
        }

        let parsed_sources = output
            .parsed_sources
            .iter()
            .map(|parsed| {
                FrontendArtifactKey::source(FrontendArtifactKind::ParsedSource, parsed.source)
            })
            .collect::<Vec<_>>();
        manifest.record_project_if_present(
            revision,
            FrontendArtifactKind::ParsedSourceSet,
            !output.parsed_sources.is_empty(),
            parsed_sources.clone(),
        );

        let source_set = FrontendArtifactKey::project(FrontendArtifactKind::SourceSet);
        let parsed_source_set = FrontendArtifactKey::project(FrontendArtifactKind::ParsedSourceSet);
        let module_index = FrontendArtifactKey::project(FrontendArtifactKind::ModuleIndex);
        let unit_tree = FrontendArtifactKey::project(FrontendArtifactKind::UnitTree);
        let import_graph = FrontendArtifactKey::project(FrontendArtifactKind::ImportGraph);
        let module_topo_order = FrontendArtifactKey::project(FrontendArtifactKind::ModuleTopoOrder);
        let affected_module_set =
            FrontendArtifactKey::project(FrontendArtifactKind::AffectedModuleSet);
        let hir_program = FrontendArtifactKey::project(FrontendArtifactKind::HirProgram);
        let resolved_imports = FrontendArtifactKey::project(FrontendArtifactKind::ResolvedImports);
        let resolved_paths = FrontendArtifactKey::project(FrontendArtifactKind::ResolvedPaths);
        let signature_facts = FrontendArtifactKey::project(FrontendArtifactKind::SignatureFacts);
        let type_environment =
            FrontendArtifactKey::project(FrontendArtifactKind::TypeConstraintEnvironment);
        let top_level_lets = FrontendArtifactKey::project(FrontendArtifactKind::TopLevelLetFacts);
        let type_facts = FrontendArtifactKey::project(FrontendArtifactKind::TypeFacts);
        let effect_facts = FrontendArtifactKey::project(FrontendArtifactKind::EffectFacts);
        let project_entry = FrontendArtifactKey::project(FrontendArtifactKind::ProjectEntry);
        let reachability = FrontendArtifactKey::project(FrontendArtifactKind::ReachabilityFacts);

        manifest.record_project_if_present(
            revision,
            FrontendArtifactKind::ModuleIndex,
            output.modules.is_some(),
            vec![source_set.clone(), parsed_source_set.clone()],
        );
        manifest.record_project_if_present(
            revision,
            FrontendArtifactKind::UnitTree,
            output.units.is_some(),
            vec![module_index.clone()],
        );
        manifest.record_project_if_present(
            revision,
            FrontendArtifactKind::ImportGraph,
            output.import_graph.is_some(),
            vec![module_index.clone(), parsed_source_set.clone()],
        );
        manifest.record_project_if_present(
            revision,
            FrontendArtifactKind::ModuleTopoOrder,
            output.module_topo_order.is_some(),
            vec![import_graph.clone()],
        );
        manifest.record_project_if_present(
            revision,
            FrontendArtifactKind::AffectedModuleSet,
            output.affected_modules.is_some(),
            vec![import_graph.clone(), unit_tree.clone()],
        );
        manifest.record_project_if_present(
            revision,
            FrontendArtifactKind::HirProgram,
            output.hir.is_some(),
            vec![
                module_index.clone(),
                unit_tree.clone(),
                parsed_source_set.clone(),
            ],
        );
        manifest.record_project_if_present(
            revision,
            FrontendArtifactKind::ResolvedImports,
            output.resolved_imports.is_some(),
            vec![
                import_graph.clone(),
                module_topo_order.clone(),
                hir_program.clone(),
            ],
        );
        manifest.record_project_if_present(
            revision,
            FrontendArtifactKind::ResolvedPaths,
            output.resolved_paths.is_some(),
            vec![resolved_imports.clone(), hir_program.clone()],
        );
        manifest.record_project_if_present(
            revision,
            FrontendArtifactKind::SignatureFacts,
            output.signature_types.is_some(),
            vec![resolved_paths.clone(), hir_program.clone()],
        );
        let overloads = Overloads::new(output);
        let item_signature_facts = manifest.record_item_signature_facts(
            revision,
            output,
            signature_facts.clone(),
            &overloads,
        )?;
        if let Some(signatures) = output.signature_types {
            let dependencies = manifest
                .dependency_edge(signature_facts.clone())
                .into_iter()
                .collect::<Vec<_>>();
            let fingerprint = manifest.fingerprint_for_with_parts(
                FrontendArtifactKind::TypeConstraintEnvironment,
                &dependencies,
                vec![
                    type_environment::fingerprint(&signatures.facts)?.to_string(),
                    output
                        .sources
                        .as_ref()
                        .ok_or("checked type environment has no source environment")?
                        .environment_fingerprint
                        .clone(),
                ],
            );
            manifest.record(FrontendArtifactRecord {
                key: type_environment.clone(),
                revision,
                fingerprint,
                dependencies,
                diagnostics: Vec::new(),
            });
        }
        manifest.record_project_if_present(
            revision,
            FrontendArtifactKind::TopLevelLetFacts,
            output.top_level_lets.is_some(),
            vec![
                signature_facts.clone(),
                resolved_paths.clone(),
                hir_program.clone(),
            ],
        );
        let mut body_hir = manifest.record_body_hir_artifacts(revision, output);
        let body_type_facts = manifest.record_body_facts(
            revision,
            FrontendArtifactKind::TypeFacts,
            output.type_body_outputs.keys().copied().collect(),
            BodyFactDependencyInputs {
                common: &[type_environment],
                body_hir: &mut body_hir,
                item_signatures: &item_signature_facts,
                overloads: &overloads,
            },
            output,
        )?;
        manifest.record_project_if_present(
            revision,
            FrontendArtifactKind::TypeFacts,
            output.types.is_some(),
            vec![signature_facts.clone(), top_level_lets.clone()]
                .into_iter()
                .chain(body_type_facts.clone())
                .collect(),
        );
        manifest.record_project_if_present_with_parts(
            revision,
            FrontendArtifactKind::EffectPipelineArtifacts,
            output.effect_pipeline_artifacts.is_some(),
            vec![
                resolved_imports.clone(),
                resolved_paths.clone(),
                hir_program.clone(),
                signature_facts.clone(),
                type_facts.clone(),
            ],
            effect_pipeline_fingerprint_parts(output),
        );
        let effect_pipeline_artifacts =
            FrontendArtifactKey::project(FrontendArtifactKind::EffectPipelineArtifacts);
        let body_effect_facts = manifest.record_body_effect_facts(
            revision,
            output.effect_body_outputs.keys().copied().collect(),
            &body_hir,
        );
        manifest.record_project_if_present(
            revision,
            FrontendArtifactKind::EffectFacts,
            output.effects.is_some(),
            vec![effect_pipeline_artifacts]
                .into_iter()
                .chain(body_effect_facts)
                .collect(),
        );
        manifest.record_project_if_present(
            revision,
            FrontendArtifactKind::ProjectEntry,
            output.entry.is_some(),
            vec![module_index.clone(), hir_program.clone()],
        );
        manifest.record_project_if_present(
            revision,
            FrontendArtifactKind::ReachabilityFacts,
            output.reachability.is_some(),
            vec![
                project_entry.clone(),
                resolved_paths.clone(),
                hir_program.clone(),
                unit_tree.clone(),
            ],
        );
        manifest.record_project_if_present(
            revision,
            FrontendArtifactKind::CheckedProject,
            output.checked.is_some(),
            vec![
                source_set.clone(),
                module_index.clone(),
                unit_tree.clone(),
                import_graph.clone(),
                affected_module_set,
                resolved_imports,
                resolved_paths,
                hir_program,
                top_level_lets,
                type_facts,
                effect_facts,
                project_entry,
                reachability,
            ],
        );

        for source in diagnostic_source_ids(output.diagnostics, output.parsed_sources) {
            let mut dependencies = output
                .parsed_sources
                .iter()
                .find(|parsed| parsed.source == source)
                .map(|parsed| {
                    vec![FrontendArtifactKey::source(
                        FrontendArtifactKind::ParsedSource,
                        parsed.source,
                    )]
                })
                .unwrap_or_default();
            dependencies.push(FrontendArtifactKey::project(
                FrontendArtifactKind::CheckedProject,
            ));
            dependencies.retain(|key| manifest.get(key).is_some());
            manifest.record_source_with_dependencies(
                revision,
                FrontendArtifactKind::Diagnostics,
                source,
                dependencies,
            );
        }

        Ok(manifest)
    }

    fn record_project_if_present(
        &mut self,
        revision: ProjectRevision,
        kind: FrontendArtifactKind,
        present: bool,
        dependencies: Vec<FrontendArtifactKey>,
    ) {
        self.record_project_if_present_with_parts(
            revision,
            kind,
            present,
            dependencies,
            Vec::new(),
        );
    }

    fn record_project_if_present_with_parts(
        &mut self,
        revision: ProjectRevision,
        kind: FrontendArtifactKind,
        present: bool,
        dependencies: Vec<FrontendArtifactKey>,
        extra_parts: Vec<String>,
    ) {
        if !present {
            return;
        }
        let dependencies = dependencies
            .into_iter()
            .filter_map(|dependency| self.dependency_record(dependency))
            .collect::<Vec<_>>();
        let key = FrontendArtifactKey::project(kind);
        self.record(FrontendArtifactRecord {
            fingerprint: self.fingerprint_for_with_parts(kind, &dependencies, extra_parts),
            key,
            revision,
            dependencies,
            diagnostics: Vec::new(),
        });
    }

    fn record_source_with_dependencies(
        &mut self,
        revision: ProjectRevision,
        kind: FrontendArtifactKind,
        source: SourceId,
        dependencies: Vec<FrontendArtifactKey>,
    ) {
        let key = FrontendArtifactKey::source(kind, source);
        let dependencies = dependencies
            .into_iter()
            .filter_map(|dependency| self.dependency_record(dependency))
            .collect::<Vec<_>>();
        self.record(FrontendArtifactRecord {
            fingerprint: self.fingerprint_for(kind, &dependencies),
            key,
            revision,
            dependencies,
            diagnostics: vec![source],
        });
    }

    fn record_body_facts(
        &mut self,
        revision: ProjectRevision,
        kind: FrontendArtifactKind,
        mut units: Vec<UnitId>,
        dependency_inputs: BodyFactDependencyInputs<'_>,
        output: &ArtifactManifestInput<'_>,
    ) -> Result<Vec<FrontendArtifactKey>, String> {
        if units.is_empty() {
            return Ok(Vec::new());
        }
        output
            .signature_types
            .as_ref()
            .ok_or("body facts require checked signature input")?;
        let referenced_items = expression_signature_dependencies(output);
        let item_signatures = dependency_inputs
            .item_signatures
            .iter()
            .collect::<std::collections::HashSet<_>>();
        units.sort_by_key(|unit| unit.0);
        Ok(units
            .into_iter()
            .filter_map(|unit| {
                let key = FrontendArtifactKey::unit(
                    kind,
                    etas_utils::UnitKey::new(BODY_UNIT_KIND, unit.0 as u64),
                );
                let body = dependency_inputs.body_hir.get_mut(&unit)?;
                let digest = body.digest;
                let references = std::mem::take(&mut body.references);
                let body_signature_dependencies = body_signature_dependencies(
                    output,
                    unit,
                    &referenced_items,
                    &item_signatures,
                    references,
                    dependency_inputs.overloads,
                )?;
                let dependencies = dependency_inputs
                    .common
                    .iter()
                    .chain(std::iter::once(&body.key))
                    .chain(body_signature_dependencies.iter())
                    .filter_map(|dependency| self.dependency_record(dependency.clone()))
                    .collect::<Vec<_>>();
                let body_parts = vec![digest.to_string()];
                self.record(FrontendArtifactRecord {
                    fingerprint: self.fingerprint_for_with_parts(kind, &dependencies, body_parts),
                    key: key.clone(),
                    revision,
                    dependencies,
                    diagnostics: Vec::new(),
                });
                Some(key)
            })
            .collect())
    }

    fn record_item_signature_facts(
        &mut self,
        revision: ProjectRevision,
        output: &ArtifactManifestInput<'_>,
        project_signature_key: FrontendArtifactKey,
        overloads: &Overloads,
    ) -> Result<Vec<FrontendArtifactKey>, String> {
        let Some(signature_types) = output.signature_types.as_ref() else {
            return Ok(Vec::new());
        };
        let Some(hir) = output.hir.as_ref().map(|hir| &hir.hir) else {
            return Ok(Vec::new());
        };
        let mut items = hir.items.iter().map(|(item, _)| item).collect::<Vec<_>>();
        items.sort_by_key(|item| item.0);
        let mut keys = Vec::with_capacity(items.len());
        for item in items {
            let declaration = &hir.items[item];
            let signature = signature_types.facts.item_signatures.get(&item);
            let mut parts = if let Some(signature) = signature {
                item_signature_fingerprint_parts(item, signature, &signature_types.store)?
            } else {
                hir_item_signature_fingerprint_parts(item, declaration, hir)?
            };
            if let HirItem::Flow(flow) = declaration {
                let Some(inputs) = overloads.inputs(output, item, flow) else {
                    continue;
                };
                parts.extend(generic_signature::parts(&flow.type_params, hir)?);
                parts.push(inputs.to_string());
            }
            let key = FrontendArtifactKey::item(FrontendArtifactKind::SignatureFacts, item);
            let dependencies = self
                .dependency_edge(project_signature_key.clone())
                .into_iter()
                .collect::<Vec<_>>();
            self.record(FrontendArtifactRecord {
                fingerprint: self.fingerprint_for_with_parts(
                    FrontendArtifactKind::SignatureFacts,
                    &dependencies,
                    parts,
                ),
                key: key.clone(),
                revision,
                dependencies,
                diagnostics: Vec::new(),
            });
            keys.push(key);
        }
        Ok(keys)
    }

    fn record_body_effect_facts(
        &mut self,
        revision: ProjectRevision,
        mut units: Vec<UnitId>,
        body_hir: &HashMap<UnitId, ManifestBody>,
    ) -> Vec<FrontendArtifactKey> {
        units.sort_by_key(|unit| unit.0);
        units
            .into_iter()
            .filter_map(|unit| {
                let body_unit = etas_utils::UnitKey::new(BODY_UNIT_KIND, unit.0 as u64);
                let key = FrontendArtifactKey::unit(FrontendArtifactKind::EffectFacts, body_unit);
                let body = body_hir.get(&unit)?;
                let body_type_facts =
                    FrontendArtifactKey::unit(FrontendArtifactKind::TypeFacts, body_unit);
                let dependencies = vec![
                    self.dependency_record(body.key.clone())?,
                    self.dependency_record(body_type_facts)?,
                ];
                let body_parts = vec![body.digest.to_string()];
                self.record(FrontendArtifactRecord {
                    fingerprint: self.fingerprint_for_with_parts(
                        FrontendArtifactKind::EffectFacts,
                        &dependencies,
                        body_parts,
                    ),
                    key: key.clone(),
                    revision,
                    dependencies,
                    diagnostics: Vec::new(),
                });
                Some(key)
            })
            .collect()
    }

    fn record_body_hir_artifacts(
        &mut self,
        revision: ProjectRevision,
        output: &ArtifactManifestInput<'_>,
    ) -> HashMap<UnitId, ManifestBody> {
        let Some(units) = output.units.as_ref() else {
            return HashMap::new();
        };
        let mut body_units = units
            .nodes
            .iter()
            .filter_map(|(unit, node)| (node.kind == UnitKind::Body).then_some(unit))
            .collect::<Vec<_>>();
        body_units.sort_by_key(|unit| unit.0);

        body_units
            .into_iter()
            .filter_map(|unit| {
                let unit_key = etas_utils::UnitKey::new(BODY_UNIT_KIND, unit.0 as u64);
                let key = FrontendArtifactKey::unit(FrontendArtifactKind::HirBody, unit_key);
                let (digest, references, source) = body_inputs(output, unit)?;
                let body_parts = vec![digest.to_string()];
                let parsed_source =
                    FrontendArtifactKey::source(FrontendArtifactKind::ParsedSource, source);
                let dependencies = self
                    .dependency_edge(parsed_source)
                    .into_iter()
                    .collect::<Vec<_>>();
                self.record(FrontendArtifactRecord {
                    fingerprint: self.fingerprint_for_with_parts(
                        FrontendArtifactKind::HirBody,
                        &dependencies,
                        body_parts,
                    ),
                    key: key.clone(),
                    revision,
                    dependencies,
                    diagnostics: Vec::new(),
                });
                Some((
                    unit,
                    ManifestBody {
                        key,
                        digest,
                        references,
                    },
                ))
            })
            .collect()
    }

    fn fingerprint_for(
        &self,
        kind: FrontendArtifactKind,
        dependencies: &[FrontendArtifactDependency],
    ) -> ArtifactFingerprint {
        let mut parts = vec![kind.key().to_owned()];
        for dependency in dependencies {
            parts.push(dependency.key.to_cache_key().to_string());
            if let Some(fingerprint) = dependency.fingerprint {
                parts.push(fingerprint.to_string());
            }
        }
        let refs = parts.iter().map(String::as_str).collect::<Vec<_>>();
        fingerprint_text(&refs)
    }

    fn fingerprint_for_with_parts(
        &self,
        kind: FrontendArtifactKind,
        dependencies: &[FrontendArtifactDependency],
        extra_parts: Vec<String>,
    ) -> ArtifactFingerprint {
        let mut parts = vec![kind.key().to_owned()];
        parts.extend(extra_parts);
        for dependency in dependencies {
            parts.push(dependency.key.to_cache_key().to_string());
            if let Some(fingerprint) = dependency.fingerprint {
                parts.push(fingerprint.to_string());
            }
        }
        let refs = parts.iter().map(String::as_str).collect::<Vec<_>>();
        fingerprint_text(&refs)
    }

    fn dependency_record(&self, key: FrontendArtifactKey) -> Option<FrontendArtifactDependency> {
        self.get(&key).map(|record| FrontendArtifactDependency {
            key,
            fingerprint: Some(record.fingerprint),
        })
    }

    fn dependency_edge(&self, key: FrontendArtifactKey) -> Option<FrontendArtifactDependency> {
        self.get(&key).map(|_| FrontendArtifactDependency {
            key,
            fingerprint: None,
        })
    }
}

/// The same dependencies as revision body artifacts, indexed directly by HIR
/// item and body. The entry compiler has no need for a full project manifest.
pub(super) fn fir_body_fingerprints(
    context: &crate::ProjectContext,
) -> Result<HashMap<UnitId, [u8; 32]>, String> {
    let output = ArtifactManifestInput::from(context);
    let signatures = output
        .signature_types
        .as_ref()
        .ok_or("no signature types")?;
    let bindings = output
        .hir_body_bindings
        .as_ref()
        .ok_or("no body bindings")?;
    let units = output.units.as_ref().ok_or("no body units")?;
    let hir = &output.hir.as_ref().ok_or("no body HIR")?.hir;
    let environment = type_environment::fingerprint(&signatures.facts)?.bytes();
    let overloads = Overloads::new(&output);
    let mut signatures_by_item = HashMap::new();
    for (item, declaration) in hir.items.iter() {
        // Body deltas must match the exact type base. Its IDs are valid in
        // this key, including parameter names, defaults and generic bounds.
        let mut hash = blake3::Hasher::new();
        let signature = if let HirItem::Flow(flow) = declaration {
            let Some(inputs) = overloads.inputs(&output, item, flow) else {
                continue;
            };
            hash.update(inputs.as_bytes());
            None // The flow inputs already include the checked signature.
        } else {
            signatures.facts.item_signatures.get(&item)
        };
        let declaration = hir_item_signature_fingerprint_parts(item, declaration, hir)?;
        bincode::serde::encode_into_std_write(
            (declaration, signature),
            &mut hash,
            bincode::config::standard(),
        )
        .map_err(|error| error.to_string())?;
        let key = FrontendArtifactKey::item(FrontendArtifactKind::SignatureFacts, item);
        signatures_by_item.insert(key, hash.finalize());
    }
    let signature_keys = signatures_by_item.keys().collect();
    let references = expression_signature_dependencies(&output);
    let mut keys = HashMap::new();
    for (unit, node) in units.nodes.iter() {
        let UnitTarget::AstBody(body) = &node.target else {
            continue;
        };
        let Some(item) = bindings.body_items.get(body) else {
            continue;
        };
        let mut hash = blake3::Hasher::new();
        hash.update(&environment);
        let owner = FrontendArtifactKey::item(FrontendArtifactKind::SignatureFacts, *item);
        let Some(owner_hash) = signatures_by_item.get(&owner) else {
            continue;
        };
        hash.update(owner_hash.as_bytes());
        let Some((digest, type_items, _)) = body_inputs(&output, unit) else {
            continue;
        };
        let Some(dependencies) = body_signature_dependencies(
            &output,
            unit,
            &references,
            &signature_keys,
            type_items,
            &overloads,
        ) else {
            continue;
        };
        for key in dependencies {
            hash.update(signatures_by_item[&key].as_bytes());
        }
        hash.update(digest.as_bytes());
        keys.insert(unit, *hash.finalize().as_bytes());
    }
    Ok(keys)
}

fn effect_pipeline_fingerprint_parts(output: &ArtifactManifestInput<'_>) -> Vec<String> {
    let Some(artifacts) = output.effect_pipeline_artifacts.as_ref() else {
        return Vec::new();
    };
    let mut parts = Vec::new();
    let mut tags = artifacts
        .dependency_metadata
        .tags
        .iter()
        .map(|tag| {
            format!(
                "dependency_effect_tag:{}:{}",
                tag.path.join("."),
                tag.runtime_requirement
                    .as_ref()
                    .map(|reason| format!("{reason:?}"))
                    .unwrap_or_else(|| "none".to_owned())
            )
        })
        .collect::<Vec<_>>();
    tags.sort();
    parts.extend(tags);
    let mut extensions = artifacts
        .dependency_metadata
        .extensions
        .iter()
        .map(|extension| {
            format!(
                "dependency_effect_extension:{}>{}",
                extension.child.join("."),
                extension.parent.join(".")
            )
        })
        .collect::<Vec<_>>();
    extensions.sort();
    parts.extend(extensions);
    parts
}

fn expression_signature_dependencies(
    output: &ArtifactManifestInput<'_>,
) -> HashMap<crate::AstBodyRef, Vec<HirItemId>> {
    let mut references = HashMap::new();
    if let (Some(paths), Some(bodies), Some(items), Some(hir)) = (
        output.resolved_paths,
        output.hir_body_bindings,
        output.hir_item_bindings,
        output.hir,
    ) {
        let owners = if bodies.expr_to_ast.is_empty() && !bodies.body_exprs.is_empty() {
            output.units.as_deref().map(|tree| {
                crate::project::body_index::BodyIndex::expression_owners(
                    tree,
                    bodies,
                    hir.hir.exprs.len(),
                )
            })
        } else {
            None
        };
        for path in &paths.expr_paths {
            let body = match owners.as_ref() {
                Some(owners) => owners.get(path.expr.0 as usize).copied().flatten(),
                None => bodies.expr_to_ast.get(&path.expr),
            };
            if let Some(body) = body
                && let Some(item) = source_item_for_expr_path(path, output, &hir.hir, items)
            {
                references
                    .entry(body.clone())
                    .or_insert_with(Vec::new)
                    .push(item);
            }
        }
    }
    references
}

fn body_signature_dependencies(
    output: &ArtifactManifestInput<'_>,
    unit: UnitId,
    references: &HashMap<crate::AstBodyRef, Vec<HirItemId>>,
    item_signatures: &std::collections::HashSet<&FrontendArtifactKey>,
    mut items: Vec<HirItemId>,
    overloads: &Overloads,
) -> Option<Vec<FrontendArtifactKey>> {
    if let Some(node) = output
        .units
        .as_ref()
        .and_then(|units| units.nodes.get(unit))
        && let UnitTarget::AstBody(body) = &node.target
        && let Some(exprs) = references.get(body)
    {
        items.extend_from_slice(exprs);
    }
    // Expand before deduplication: the resolved path is just the entry to
    // the overload set, not necessarily the declaration bound by the solver.
    for index in 0..items.len() {
        if let Some(group) = overloads.members(items[index]) {
            items.extend_from_slice(group);
        }
    }
    items.sort_by_key(|item| item.0);
    items.dedup();
    items
        .into_iter()
        .map(|item| {
            let key = FrontendArtifactKey::item(FrontendArtifactKind::SignatureFacts, item);
            item_signatures.contains(&key).then_some(key)
        })
        .collect()
}

/// A body delta is indexed by local arena IDs, including those carried
/// indirectly by a statement, pattern or declared type. Fingerprint both the
/// ID and its resolved node while collecting source signature dependencies.
/// An edit in another file may renumber these nodes without changing this
/// body's text or its expression IDs.
fn body_inputs(
    output: &ArtifactManifestInput<'_>,
    unit: UnitId,
) -> Option<(blake3::Hash, Vec<HirItemId>, SourceId)> {
    let units = output.units.as_ref()?;
    let identity = BodyArtifactIdentity::for_unit(unit, units, output.sources.as_ref()?)?;
    let mut bytes = Vec::with_capacity(1024);
    bincode::serde::encode_into_std_write(
        (unit, &identity),
        &mut bytes,
        bincode::config::standard(),
    )
    .expect("encode source identity in memory");
    // Partial project views do not prove the caller's dependency set.
    output.resolved_paths.as_ref()?;
    let hir = &output.hir.as_ref()?.hir;
    let bindings = output.hir_body_bindings.as_ref()?;
    let item_bindings = output.hir_item_bindings.as_ref()?;
    let UnitTarget::AstBody(body) = &units.nodes[unit].target else {
        return None;
    };
    let mut collector = BodySignatureReferenceCollector {
        output,
        hir,
        item_bindings,
        items: Vec::new(),
        bytes,
        symbols: Default::default(),
        types: Default::default(),
    };
    collector.visit_declaration(*bindings.body_items.get(body)?);
    for &block in bindings.body_blocks.get(body)? {
        collector.visit_block_types(block);
    }
    for &expr in bindings.body_exprs.get(body)? {
        collector.visit_expr_type_references(expr);
    }
    Some((
        blake3::hash(&collector.bytes),
        collector.items,
        identity.source,
    ))
}

struct BodySignatureReferenceCollector<'a> {
    output: &'a ArtifactManifestInput<'a>,
    hir: &'a HirProgram,
    item_bindings: &'a crate::HirItemBindings,
    items: Vec<HirItemId>,
    bytes: Vec<u8>,
    symbols: std::collections::HashSet<SymbolId>,
    types: std::collections::HashSet<HirTypeId>,
}

impl BodySignatureReferenceCollector<'_> {
    fn encode(&mut self, kind: &'static str, value: impl serde::Serialize) {
        bincode::serde::encode_into_std_write(
            (kind, value),
            &mut self.bytes,
            bincode::config::standard(),
        )
        .expect("encode checked HIR node in memory");
    }

    fn visit_declaration(&mut self, id: HirItemId) {
        let item = &self.hir.items[id];
        self.encode(
            "item",
            (
                id,
                item,
                self.hir.item_annotations.get(&id),
                self.hir.item_module(id),
            ),
        );
        if let HirItem::Flow(flow) = item
            && let Some(method) = self
                .output
                .signature_types
                .as_ref()
                .and_then(|types| types.facts.type_impl_methods.get(&flow.symbol))
        {
            self.encode("method-owner", method);
        }
        if let Some(symbol) = item.symbol() {
            self.visit_symbol(symbol);
        }
        let (scope, result, effects, conformances) = match item {
            HirItem::Flow(flow) => (
                flow.scope,
                flow.return_type,
                &flow.effects,
                &flow.conformances,
            ),
            HirItem::Agent(agent) => {
                if let Some(state) = agent.state {
                    self.visit_type(state);
                }
                (
                    agent.scope,
                    agent.output_type,
                    &agent.effects,
                    &agent.conformances,
                )
            }
            HirItem::Tool(tool) => (
                tool.scope,
                Some(tool.return_type),
                &tool.effects,
                &tool.conformances,
            ),
            HirItem::TopLevelLet(value) => {
                if let Some(ty) = value.type_annotation {
                    self.visit_type(ty);
                }
                return;
            }
            _ => return,
        };
        self.visit_scope(scope);
        if let Some(ty) = result {
            self.visit_type(ty);
        }
        if let Some(effects) = effects {
            self.visit_effect_row(effects);
        }
        for conformance in conformances {
            use etas_hir::HirDeclarationConformanceTarget as Target;
            match &conformance.target {
                Target::Path(spec) => {
                    self.push_path_source_item(&spec.spec_path);
                    for &ty in &spec.spec_args {
                        self.visit_type(ty);
                    }
                }
                Target::InlineTraceSpec(spec) => self.visit_spec(spec),
                Target::Error { .. } => {}
            }
        }
    }

    fn visit_spec(&mut self, spec: &etas_hir::HirSpecExpr) {
        use etas_hir::HirSpecExpr::*;
        match spec {
            Atom(pattern) | Allow { pattern, .. } | Deny { pattern, .. } => {
                self.visit_effect(pattern)
            }
            And { lhs, rhs, .. }
            | Or { lhs, rhs, .. }
            | Before {
                before: lhs,
                after: rhs,
                ..
            }
            | After {
                before: lhs,
                after: rhs,
                ..
            } => {
                self.visit_spec(lhs);
                self.visit_spec(rhs);
            }
        }
    }

    fn visit_scope(&mut self, id: etas_hir::ScopeId) {
        let Some(scope) = self.hir.scopes.get(id) else {
            return;
        };
        self.encode("scope", scope);
        for &symbol in scope.symbols.iter() {
            self.visit_symbol(symbol);
        }
    }

    fn visit_symbol(&mut self, id: SymbolId) {
        if !self.symbols.insert(id) {
            return;
        }
        let Some(symbol) = self.hir.symbols.get(id) else {
            return;
        };
        self.encode(
            "symbol",
            (
                symbol,
                self.hir.source_import_targets.get(&id),
                self.hir.standard_action_targets.get(&id),
                self.hir.flow_overloads.get(&id),
                self.hir.parameter_defaults.get(&id),
                self.hir.parameter_injections.contains(&id),
            ),
        );
        if let Some(ty) = symbol.declared_type {
            self.visit_type(ty);
        }
        match &symbol.def {
            SymbolDef::Param {
                pattern: Some(pat), ..
            } => self.visit_pat_type_references(*pat),
            SymbolDef::TypeParam { bounds, .. } => self.visit_bounds(bounds),
            _ => {}
        }
    }

    fn visit_bounds(&mut self, bounds: &[etas_hir::HirTypeParamBound]) {
        for bound in bounds {
            self.push_path_source_item(&bound.path);
            for &ty in &bound.args {
                self.visit_type(ty);
            }
        }
    }

    fn visit_alias(&mut self, resolution: &ResolveResult) {
        let alias = match resolution {
            ResolveResult::Resolved(symbol) => Some(*symbol),
            ResolveResult::PartiallyResolved(partial) => partial.resolved_prefix,
            _ => None,
        };
        if let Some(symbol) = alias
            && self
                .hir
                .symbols
                .get(symbol)
                .is_some_and(|s| matches!(s.def, SymbolDef::ImportAlias { .. }))
        {
            self.visit_symbol(symbol);
        }
    }

    fn visit_block_types(&mut self, block: HirBlockId) {
        let Some(block) = self.hir.blocks.get(block) else {
            return;
        };
        self.encode("block", block);
        self.visit_scope(block.scope);
        for stmt in &block.stmts {
            self.visit_stmt_type_references(*stmt);
        }
    }

    fn visit_stmt_type_references(&mut self, stmt: etas_hir::HirStmtId) {
        self.encode("stmt", (stmt, self.hir.stmts.get(stmt)));
        let Some(stmt) = self.hir.stmts.get(stmt) else {
            return;
        };
        match stmt {
            HirStmt::Let {
                pat,
                type_annotation,
                ..
            }
            | HirStmt::Var {
                pat,
                type_annotation,
                ..
            } => {
                self.visit_pat_type_references(*pat);
                if let Some(ty) = type_annotation {
                    self.visit_type(*ty);
                }
            }
            HirStmt::For { pat, .. } => self.visit_pat_type_references(*pat),
            HirStmt::Assign { .. }
            | HirStmt::If(_)
            | HirStmt::Match(_)
            | HirStmt::While { .. }
            | HirStmt::Retry { .. }
            | HirStmt::Resume { .. }
            | HirStmt::Finish { .. }
            | HirStmt::Return { .. }
            | HirStmt::Break { .. }
            | HirStmt::Continue { .. }
            | HirStmt::Expr { .. }
            | HirStmt::Error { .. } => {}
        }
    }

    fn visit_expr_type_references(&mut self, expr: HirExprId) {
        let owner = self.hir.explicit_method_owners.get(&expr);
        self.encode("expr", (expr, self.hir.exprs.get(expr), owner));
        if let Some(&ty) = owner {
            self.visit_type(ty);
        }
        let Some(expr) = self.hir.exprs.get(expr) else {
            return;
        };
        match expr {
            HirExpr::Path(path) => {
                self.visit_alias(&path.resolution);
                // The solver follows HIR source aliases even when the path
                // index reports a module or import instead of a declaration.
                if let ResolveResult::Resolved(symbol) = path.resolution
                    && let Some(target) = self.hir.canonical_source_symbol(symbol)
                    && let Some(item) = symbol_source_item(target, self.hir)
                {
                    self.items.push(item);
                }
            }
            HirExpr::Match { arms, .. } => {
                for arm in arms {
                    self.visit_scope(arm.scope);
                    self.visit_pat_type_references(arm.pat);
                }
            }
            HirExpr::Limited { .. } => {}
            HirExpr::Reflect(reflection) => {
                for path in reflection.target.paths() {
                    self.push_path_source_item(path);
                }
                if let etas_hir::HirReflectTarget::SpecMethod { spec_args, .. } = &reflection.target
                {
                    for arg in spec_args {
                        self.visit_type(*arg);
                    }
                }
            }
            HirExpr::Record(record) => {
                for arg in &record.generic_args {
                    self.visit_generic_arg(arg);
                }
                for field in &record.fields {
                    if let etas_hir::HirFieldInit::Shorthand { resolution, .. } = field {
                        self.visit_alias(resolution);
                    }
                }
                if let Some(path) = &record.path {
                    self.push_path_source_item(path);
                }
            }
            HirExpr::Call { generic_args, .. } | HirExpr::MethodCall { generic_args, .. } => {
                for arg in generic_args {
                    self.visit_generic_arg(arg);
                }
            }
            HirExpr::SpecMethodCall { selection, .. } => {
                self.push_path_source_item(&selection.spec_path);
                for arg in &selection.spec_args {
                    self.visit_type(*arg);
                }
                for arg in &selection.generic_args {
                    self.visit_generic_arg(arg);
                }
            }
            HirExpr::Perform {
                action,
                generic_args,
                ..
            }
            | HirExpr::Infer {
                action,
                generic_args,
                ..
            } => {
                self.visit_effect(&action.effect);
                self.visit_alias(&action.action_symbol);
                for arg in generic_args {
                    self.visit_generic_arg(arg);
                }
            }
            HirExpr::Handler { handlers, .. } => {
                self.visit_handler_arms(handlers);
            }
            HirExpr::Handle { .. } => {}
            HirExpr::Lambda { params, scope, .. } => {
                self.visit_scope(*scope);
                for &id in params {
                    self.visit_symbol(id);
                }
            }
            HirExpr::Literal(_)
            | HirExpr::EmptyRecordOrMap { .. }
            | HirExpr::Tuple { .. }
            | HirExpr::Array { .. }
            | HirExpr::List { .. }
            | HirExpr::ListCons { .. }
            | HirExpr::EmptySequence { .. }
            | HirExpr::Map { .. }
            | HirExpr::Set { .. }
            | HirExpr::Range { .. }
            | HirExpr::StageCompose { .. }
            | HirExpr::Pipeline { .. }
            | HirExpr::Field { .. }
            | HirExpr::Index { .. }
            | HirExpr::Slice { .. }
            | HirExpr::Try { .. }
            | HirExpr::Unary { .. }
            | HirExpr::Binary { .. }
            | HirExpr::If { .. }
            | HirExpr::Block(_)
            | HirExpr::Error { .. } => {}
        }
    }

    fn visit_pat_type_references(&mut self, pat: HirPatId) {
        self.encode("pattern", (pat, self.hir.pats.get(pat)));
        let Some(pat) = self.hir.pats.get(pat) else {
            return;
        };
        match pat {
            HirPat::ListCons { head, tail, .. } => {
                self.visit_pat_type_references(*head);
                self.visit_pat_type_references(*tail);
            }
            HirPat::Tuple { elems, .. } => {
                for elem in elems {
                    self.visit_pat_type_references(*elem);
                }
            }
            HirPat::Record { path, fields, .. } => {
                if let Some(path) = path {
                    self.push_path_source_item(path);
                }
                for field in fields {
                    if let Some(pat) = field.pat {
                        self.visit_pat_type_references(pat);
                    }
                }
            }
            HirPat::Variant { path, args, .. } => {
                self.push_path_source_item(path);
                for arg in args {
                    self.visit_pat_type_references(*arg);
                }
            }
            HirPat::Binding { symbol, .. } => self.visit_symbol(*symbol),
            HirPat::EmptyList { .. }
            | HirPat::Wildcard { .. }
            | HirPat::Literal(_)
            | HirPat::Error { .. } => {}
        }
    }

    fn visit_handler_arms(&mut self, handlers: &[etas_hir::HirHandlerArmId]) {
        for handler in handlers {
            self.encode("handler", (handler, &self.hir.handler_arms[*handler]));
            let handler = &self.hir.handler_arms[*handler];
            self.visit_scope(handler.scope);
            self.visit_effect(&handler.action.effect);
            self.visit_alias(&handler.action.action_symbol);
            for arg in &handler.generic_args {
                self.visit_generic_arg(arg);
            }
            for pat in &handler.patterns {
                self.visit_pat_type_references(*pat);
            }
            if let Some(continuation) = handler.continuation {
                self.visit_pat_type_references(continuation);
            }
        }
    }

    fn visit_generic_arg(&mut self, arg: &etas_hir::HirGenericArg) {
        match arg {
            etas_hir::HirGenericArg::Type(ty) => self.visit_type(*ty),
            etas_hir::HirGenericArg::EffectRow(row) => self.visit_effect_row(row),
            etas_hir::HirGenericArg::Wildcard { .. } => {}
        }
    }

    fn visit_type(&mut self, ty: HirTypeId) {
        if !self.types.insert(ty) {
            return;
        }
        self.encode("type", (ty, self.hir.types.get(ty)));
        let Some(ty) = self.hir.types.get(ty) else {
            return;
        };
        match ty {
            HirType::Existential { bounds, .. } => self.visit_bounds(bounds),
            HirType::Handler {
                handled,
                produced,
                result,
                ..
            } => {
                self.visit_effect_row(handled);
                if let etas_hir::HirHandlerProducedEffects::Explicit(produced) = produced {
                    self.visit_effect_row(produced);
                }
                if let Some(result) = result {
                    self.visit_type(*result);
                }
            }
            HirType::Arrow {
                effect,
                input,
                output,
                ..
            } => {
                if let Some(effect) = effect {
                    self.visit_effect_row(effect);
                }
                self.visit_type(*input);
                self.visit_type(*output);
            }
            HirType::Path { path, args, .. } => {
                self.push_path_source_item(path);
                for arg in args {
                    self.visit_type(*arg);
                }
            }
            HirType::Record { fields, .. } => {
                for field in fields {
                    self.visit_symbol(field.symbol);
                    self.visit_type(field.ty);
                    for annotation in &field.annotations {
                        for argument in &annotation.args {
                            let (etas_hir::HirAnnotationArg::Positional { value, .. }
                            | etas_hir::HirAnnotationArg::Named { value, .. }) = argument;
                            self.visit_expr_type_references(*value);
                        }
                    }
                }
            }
            HirType::Tuple { elems, .. } => {
                for elem in elems {
                    self.visit_type(*elem);
                }
            }
            HirType::Array { element, .. } => self.visit_type(*element),
            HirType::Refined {
                base, predicate, ..
            } => {
                self.visit_type(*base);
                self.visit_expr_type_references(*predicate);
            }
            HirType::Metadata { .. } | HirType::Primitive { .. } | HirType::Error { .. } => {}
        }
    }

    fn visit_effect_row(&mut self, row: &etas_hir::HirEffectRow) {
        for effect in &row.effects {
            self.visit_effect(effect);
        }
        if let Some(tail) = &row.tail {
            self.push_path_source_item(tail);
        }
    }

    fn visit_effect(&mut self, effect: &etas_hir::HirEffectRef) {
        self.push_path_source_item(&effect.path);
        for arg in &effect.args {
            match arg {
                HirEffectArg::Type(ty) => self.visit_type(*ty),
                HirEffectArg::Path(path) => self.push_path_source_item(path),
                HirEffectArg::PatternBinding { bounds, .. } => self.visit_bounds(bounds),
                _ => {}
            }
        }
    }

    fn push_path_source_item(&mut self, path: &etas_hir::ResolvedPath) {
        self.visit_alias(&path.resolution);
        if let Some(item) = source_item_for_path(path, self.output, self.hir, self.item_bindings) {
            self.items.push(item);
        }
    }
}

fn source_item_for_expr_path(
    path: &crate::HirExprPathResolution,
    output: &ArtifactManifestInput<'_>,
    hir: &HirProgram,
    item_bindings: &crate::HirItemBindings,
) -> Option<HirItemId> {
    match &path.result {
        HirPathResolution::PartialImport {
            target: ImportTarget::Module(module),
            remaining,
            ..
        } if remaining.len() == 1 => {
            source_item_for_module_target_export(module, &remaining[0], output, item_bindings)
        }
        _ => source_item_for_resolution(&path.result, hir, item_bindings),
    }
}

fn source_item_for_resolution(
    resolution: &HirPathResolution,
    hir: &HirProgram,
    item_bindings: &crate::HirItemBindings,
) -> Option<HirItemId> {
    match resolution {
        HirPathResolution::DirectSymbol(symbol) => symbol_source_item(*symbol, hir),
        HirPathResolution::PartialSymbol { prefix, .. } => symbol_source_item(*prefix, hir),
        HirPathResolution::ExplicitImport { target }
        | HirPathResolution::PartialImport { target, .. }
        | HirPathResolution::WildcardImport { item: target, .. } => {
            import_target_source_item(target, item_bindings)
        }
        HirPathResolution::AmbiguousWildcard { .. }
        | HirPathResolution::PartiallyResolved { .. }
        | HirPathResolution::Unresolved => None,
    }
}

fn source_item_for_path(
    path: &etas_hir::ResolvedPath,
    output: &ArtifactManifestInput<'_>,
    hir: &HirProgram,
    item_bindings: &crate::HirItemBindings,
) -> Option<HirItemId> {
    match &path.resolution {
        ResolveResult::Resolved(symbol) => {
            if hir.symbols.get(*symbol).is_some_and(source_import_alias)
                && path.segments.len() == 1
                && let Some(name) = path.segments.first().map(|segment| segment.name.as_str())
                && let Some(target) =
                    explicit_import_target_for_name(output, path.span().source, name)
            {
                return import_target_source_item(target, item_bindings);
            }
            symbol_source_item(*symbol, hir)
        }
        ResolveResult::PartiallyResolved(partial) => {
            let prefix = partial.resolved_prefix?;
            if partial.resolved_segments == 1
                && hir.symbols.get(prefix).is_some_and(source_import_alias)
                && let Some(name) = path.segments.first().map(|segment| segment.name.as_str())
                && let Some(target) =
                    explicit_import_target_for_name(output, path.span().source, name)
            {
                return import_target_source_item(target, item_bindings);
            }
            symbol_source_item(prefix, hir)
        }
        ResolveResult::Unresolved => {
            let name = single_segment_path_name(path)?;
            source_item_for_unambiguous_wildcard_name(
                output,
                path.span().source,
                name,
                item_bindings,
            )
        }
        ResolveResult::Ambiguous(_) => None,
    }
}

fn single_segment_path_name(path: &etas_hir::ResolvedPath) -> Option<&str> {
    (path.segments.len() == 1).then(|| path.segments[0].name.as_str())
}

fn source_item_for_unambiguous_wildcard_name(
    output: &ArtifactManifestInput<'_>,
    source: SourceId,
    name: &str,
    item_bindings: &crate::HirItemBindings,
) -> Option<HirItemId> {
    let module = output.modules.as_ref()?.by_source.get(&source).copied()?;
    let part = output
        .modules
        .as_ref()?
        .parts
        .iter()
        .find_map(|(_, part)| (part.source == source).then_some(part.id))?;
    let mut items = output
        .resolved_imports
        .as_ref()?
        .wildcard_imports
        .iter()
        .filter(|import| {
            import.from == module
                && import.from_part == part
                && import.exported_names.iter().any(|export| export == name)
        })
        .filter_map(|import| {
            source_item_for_module_target_export(&import.target_module, name, output, item_bindings)
        })
        .collect::<Vec<_>>();
    items.sort_by_key(|item| item.0);
    items.dedup();
    match items.as_slice() {
        [item] => Some(*item),
        _ => None,
    }
}

fn source_item_for_module_target_export(
    target: &ResolvedModuleTarget,
    name: &str,
    output: &ArtifactManifestInput<'_>,
    item_bindings: &crate::HirItemBindings,
) -> Option<HirItemId> {
    let ResolvedModuleTarget::Source { module, .. } = target else {
        return None;
    };
    let item = output
        .modules
        .as_ref()?
        .modules
        .get(*module)?
        .visibility_exports
        .items
        .get(name)?;
    item_bindings.ast_to_hir.get(&item.item).copied()
}

fn explicit_import_target_for_name<'a>(
    output: &'a ArtifactManifestInput<'_>,
    source: SourceId,
    name: &str,
) -> Option<&'a ImportTarget> {
    let module = output.modules.as_ref()?.by_source.get(&source).copied()?;
    let part = output
        .modules
        .as_ref()?
        .parts
        .iter()
        .find_map(|(_, part)| (part.source == source).then_some(part.id))?;
    output
        .resolved_imports
        .as_ref()?
        .imports
        .iter()
        .find(|import| {
            import.from == module && import.from_part == part && import.local_name == name
        })
        .map(|import| &import.target)
}

fn symbol_source_item(symbol: etas_hir::SymbolId, hir: &HirProgram) -> Option<HirItemId> {
    match &hir.symbols.get(symbol)?.def {
        SymbolDef::Item { item } | SymbolDef::TopLevelLet { item, .. } => Some(*item),
        SymbolDef::EnumVariant { enum_item, .. } => Some(*enum_item),
        _ => None,
    }
}

fn source_import_alias(symbol: &etas_hir::Symbol) -> bool {
    matches!(
        &symbol.def,
        SymbolDef::ImportAlias {
            origin: etas_hir::ImportAliasOrigin::SourceImport,
            ..
        }
    )
}

fn import_target_source_item(
    target: &ImportTarget,
    item_bindings: &crate::HirItemBindings,
) -> Option<HirItemId> {
    let ImportTarget::SourceItem { item, .. } = target else {
        return None;
    };
    item_bindings.ast_to_hir.get(item).copied()
}

fn item_signature_fingerprint_parts(
    item: HirItemId,
    signature: &ItemSignature,
    store: &TypeStore,
) -> Result<Vec<String>, String> {
    let mut parts = vec![format!("item:{}", item.0)];
    match signature {
        ItemSignature::Flow(signature) => {
            parts.push("kind:flow".to_owned());
            parts.extend(type_list_parts("param", &signature.params, store)?);
            parts.push(format!(
                "output:{}",
                type_fingerprint_part(signature.output, store)?
            ));
            parts.push(effect_row_part(&signature.effects, store)?);
        }
        ItemSignature::Agent(signature) => {
            parts.push("kind:agent".to_owned());
            if let Some(state) = signature.state {
                parts.push(format!("state:{}", type_fingerprint_part(state, store)?));
            }
            parts.push(format!(
                "component:{}",
                type_fingerprint_part(signature.component, store)?
            ));
            let Some(signature) = signature.callable() else {
                parts.push("default-entry:none".into());
                return Ok(parts);
            };
            parts.push("default-entry:some".into());
            parts.extend(type_list_parts("input", &signature.params, store)?);
            parts.push(format!(
                "output:{}",
                type_fingerprint_part(signature.output, store)?
            ));
            parts.push(effect_row_part(&signature.effects, store)?);
        }
        ItemSignature::Tool(signature) => {
            parts.push("kind:tool".to_owned());
            parts.extend(type_list_parts("input", &signature.params, store)?);
            parts.push(format!(
                "output:{}",
                type_fingerprint_part(signature.output, store)?
            ));
            parts.push(effect_row_part(&signature.effects, store)?);
        }
        ItemSignature::TopLevelLet(signature) => {
            parts.push("kind:top_level_let".to_owned());
            parts.push(format!(
                "type:{}",
                type_fingerprint_part(signature.ty, store)?
            ));
        }
    }
    Ok(parts)
}

fn hir_item_signature_fingerprint_parts(
    item: HirItemId,
    hir_item: &HirItem,
    hir: &HirProgram,
) -> Result<Vec<String>, String> {
    let mut parts = vec![format!("item:{}", item.0)];
    let parameters = match hir_item {
        HirItem::TypeAlias(item) => item.type_params.as_slice(),
        HirItem::Type(item) => item.type_params.as_slice(),
        HirItem::Enum(item) => item.type_params.as_slice(),
        HirItem::Spec(item) => item.type_params.as_slice(),
        HirItem::Effect(item) => item.type_params.as_slice(),
        HirItem::Flow(item) => item.type_params.as_slice(),
        HirItem::Tool(item) => item.type_params.as_slice(),
        _ => &[],
    };
    parts.extend(generic_signature::parts(parameters, hir)?);
    match hir_item {
        HirItem::TypeAlias(item) => {
            parts.push("kind:type_alias".to_owned());
            parts.push(format!("symbol:{}", symbol_name(hir, item.symbol)));
            parts.push(format!(
                "target:{}",
                hir_type_signature_part(item.target, hir)
            ));
        }
        HirItem::Type(item) => {
            parts.push("kind:type".to_owned());
            parts.push(format!("symbol:{}", symbol_name(hir, item.symbol)));
            match item.body {
                etas_hir::HirTypeDeclBody::Bodyless => {
                    parts.push("body:bodyless".to_owned());
                }
                etas_hir::HirTypeDeclBody::Representation(ty) => {
                    parts.push(format!(
                        "representation:{}",
                        hir_type_signature_part(ty, hir)
                    ));
                }
                etas_hir::HirTypeDeclBody::Sequence { element, tail, .. } => {
                    parts.push(format!(
                        "sequence:[]|{}::{}",
                        hir_type_signature_part(element, hir),
                        hir_type_signature_part(tail, hir)
                    ));
                }
            }
        }
        HirItem::Enum(item) => {
            parts.push("kind:enum".to_owned());
            parts.push(format!("symbol:{}", symbol_name(hir, item.symbol)));
            for (index, variant) in item.variants.iter().enumerate() {
                parts.push(format!("variant_fields:{index}:{:?}", variant.field_names));
                parts.push(format!(
                    "variant:{index}:{}({})",
                    symbol_name(hir, variant.symbol),
                    variant
                        .fields
                        .iter()
                        .map(|field| hir_type_signature_part(*field, hir))
                        .collect::<Vec<_>>()
                        .join(",")
                ));
            }
        }
        HirItem::Effect(item) => {
            parts.push("kind:effect".to_owned());
            parts.push(format!("symbol:{}", symbol_name(hir, item.symbol)));
            if let Some(extends) = &item.extends {
                parts.push(format!("extends:{}", path_signature_part(&extends.path)));
            }
            for (index, action) in item.body.actions().iter().enumerate() {
                parts.extend(
                    generic_signature::parts(&action.type_params, hir)?
                        .into_iter()
                        .map(|part| format!("action:{index}:{part}")),
                );
                parts.push(format!(
                    "action:{index}:selectors:{:?}",
                    action.selector_params
                ));
                parts.push(format!(
                    "action:{index}:default:{:?}",
                    action
                        .default_handler_effects
                        .as_ref()
                        .map(|row| hir_effect_row_signature_part(row, hir))
                ));
                parts.push(format!(
                    "action:{index}:{}({})->{}",
                    symbol_name(hir, action.symbol),
                    action
                        .params
                        .iter()
                        .map(|param| symbol_declared_type_part(hir, *param))
                        .collect::<Vec<_>>()
                        .join(","),
                    hir_type_signature_part(action.return_type, hir)
                ));
            }
        }
        HirItem::Protocol(item) => {
            parts.push("kind:protocol".to_owned());
            parts.push(format!("symbol:{}", symbol_name(hir, item.symbol)));
            for (index, message) in item.messages.iter().enumerate() {
                parts.push(format!(
                    "message:{index}:{}->{}:{}",
                    path_signature_part(&message.from),
                    path_signature_part(&message.to),
                    hir_type_signature_part(message.payload, hir)
                ));
            }
        }
        HirItem::Spec(item) => {
            parts.push("kind:spec".to_owned());
            parts.push(format!("symbol:{}", symbol_name(hir, item.symbol)));
            if let Some(trace) = &item.trace {
                parts.push(format!(
                    "trace:{}",
                    hir_spec_expr_signature_part(trace, hir)
                ));
            }
            for (index, bound) in item.bounds.iter().enumerate() {
                parts.push(format!(
                    "super_spec:{index}:{}",
                    path_signature_part(&bound.path)
                ));
                parts.extend(bound.args.iter().enumerate().map(|(arg_index, ty)| {
                    format!(
                        "super_spec_arg:{index}:{arg_index}:{}",
                        hir_type_signature_part(*ty, hir)
                    )
                }));
            }
            if let Some(callable) = &item.callable {
                parts.push(format!(
                    "callable:{}=>{}:{}",
                    hir_type_signature_part(callable.input, hir),
                    hir_type_signature_part(callable.output, hir),
                    callable
                        .effects
                        .as_ref()
                        .map(|effects| hir_effect_row_signature_part(effects, hir))
                        .unwrap_or_else(|| "effects:none".to_owned())
                ));
            }
            for (index, item) in item.items.iter().enumerate() {
                match item {
                    etas_hir::HirSpecItem::FlowSignature(signature) => {
                        parts.extend(
                            generic_signature::parts(&signature.type_params, hir)?
                                .into_iter()
                                .map(|part| format!("method:{index}:{part}")),
                        );
                        parts.push(format!(
                            "flow_signature:{index}:{}({})->{}",
                            symbol_name(hir, signature.symbol),
                            signature
                                .params
                                .iter()
                                .map(|param| symbol_declared_type_part(hir, *param))
                                .collect::<Vec<_>>()
                                .join(","),
                            signature.return_type.map_or_else(
                                || "<infer>".to_owned(),
                                |ty| { hir_type_signature_part(ty, hir) }
                            )
                        ));
                    }
                    etas_hir::HirSpecItem::Error { span } => {
                        parts.push(format!("error_spec_item:{index}:{:?}", span.range.start));
                    }
                }
            }
        }
        HirItem::Impl(item) => {
            parts.push("kind:impl".to_owned());
            for member in &item.items {
                if let etas_hir::HirImplItem::Callable { item: method } = member {
                    parts.extend(hir_item_signature_fingerprint_parts(
                        *method,
                        &hir.items[*method],
                        hir,
                    )?);
                    if let HirItem::Flow(flow) = &hir.items[*method] {
                        parts.extend(
                            flow.params
                                .iter()
                                .map(|param| symbol_declared_type_part(hir, *param)),
                        );
                        if let Some(output) = flow.return_type {
                            parts.push(hir_type_signature_part(output, hir));
                        }
                        if let Some(row) = &flow.effects {
                            parts.push(hir_effect_row_signature_part(row, hir));
                        }
                        parts.extend(
                            flow.type_params
                                .iter()
                                .map(|param| format!("method-param:{:?}", hir.symbols.get(*param))),
                        );
                    }
                }
            }
            match &item.target {
                etas_hir::HirImplTarget::Agent { target, specs } => {
                    parts.push(format!("agent:{}", path_signature_part(target)));
                    for spec in specs {
                        parts.push(format!("spec:{}", path_signature_part(&spec.spec_path)));
                        parts.extend(
                            spec.spec_args
                                .iter()
                                .map(|ty| hir_type_signature_part(*ty, hir)),
                        );
                    }
                }
                etas_hir::HirImplTarget::Inherent { target, type_args } => {
                    parts.push(format!("target:{}", path_signature_part(target)));
                    parts.extend(type_args.iter().enumerate().map(|(index, ty)| {
                        format!("type_arg:{index}:{}", hir_type_signature_part(*ty, hir))
                    }));
                }
                etas_hir::HirImplTarget::SpecSatisfaction { specs, self_type } => {
                    for (spec_index, spec_ref) in specs.iter().enumerate() {
                        parts.push(format!(
                            "spec:{spec_index}:{}",
                            path_signature_part(&spec_ref.spec_path)
                        ));
                        parts.extend(spec_ref.spec_args.iter().enumerate().map(
                            |(arg_index, ty)| {
                                format!(
                                    "spec_arg:{spec_index}:{arg_index}:{}",
                                    hir_type_signature_part(*ty, hir)
                                )
                            },
                        ));
                    }
                    parts.push(format!("self:{}", hir_type_signature_part(*self_type, hir)));
                }
                etas_hir::HirImplTarget::Error => {
                    parts.push("target:<error>".to_owned());
                }
            }
        }
        HirItem::Flow(item) => {
            parts.push("kind:flow".to_owned());
            parts.push(format!("symbol:{}", symbol_name(hir, item.symbol)));
            push_declaration_conformance_signature_parts(
                &mut parts,
                "flow_conformance",
                &item.conformances,
                hir,
            );
        }
        HirItem::Agent(item) => {
            parts.push("kind:agent".to_owned());
            push_declaration_conformance_signature_parts(
                &mut parts,
                "agent_conformance",
                &item.conformances,
                hir,
            );
        }
        HirItem::Tool(item) => {
            parts.push("kind:tool".to_owned());
            push_declaration_conformance_signature_parts(
                &mut parts,
                "tool_conformance",
                &item.conformances,
                hir,
            );
        }
        HirItem::TopLevelLet(_) | HirItem::Error { .. } => {
            parts.push(format!("kind:{:?}", std::mem::discriminant(hir_item)));
        }
    }
    Ok(parts)
}

fn push_declaration_conformance_signature_parts(
    parts: &mut Vec<String>,
    label: &str,
    conformances: &[etas_hir::HirDeclarationConformance],
    hir: &HirProgram,
) {
    for (index, conformance) in conformances.iter().enumerate() {
        match &conformance.target {
            etas_hir::HirDeclarationConformanceTarget::Path(spec_ref) => {
                parts.push(format!(
                    "{label}:{index}:path:{}",
                    path_signature_part(&spec_ref.spec_path)
                ));
                parts.extend(
                    spec_ref
                        .spec_args
                        .iter()
                        .enumerate()
                        .map(|(arg_index, ty)| {
                            format!(
                                "{label}_arg:{index}:{arg_index}:{}",
                                hir_type_signature_part(*ty, hir)
                            )
                        }),
                );
            }
            etas_hir::HirDeclarationConformanceTarget::InlineTraceSpec(expr) => {
                parts.push(format!(
                    "{label}:{index}:inline:{}",
                    hir_spec_expr_signature_part(expr, hir)
                ));
            }
            etas_hir::HirDeclarationConformanceTarget::Error { span } => {
                parts.push(format!("{label}:{index}:error:{:?}", span.range.start));
            }
        }
    }
}

fn hir_spec_expr_signature_part(expr: &etas_hir::HirSpecExpr, hir: &HirProgram) -> String {
    match expr {
        etas_hir::HirSpecExpr::Atom(pattern) => {
            format!("atom({})", hir_effect_ref_signature_part(pattern, hir))
        }
        etas_hir::HirSpecExpr::Allow { pattern, .. } => {
            format!("allow({})", hir_effect_ref_signature_part(pattern, hir))
        }
        etas_hir::HirSpecExpr::Deny { pattern, .. } => {
            format!("deny({})", hir_effect_ref_signature_part(pattern, hir))
        }
        etas_hir::HirSpecExpr::And { lhs, rhs, .. } => format!(
            "and({},{})",
            hir_spec_expr_signature_part(lhs, hir),
            hir_spec_expr_signature_part(rhs, hir)
        ),
        etas_hir::HirSpecExpr::Or { lhs, rhs, .. } => format!(
            "or({},{})",
            hir_spec_expr_signature_part(lhs, hir),
            hir_spec_expr_signature_part(rhs, hir)
        ),
        etas_hir::HirSpecExpr::Before { before, after, .. } => format!(
            "before({},{})",
            hir_spec_expr_signature_part(before, hir),
            hir_spec_expr_signature_part(after, hir)
        ),
        etas_hir::HirSpecExpr::After { after, before, .. } => format!(
            "after({},{})",
            hir_spec_expr_signature_part(after, hir),
            hir_spec_expr_signature_part(before, hir)
        ),
    }
}

fn hir_type_signature_part(ty: HirTypeId, hir: &HirProgram) -> String {
    match hir.types.get(ty).expect("HIR type id should resolve") {
        HirType::Existential { bounds, .. } => {
            let mut bounds = bounds
                .iter()
                .map(|bound| {
                    format!(
                        "{}<{}>",
                        path_signature_part(&bound.path),
                        bound
                            .args
                            .iter()
                            .map(|argument| hir_type_signature_part(*argument, hir))
                            .collect::<Vec<_>>()
                            .join(",")
                    )
                })
                .collect::<Vec<_>>();
            bounds.sort();
            bounds.dedup();
            format!("existential<{}>", bounds.join("+"))
        }
        HirType::Handler {
            handled,
            produced,
            result,
            ..
        } => {
            let produced = match produced {
                etas_hir::HirHandlerProducedEffects::Infer => "produced:infer".to_owned(),
                etas_hir::HirHandlerProducedEffects::Explicit(row) => {
                    format!("produced:{}", hir_effect_row_signature_part(row, hir))
                }
            };
            let result = result
                .map(|result| hir_type_signature_part(result, hir))
                .unwrap_or_else(|| "result:none".to_owned());
            format!(
                "handler({})->{}:{}",
                hir_effect_row_signature_part(handled, hir),
                produced,
                result
            )
        }
        HirType::Arrow {
            effect,
            input,
            output,
            ..
        } => format!(
            "arrow({})->{}:{}",
            hir_type_signature_part(*input, hir),
            hir_type_signature_part(*output, hir),
            effect
                .as_ref()
                .map(|effect| hir_effect_row_signature_part(effect, hir))
                .unwrap_or_else(|| "effects:none".to_owned())
        ),
        HirType::Primitive { kind, .. } => format!("primitive:{kind:?}"),
        HirType::Path { path, args, .. } => format!(
            "path:{}<{}>",
            path_signature_part(path),
            args.iter()
                .map(|arg| hir_type_signature_part(*arg, hir))
                .collect::<Vec<_>>()
                .join(",")
        ),
        HirType::Record { fields, .. } => {
            let injections = fields
                .iter()
                .filter(|field| !field.annotations.is_empty())
                .map(|field| {
                    format!(
                        "{}:{}",
                        symbol_name(hir, field.symbol),
                        field
                            .annotations
                            .iter()
                            .map(|annotation| hir_field_annotation_signature_part(annotation, hir))
                            .collect::<Vec<_>>()
                            .join("+")
                    )
                })
                .collect::<Vec<_>>();
            let mut fields = fields
                .iter()
                .map(|field| {
                    format!(
                        "{}:{}",
                        symbol_name(hir, field.symbol),
                        hir_type_signature_part(field.ty, hir)
                    )
                })
                .collect::<Vec<_>>();
            fields.sort();
            let record = format!("record{{{}}}", fields.join(","));
            if injections.is_empty() {
                record
            } else {
                format!("{record}:defaults[{}]", injections.join(","))
            }
        }
        HirType::Tuple { elems, .. } => format!(
            "tuple({})",
            elems
                .iter()
                .map(|elem| hir_type_signature_part(*elem, hir))
                .collect::<Vec<_>>()
                .join(",")
        ),
        HirType::Array { element, .. } => {
            format!("array<{}>", hir_type_signature_part(*element, hir))
        }
        HirType::Refined { base, .. } => {
            format!("refined<{}>", hir_type_signature_part(*base, hir))
        }
        HirType::Metadata { ty, .. } => format!("imported:{ty:?}"),
        HirType::Error { .. } => "error".to_owned(),
    }
}

fn hir_field_annotation_signature_part(
    annotation: &etas_hir::HirAnnotation,
    hir: &HirProgram,
) -> String {
    let arguments = annotation
        .args
        .iter()
        .map(|argument| {
            let (etas_hir::HirAnnotationArg::Positional { value, .. }
            | etas_hir::HirAnnotationArg::Named { value, .. }) = argument;
            match &hir.exprs[*value] {
                HirExpr::Perform {
                    action,
                    generic_args,
                    ..
                } => {
                    let arguments = generic_args
                        .iter()
                        .map(|argument| match argument {
                            etas_hir::HirGenericArg::Type(ty) => hir_type_signature_part(*ty, hir),
                            etas_hir::HirGenericArg::EffectRow(row) => {
                                hir_effect_row_signature_part(row, hir)
                            }
                            etas_hir::HirGenericArg::Wildcard { .. } => "_".into(),
                        })
                        .collect::<Vec<_>>()
                        .join(",");
                    format!(
                        "{}.{}<{arguments}>",
                        hir_effect_ref_signature_part(&action.effect, hir),
                        action.action
                    )
                }
                _ => "invalid-provider".into(),
            }
        })
        .collect::<Vec<_>>()
        .join(",");
    format!("{}({arguments})", path_signature_part(&annotation.path))
}

fn hir_effect_row_signature_part(row: &etas_hir::HirEffectRow, hir: &HirProgram) -> String {
    let mut effects = row
        .effects
        .iter()
        .map(|effect| hir_effect_ref_signature_part(effect, hir))
        .collect::<Vec<_>>();
    effects.sort();
    format!("effects:{}", effects.join("|"))
}

fn hir_effect_ref_signature_part(effect: &etas_hir::HirEffectRef, hir: &HirProgram) -> String {
    format!(
        "{}<{}>",
        path_signature_part(&effect.path),
        effect
            .args
            .iter()
            .map(|arg| hir_effect_arg_signature_part(arg, hir))
            .collect::<Vec<_>>()
            .join(",")
    )
}

fn hir_effect_arg_signature_part(arg: &HirEffectArg, hir: &HirProgram) -> String {
    match arg {
        HirEffectArg::Type(ty) => format!("type:{}", hir_type_signature_part(*ty, hir)),
        HirEffectArg::Path(path) => format!("path:{}", path_signature_part(path)),
        HirEffectArg::PatternBinding { name, bounds, .. } => format!(
            "pattern:{name}:{}",
            bounds
                .iter()
                .map(|bound| format!(
                    "{}<{}>",
                    path_signature_part(&bound.path),
                    bound
                        .args
                        .iter()
                        .map(|ty| hir_type_signature_part(*ty, hir))
                        .collect::<Vec<_>>()
                        .join(",")
                ))
                .collect::<Vec<_>>()
                .join("+")
        ),
        HirEffectArg::Wildcard { .. } => "wildcard:_".to_owned(),
        HirEffectArg::String { value, .. } => format!("string:{value:?}"),
        HirEffectArg::Int { text, .. } => format!("int:{text}"),
    }
}

fn symbol_declared_type_part(hir: &HirProgram, symbol: etas_hir::SymbolId) -> String {
    hir.symbols
        .get(symbol)
        .and_then(|symbol| symbol.declared_type)
        .map(|ty| hir_type_signature_part(ty, hir))
        .unwrap_or_else(|| "unknown".to_owned())
}

fn symbol_name(hir: &HirProgram, symbol: etas_hir::SymbolId) -> String {
    hir.symbols
        .get(symbol)
        .map(|symbol| symbol.name.clone())
        .unwrap_or_else(|| format!("symbol:{}", symbol.0).into())
        .to_string()
}

fn path_signature_part(path: &etas_hir::ResolvedPath) -> String {
    path.segments
        .iter()
        .map(|segment| segment.name.as_str())
        .collect::<Vec<_>>()
        .join(".")
}

fn type_list_parts(
    prefix: &str,
    types: &[TypeId],
    store: &TypeStore,
) -> Result<Vec<String>, String> {
    types
        .iter()
        .enumerate()
        .map(|(index, ty)| {
            Ok(format!(
                "{prefix}:{index}:{}",
                type_fingerprint_part(*ty, store)?
            ))
        })
        .collect()
}

fn source_fingerprint(source: &CoreSourceFile) -> ArtifactFingerprint {
    let path = source
        .path
        .as_ref()
        .map(|path| path.to_string_lossy().to_string())
        .unwrap_or_default();
    fingerprint_text(&[&source.id.0.to_string(), &path, source.text.as_ref()])
}

fn source_set_fingerprint(sources: &SourceSet) -> ArtifactFingerprint {
    let mut parts = vec![
        sources.project_root.to_string_lossy().to_string(),
        sources.source_root.to_string_lossy().to_string(),
        sources.environment_fingerprint.clone(),
        sources.external_modules_fingerprint.clone(),
    ];
    for source in &sources.files {
        parts.push(source.id.0.to_string());
        parts.push(
            source
                .path
                .as_ref()
                .map(|path| path.to_string_lossy().to_string())
                .unwrap_or_default(),
        );
        parts.push(source.text.to_string());
        parts.push(format!("{:?}", source.kind));
    }
    let mut stable_keys = sources.stable_source_keys.iter().collect::<Vec<_>>();
    stable_keys.sort_by_key(|entry| (entry.source.0, entry.key));
    for entry in stable_keys {
        parts.push(format!(
            "stable-source:{}:{}",
            entry.source.0,
            entry.key.fingerprint()
        ));
    }
    let refs = parts.iter().map(String::as_str).collect::<Vec<_>>();
    fingerprint_text(&refs)
}

pub(in crate::session) fn diagnostic_sources(output: &ProjectOutput) -> Vec<SourceId> {
    diagnostic_source_ids(&output.diagnostics, &output.parsed_sources)
}

fn diagnostic_source_ids(
    diagnostics: &[etas_core::Diagnostic],
    parsed_sources: &[crate::ParsedSource],
) -> Vec<SourceId> {
    let mut sources = diagnostics
        .iter()
        .map(|diagnostic| diagnostic.primary.span.source)
        .collect::<Vec<_>>();
    sources.extend(parsed_sources.iter().map(|parsed| parsed.source));
    sources.sort_by_key(|source| source.0);
    sources.dedup();
    sources
}
