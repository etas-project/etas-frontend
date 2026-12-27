use std::{
    collections::{HashMap, HashSet},
    sync::Arc,
};

use etas_cache::{
    ArtifactFingerprint, ArtifactKey, ArtifactMeta, CachedArtifact, InvalidationReport,
    MemoryArtifactStore, ProjectRevision,
};
use etas_core::SourceId;
use etas_utils::PassControl;

use crate::artifact::{
    ArtifactDependencySummary, ArtifactReuseStatsSummary, BodyArtifactIdentityRecord,
    BodyArtifactReuseIndex, BodyArtifactReuseIndexRecord, BodyArtifactReuseKind, DiskCacheAccess,
    FRONTEND_ARTIFACT_SCHEMA_VERSION, FRONTEND_COMPILER_VERSION, FrontendArtifactDependency,
    FrontendArtifactKey, FrontendArtifactKind, FrontendArtifactManifest, FrontendArtifactRecord,
    FrontendUnitKey, ModuleImportExportSummary, PersistedFrontendArtifactDependency,
    SourceFingerprintSummary, cache_dependencies, fingerprint_text, frontend_artifact_meta,
    frontend_std_version,
};
use crate::incremental::{
    BodyArtifactIdentity, BodyArtifactReuseInput, CacheReuseReport, CachedEffectBodyArtifact,
    CachedTypeBodyArtifact, CheckRequest, CheckResponse, DiagnosticSet, SourceVersion,
    artifact_meta_matches,
};
use crate::pipeline::{
    FrontendPipelineRequest, FrontendPipelineRun, run_check_pipeline, run_controlled_check_pipeline,
};
use crate::{BODY_UNIT_KIND, ParsedSource, ProjectInput, ProjectOutput, SourceSet, UnitKind};

use super::snapshot::diagnostic_sources;
use super::source_state::source_set_from_input;
use super::store::FrontendArtifactStore;
use super::{FrontendSessionError, ProjectSemanticDelta, ProjectSemanticSnapshot, cache_error};

pub(crate) struct FrontendProjectState<S = MemoryArtifactStore>
where
    S: FrontendArtifactStore,
{
    pub(super) revision: ProjectRevision,
    pub(super) input: ProjectInput,
    pub(super) sources: SourceSet,
    pub(super) manifest: FrontendArtifactManifest,
    effect_revision: Option<super::effect_revision::Revision>,
    pub(super) last_good_snapshot: Option<ProjectSemanticSnapshot>,
    pub(super) source_versions: HashMap<SourceId, SourceVersion>,
    pub(super) store: S,
    pub(super) pending_changed_sources: Vec<SourceId>,
    pub(super) pending_project_wide_change: bool,
    pub(super) pending_pipeline_plan_change: bool,
    pub(super) pending_invalidation: InvalidationReport,
    pub(super) pending_body_artifact_reuse: BodyArtifactReuseInput,
    pub(super) pending_parsed_source_reuse: HashMap<SourceId, ParsedSource>,
    pub(super) std_version: String,
    pub(super) options_hash: String,
    pub(super) std_registry: Arc<etas_std::StdRegistry>,
    pub(super) standard_library: Option<super::StandardLibraryInput>,
}

#[derive(Clone, Copy)]
struct ArtifactWriteOptions {
    reuse: bool,
    disk: DiskCacheAccess,
    retain_memory: bool,
}

struct MetadataSummaryArtifact<T> {
    key: FrontendArtifactKey,
    fingerprint: ArtifactFingerprint,
    dependencies: Vec<FrontendArtifactDependency>,
    value: T,
}

impl<S: FrontendArtifactStore> super::FrontendSession<S> {
    /// Check a self-contained entry without opening a project revision.
    /// Keeps checked compiler facts and diagnostics, omitting reusable body
    /// artifacts, parsed-source and unit caches, snapshots, deltas and
    /// all session cache access. Read final type facts from the checked entry.
    pub fn check_entry_once(
        &self,
        input: ProjectInput,
        collect_timing: bool,
    ) -> Result<CheckResponse, FrontendSessionError> {
        self.check_entry(input, collect_timing, false, None)
    }

    /// One-shot input for the FIR backend. Only the checked entry owns HIR and
    /// effect facts. Syntax lookup and inference workspaces are retired before
    /// linking the SDK. Diagnostics and pass timings remain available.
    pub fn check_entry_for_fir(
        &self,
        input: ProjectInput,
        collect_timing: bool,
    ) -> Result<CheckResponse, FrontendSessionError> {
        self.check_entry(input, collect_timing, true, None)
    }

    /// The FIR entry path with a bounded cache for a previous source revision.
    /// Supply only a verified blob from a trusted build cache for this SDK.
    /// Source changes are expected. Incompatible snapshots are cache misses.
    pub fn check_entry_for_fir_incremental(
        &self,
        input: ProjectInput,
        collect_timing: bool,
        previous: Option<&[u8]>,
        persist: bool,
    ) -> Result<(CheckResponse, Option<Vec<u8>>), FrontendSessionError> {
        self.check_entry_for_fir_incremental_profiled(
            input,
            collect_timing,
            previous,
            persist,
            &etas_utils::ProfileHandle::disabled(),
        )
    }

    /// Like [Self::check_entry_for_fir_incremental], with cache phase counters.
    pub fn check_entry_for_fir_incremental_profiled(
        &self,
        input: ProjectInput,
        collect_timing: bool,
        previous: Option<&[u8]>,
        persist: bool,
        profile: &etas_utils::ProfileHandle,
    ) -> Result<(CheckResponse, Option<Vec<u8>>), FrontendSessionError> {
        let previous = previous.and_then(|bytes| crate::FirSnapshot::unpack(bytes, profile));
        let (response, next) = self.check_entry_with_snapshot(
            input,
            collect_timing,
            previous,
            persist,
            true,
            profile,
        )?;
        Ok((response, next.and_then(|snapshot| snapshot.pack(profile))))
    }

    /// Check an entry against an authenticated snapshot. The returned revision
    /// retains unchanged segments and is published only after backend success.
    pub fn check_entry_for_fir_snapshot(
        &self,
        input: ProjectInput,
        collect_timing: bool,
        previous: Option<crate::FirSnapshot>,
        persist: bool,
        profile: &etas_utils::ProfileHandle,
    ) -> Result<(CheckResponse, Option<crate::FirSnapshot>), FrontendSessionError> {
        // An exact source product is looked up before this entry. With one
        // file, a source edit always invalidates its entire parse record.
        let keep_parses = input.sources.len() > 1;
        self.check_entry_with_snapshot(
            input,
            collect_timing,
            previous,
            persist,
            keep_parses,
            profile,
        )
    }

    fn check_entry_with_snapshot(
        &self,
        input: ProjectInput,
        collect_timing: bool,
        previous: Option<crate::FirSnapshot>,
        persist: bool,
        keep_parses: bool,
        profile: &etas_utils::ProfileHandle,
    ) -> Result<(CheckResponse, Option<crate::FirSnapshot>), FrontendSessionError> {
        let cache = super::fir_cache::EntryCache::prepare(
            &input,
            &self.std_registry,
            previous,
            persist,
            keep_parses,
            profile,
        );
        let writer = cache.as_ref().and_then(|cache| cache.writer.clone());
        let response = self.check_entry(input, collect_timing, true, cache)?;
        let snapshot = if response.output.checked.is_some()
            && !response
                .diagnostics
                .diagnostics
                .iter()
                .any(|d| d.severity == etas_core::Severity::Error)
        {
            writer
                .and_then(Arc::into_inner)
                .and_then(|writer| writer.into_inner())
        } else {
            None
        };
        Ok((response, snapshot))
    }

    fn check_entry(
        &self,
        input: ProjectInput,
        collect_timing: bool,
        for_fir: bool,
        mut fir_cache: Option<super::fir_cache::EntryCache>,
    ) -> Result<CheckResponse, FrontendSessionError> {
        let before = self.memory_probe.map(|probe| probe.sample());
        let index_builds_before = etas_hir::HirTreeIndex::thread_build_count();
        let parsed_source_reuse = fir_cache
            .as_mut()
            .map(|cache| std::mem::take(&mut cache.parsed))
            .unwrap_or_default();
        let incremental = !parsed_source_reuse.is_empty()
            || fir_cache
                .as_ref()
                .is_some_and(|cache| cache.has_previous_bodies());
        let changed_sources = if incremental {
            input
                .sources
                .iter()
                .filter_map(|source| {
                    (!parsed_source_reuse.contains_key(&source.id)).then_some(source.id)
                })
                .collect()
        } else {
            Vec::new()
        };
        let run = run_check_pipeline(FrontendPipelineRequest {
            input,
            incremental,
            changed_sources,
            project_wide_change: false,
            pipeline_plan_change: false,
            body_artifact_reuse: BodyArtifactReuseInput::default(),
            parsed_source_reuse,
            check_scope: crate::CheckScope::EntryReachable,
            collect_body_artifacts: false,
            for_fir,
            effect_revision: None,
            fir_cache,
            collect_timing,
            std_registry: self.std_registry.clone(),
            standard_library: self.standard_library.clone(),
            memory_probe: self.memory_probe,
        });
        check_pipeline_failure(&run)?;
        Ok(CheckResponse {
            body_counts: run.body_counts,
            revision: ProjectRevision(0),
            diagnostics: DiagnosticSet {
                diagnostics: run.output.diagnostics.clone(),
            },
            snapshot: None,
            delta: None,
            cache: CacheReuseReport {
                reused_artifacts: run.reused_artifacts,
                ..Default::default()
            },
            output: run.output,
            pipeline_records: run.records,
            memory: super::CheckMemoryReport {
                before,
                after: self.memory_probe.map(|probe| probe.sample()),
                passes: run.memory_samples,
                hir_index_builds: etas_hir::HirTreeIndex::thread_build_count()
                    - index_builds_before,
                ..Default::default()
            },
        })
    }
}

fn check_pipeline_failure(run: &FrontendPipelineRun) -> Result<(), FrontendSessionError> {
    if let PassControl::Failed(failure) = &run.control
        && !run
            .output
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.severity == etas_core::Severity::Error)
    {
        return Err(FrontendSessionError::Pipeline(failure.message.clone()));
    }
    Ok(())
}

impl<S> FrontendProjectState<S>
where
    S: FrontendArtifactStore,
{
    pub(super) fn memory_usage(&self) -> super::ProjectMemoryUsage {
        // Both roots may share the same summaries and descriptor graphs.
        let mut visitor = etas_core::memory::MemoryVisitor::default();
        visitor.enqueue(&self.last_good_snapshot);
        visitor.enqueue(&self.effect_revision);
        super::ProjectMemoryUsage {
            cache: self.store.memory_usage(),
            retained_revision: self
                .last_good_snapshot
                .as_ref()
                .map(|snapshot| snapshot.revision),
            retained_revision_estimated_bytes: visitor.finish().estimated_bytes(),
        }
    }

    pub(super) fn new(
        input: ProjectInput,
        store: S,
        std_registry: Arc<etas_std::StdRegistry>,
        standard_library: Option<super::StandardLibraryInput>,
    ) -> Self {
        let sources = source_set_from_input(&input);
        let options_hash = input.options.canonical_options_fingerprint();
        let source_versions = input
            .sources
            .iter()
            .map(|source| (source.id, SourceVersion::default()))
            .collect();
        Self {
            revision: ProjectRevision(0),
            input,
            sources,
            manifest: FrontendArtifactManifest::new(),
            effect_revision: None,
            last_good_snapshot: None,
            source_versions,
            store,
            pending_changed_sources: Vec::new(),
            pending_project_wide_change: false,
            pending_pipeline_plan_change: false,
            pending_invalidation: InvalidationReport::default(),
            pending_body_artifact_reuse: BodyArtifactReuseInput::default(),
            pending_parsed_source_reuse: HashMap::new(),
            std_version: frontend_std_version(&std_registry),
            options_hash,
            std_registry,
            standard_library,
        }
    }

    pub(super) fn check_with_memory_probe(
        &mut self,
        request: CheckRequest,
        memory_probe: Option<super::FrontendMemoryProbe>,
        retain: &dyn Fn(&ProjectOutput) -> bool,
    ) -> Result<CheckResponse, FrontendSessionError> {
        self.check_with_pipeline(request, memory_probe, retain, run_check_pipeline)
    }

    pub(super) fn check_controlled_with_memory_probe(
        &mut self,
        request: CheckRequest,
        memory_probe: Option<super::FrontendMemoryProbe>,
        control: Arc<dyn etas_utils::PipelineExecutionControl>,
    ) -> Result<CheckResponse, FrontendSessionError> {
        self.check_with_pipeline(request, memory_probe, &|_| true, |request| {
            run_controlled_check_pipeline(request, Some(control))
        })
    }

    fn check_with_pipeline(
        &mut self,
        request: CheckRequest,
        memory_probe: Option<super::FrontendMemoryProbe>,
        retain: &dyn Fn(&ProjectOutput) -> bool,
        run_pipeline: impl FnOnce(FrontendPipelineRequest) -> FrontendPipelineRun,
    ) -> Result<CheckResponse, FrontendSessionError> {
        let memory_before = memory_probe.map(|probe| probe.sample());
        let cache_before = self.store.memory_usage();
        let index_builds_before = etas_hir::HirTreeIndex::thread_build_count();
        let incremental = request.incremental_enabled();
        let disk_artifact_access = request.disk_artifact_access;
        let disk_read_enabled = disk_artifact_access.can_read();
        let memory_reuse_enabled = request.memory_artifact_reuse_enabled();

        if incremental && disk_read_enabled {
            self.restore_cached_artifact_manifest(disk_artifact_access)?;
        }
        let project_wide_change = if incremental {
            std::mem::take(&mut self.pending_project_wide_change)
        } else {
            self.pending_project_wide_change = false;
            false
        };
        let pipeline_plan_change = if incremental {
            std::mem::take(&mut self.pending_pipeline_plan_change)
        } else {
            self.pending_pipeline_plan_change = false;
            false
        };
        let body_artifact_reuse = if incremental && memory_reuse_enabled && !project_wide_change {
            let pending = std::mem::take(&mut self.pending_body_artifact_reuse);
            if pending.is_empty() {
                self.cached_body_artifacts(disk_artifact_access)?
            } else {
                pending
            }
        } else {
            self.pending_body_artifact_reuse = BodyArtifactReuseInput::default();
            BodyArtifactReuseInput::default()
        };
        let parsed_source_reuse = if incremental && memory_reuse_enabled && !project_wide_change {
            let pending = std::mem::take(&mut self.pending_parsed_source_reuse);
            if pending.is_empty() {
                self.cached_parsed_sources(&self.pending_changed_sources, disk_artifact_access)?
            } else {
                pending
            }
        } else {
            self.pending_parsed_source_reuse.clear();
            HashMap::new()
        };
        let revision = (memory_reuse_enabled
            && request.retention != crate::CheckRetention::OneShot)
            .then(|| {
                Arc::new(super::effect_revision::Session {
                    previous: if incremental && !project_wide_change && !pipeline_plan_change {
                        self.effect_revision.clone()
                    } else {
                        None
                    },
                    ..Default::default()
                })
            });
        let pipeline_run = run_pipeline(FrontendPipelineRequest {
            input: self.input.clone(),
            incremental,
            changed_sources: self.pending_changed_sources.clone(),
            project_wide_change,
            pipeline_plan_change,
            body_artifact_reuse,
            parsed_source_reuse,
            check_scope: request.scope,
            collect_body_artifacts: true,
            for_fir: false,
            effect_revision: revision.clone(),
            fir_cache: None,
            collect_timing: request.collect_pipeline_timing,
            std_registry: self.std_registry.clone(),
            standard_library: self.standard_library.clone(),
            memory_probe,
        });
        check_pipeline_failure(&pipeline_run)?;
        let output = pipeline_run.output;
        let diagnostics = DiagnosticSet {
            diagnostics: output.diagnostics.clone(),
        };
        let changed_sources = std::mem::take(&mut self.pending_changed_sources);
        let invalidation = std::mem::take(&mut self.pending_invalidation);
        let retain = request.retention != crate::CheckRetention::OneShot && retain(&output);
        let persist = request.retention == crate::CheckRetention::PersistFinalRevision
            && disk_artifact_access.can_write();
        let snapshot = (retain || request.snapshot_detail.includes_snapshot())
            .then(|| ProjectSemanticSnapshot::from_output(self.revision, &output))
            .flatten();

        self.manifest = FrontendArtifactManifest::from_output(self.revision, &output)
            .map_err(FrontendSessionError::Pipeline)?;
        let mut cache = if retain || persist {
            self.store_project_artifacts(
                &output,
                ArtifactWriteOptions {
                    reuse: memory_reuse_enabled && incremental && !project_wide_change,
                    disk: disk_artifact_access,
                    retain_memory: retain,
                },
            )?
        } else {
            CacheReuseReport::default()
        };
        cache.record_reused_many(pipeline_run.reused_artifacts);
        let delta = Some(ProjectSemanticDelta::from_check(
            changed_sources.clone(),
            &output,
            &invalidation,
            &cache,
        ));
        if retain && let Some(snapshot) = &snapshot {
            self.effect_revision = revision.and_then(|r| r.next.get().cloned());
            self.last_good_snapshot = Some(snapshot.clone());
        }
        let response_snapshot = request
            .snapshot_detail
            .includes_snapshot()
            .then_some(snapshot)
            .flatten();

        let usage = self.memory_usage();
        Ok(CheckResponse {
            body_counts: pipeline_run.body_counts,
            revision: self.revision,
            diagnostics,
            snapshot: response_snapshot,
            delta,
            cache,
            output,
            pipeline_records: pipeline_run.records,
            memory: super::CheckMemoryReport {
                before: memory_before,
                after: memory_probe.map(|probe| probe.sample()),
                passes: pipeline_run.memory_samples,
                hir_index_builds: etas_hir::HirTreeIndex::thread_build_count()
                    - index_builds_before,
                retained_revision: usage.retained_revision,
                retained_revision_estimated_bytes: usage.retained_revision_estimated_bytes,
                cache_before,
                cache_after: usage.cache,
            },
        })
    }

    pub(super) fn cached_body_artifacts(
        &self,
        disk_artifact_access: DiskCacheAccess,
    ) -> Result<BodyArtifactReuseInput, FrontendSessionError> {
        let Some(snapshot) = self.last_good_snapshot.as_ref() else {
            return self.cached_body_artifacts_from_index(disk_artifact_access);
        };
        let mut type_outputs = Vec::new();
        let mut effect_outputs = Vec::new();
        for record in self.manifest.records.iter().filter(|record| {
            matches!(
                record.key.kind,
                FrontendArtifactKind::TypeFacts | FrontendArtifactKind::EffectFacts
            )
        }) {
            let FrontendUnitKey::Unit(unit) = &record.key.unit else {
                continue;
            };
            if unit.kind != BODY_UNIT_KIND {
                continue;
            }
            let unit_id = etas_frontend_unit_id(unit.id);
            let Some(identity) =
                BodyArtifactIdentity::for_unit(unit_id, &snapshot.units, &snapshot.sources)
            else {
                continue;
            };
            let cache_key = record.key.to_cache_key();
            match record.key.kind {
                FrontendArtifactKind::TypeFacts => {
                    let expected = self.meta_for_record(record);
                    if !self.artifact_is_reusable(&cache_key, &expected, disk_artifact_access)? {
                        continue;
                    }
                    let Some(artifact) = self
                        .store
                        .get_with_disk_access::<std::sync::Arc<etas_types::BodyTypeOutput>>(
                            &cache_key,
                            disk_artifact_access,
                        )
                        .map_err(cache_error)?
                    else {
                        continue;
                    };
                    type_outputs.push(CachedTypeBodyArtifact {
                        unit: unit_id,
                        cache_key,
                        identity,
                        dependencies: record.dependencies.clone(),
                        output: artifact.value,
                    });
                }
                FrontendArtifactKind::EffectFacts => {
                    let expected = self.meta_for_record(record);
                    if !self.artifact_is_reusable(&cache_key, &expected, disk_artifact_access)? {
                        continue;
                    }
                    let Some(_) = self
                        .store
                        .get_with_disk_access::<std::sync::Arc<etas_effects::BodyEffectOutput>>(
                            &cache_key,
                            disk_artifact_access,
                        )
                        .map_err(cache_error)?
                    else {
                        continue;
                    };
                    effect_outputs.push(CachedEffectBodyArtifact {
                        unit: unit_id,
                        cache_key,
                        identity,
                        dependencies: record.dependencies.clone(),
                    });
                }
                _ => {}
            }
        }
        Ok(BodyArtifactReuseInput {
            type_outputs,
            effect_outputs,
        })
    }

    fn cached_body_artifacts_from_index(
        &self,
        disk_artifact_access: DiskCacheAccess,
    ) -> Result<BodyArtifactReuseInput, FrontendSessionError> {
        let Some(index) = self.load_body_artifact_reuse_index(disk_artifact_access)? else {
            return Ok(BodyArtifactReuseInput::default());
        };
        let mut type_outputs = Vec::new();
        let mut effect_outputs = Vec::new();
        for record in &index.records {
            let Some(dependencies) = record.frontend_dependencies() else {
                return Err(FrontendSessionError::Cache(
                    "persisted body artifact reuse index contains an unsupported unit key"
                        .to_owned(),
                ));
            };
            let cache_key = record.artifact_key();
            let expected = self.meta_for_body_index_record(record, &dependencies);
            if !self.artifact_is_reusable(&cache_key, &expected, disk_artifact_access)? {
                continue;
            }
            let identity = BodyArtifactIdentity {
                source: SourceId(record.identity.source),
                item_index: record.identity.item_index,
                item_kind: record.identity.item_kind,
                impl_member: record.identity.impl_member,
                text: record.identity.text.clone(),
            };
            let unit = etas_frontend_unit_id(u64::from(record.unit));
            match record.kind {
                BodyArtifactReuseKind::TypeFacts => {
                    let Some(artifact) = self
                        .store
                        .get_with_disk_access::<std::sync::Arc<etas_types::BodyTypeOutput>>(
                            &cache_key,
                            disk_artifact_access,
                        )
                        .map_err(cache_error)?
                    else {
                        continue;
                    };
                    type_outputs.push(CachedTypeBodyArtifact {
                        unit,
                        cache_key,
                        identity,
                        dependencies,
                        output: artifact.value,
                    });
                }
                BodyArtifactReuseKind::EffectFacts => {
                    let Some(_) = self
                        .store
                        .get_with_disk_access::<std::sync::Arc<etas_effects::BodyEffectOutput>>(
                            &cache_key,
                            disk_artifact_access,
                        )
                        .map_err(cache_error)?
                    else {
                        continue;
                    };
                    effect_outputs.push(CachedEffectBodyArtifact {
                        unit,
                        cache_key,
                        identity,
                        dependencies,
                    });
                }
            }
        }
        Ok(BodyArtifactReuseInput {
            type_outputs,
            effect_outputs,
        })
    }

    pub(super) fn cached_parsed_sources(
        &self,
        changed_sources: &[SourceId],
        disk_artifact_access: DiskCacheAccess,
    ) -> Result<HashMap<SourceId, ParsedSource>, FrontendSessionError> {
        let changed = changed_sources.iter().copied().collect::<HashSet<_>>();
        let mut parsed_sources = HashMap::new();
        for source in &self.input.sources {
            if changed.contains(&source.id) {
                continue;
            }
            let key = FrontendArtifactKey::source(FrontendArtifactKind::ParsedSource, source.id);
            let Some(record) = self.manifest.get(&key) else {
                continue;
            };
            let cache_key = key.to_cache_key();
            let expected = self.meta_for_record(record);
            if !self.artifact_is_reusable(&cache_key, &expected, disk_artifact_access)? {
                continue;
            }
            let Some(artifact) = self
                .store
                .get_with_disk_access::<ParsedSource>(&cache_key, disk_artifact_access)
                .map_err(cache_error)?
            else {
                continue;
            };
            parsed_sources.insert(source.id, artifact.value);
        }
        Ok(parsed_sources)
    }

    fn store_project_artifacts(
        &mut self,
        output: &ProjectOutput,
        writes: ArtifactWriteOptions,
    ) -> Result<CacheReuseReport, FrontendSessionError> {
        let mut cache = CacheReuseReport::default();
        self.put_artifact(
            FrontendArtifactKey::project(FrontendArtifactKind::ParsedSourceSet),
            output.parsed_sources.clone(),
            writes,
            &mut cache,
        )?;
        if let Some(sources) = output.sources.clone() {
            self.put_artifact(
                FrontendArtifactKey::project(FrontendArtifactKind::SourceSet),
                sources,
                writes,
                &mut cache,
            )?;
        }
        if let Some(modules) = output.modules.clone() {
            self.put_artifact(
                FrontendArtifactKey::project(FrontendArtifactKind::ModuleIndex),
                modules,
                writes,
                &mut cache,
            )?;
        }
        if let Some(units) = output.units.clone() {
            self.put_artifact(
                FrontendArtifactKey::project(FrontendArtifactKind::UnitTree),
                units,
                writes,
                &mut cache,
            )?;
        }
        if let Some(import_graph) = output.import_graph.clone() {
            self.put_artifact(
                FrontendArtifactKey::project(FrontendArtifactKind::ImportGraph),
                import_graph,
                writes,
                &mut cache,
            )?;
        }
        if let Some(module_topo_order) = output.module_topo_order.clone() {
            self.put_artifact(
                FrontendArtifactKey::project(FrontendArtifactKind::ModuleTopoOrder),
                module_topo_order,
                writes,
                &mut cache,
            )?;
        }
        if let Some(affected_modules) = output.affected_modules.clone() {
            self.put_artifact(
                FrontendArtifactKey::project(FrontendArtifactKind::AffectedModuleSet),
                affected_modules,
                writes,
                &mut cache,
            )?;
        }
        if let Some(hir) = output.hir.clone() {
            self.put_artifact(
                FrontendArtifactKey::project(FrontendArtifactKind::HirProgram),
                hir,
                writes,
                &mut cache,
            )?;
        }
        if let Some(resolved_imports) = output.resolved_imports.clone() {
            self.put_artifact(
                FrontendArtifactKey::project(FrontendArtifactKind::ResolvedImports),
                resolved_imports,
                writes,
                &mut cache,
            )?;
        }
        if let Some(resolved_paths) = output.resolved_paths.clone() {
            self.put_artifact(
                FrontendArtifactKey::project(FrontendArtifactKind::ResolvedPaths),
                resolved_paths,
                writes,
                &mut cache,
            )?;
        }
        if let Some(signature_types) = output.signature_types.clone() {
            self.put_artifact(
                FrontendArtifactKey::project(FrontendArtifactKind::SignatureFacts),
                signature_types,
                writes,
                &mut cache,
            )?;
        }
        if let Some(signature_types) = output.signature_types.as_ref() {
            let mut items = signature_types
                .facts
                .item_signatures
                .keys()
                .copied()
                .collect::<Vec<_>>();
            items.sort_by_key(|item| item.0);
            for item in items {
                let Some(signature) = signature_types.facts.item_signatures.get(&item).cloned()
                else {
                    continue;
                };
                self.put_artifact(
                    FrontendArtifactKey::item(FrontendArtifactKind::SignatureFacts, item),
                    signature,
                    writes,
                    &mut cache,
                )?;
            }
        }
        if let Some(top_level_lets) = output.top_level_lets.clone() {
            self.put_artifact(
                FrontendArtifactKey::project(FrontendArtifactKind::TopLevelLetFacts),
                top_level_lets,
                writes,
                &mut cache,
            )?;
        }
        if let (Some(units), Some(sources)) = (&output.units, &output.sources) {
            let mut body_units = units
                .nodes
                .iter()
                .filter_map(|(unit, node)| (node.kind == UnitKind::Body).then_some(unit))
                .collect::<Vec<_>>();
            body_units.sort_by_key(|unit| unit.0);
            for unit in body_units {
                let Some(identity) = BodyArtifactIdentity::for_unit(unit, units, sources) else {
                    continue;
                };
                self.put_artifact(
                    FrontendArtifactKey::unit(
                        FrontendArtifactKind::HirBody,
                        etas_utils::UnitKey::new(BODY_UNIT_KIND, unit.0 as u64),
                    ),
                    identity,
                    writes,
                    &mut cache,
                )?;
            }
        }
        let mut type_body_units = output.type_body_outputs.keys().copied().collect::<Vec<_>>();
        type_body_units.sort_by_key(|unit| unit.0);
        for unit in type_body_units {
            let Some(types) = output.type_body_outputs.get(&unit).cloned() else {
                continue;
            };
            self.put_artifact(
                FrontendArtifactKey::unit(
                    FrontendArtifactKind::TypeFacts,
                    etas_utils::UnitKey::new(BODY_UNIT_KIND, unit.0 as u64),
                ),
                types,
                writes,
                &mut cache,
            )?;
        }
        if let Some(types) = output.types.clone() {
            self.put_artifact(
                FrontendArtifactKey::project(FrontendArtifactKind::TypeFacts),
                types,
                writes,
                &mut cache,
            )?;
        }
        let mut effect_body_units = output
            .effect_body_outputs
            .keys()
            .copied()
            .collect::<Vec<_>>();
        effect_body_units.sort_by_key(|unit| unit.0);
        for unit in effect_body_units {
            let Some(effects) = output.effect_body_outputs.get(&unit).cloned() else {
                continue;
            };
            self.put_artifact(
                FrontendArtifactKey::unit(
                    FrontendArtifactKind::EffectFacts,
                    etas_utils::UnitKey::new(BODY_UNIT_KIND, unit.0 as u64),
                ),
                effects,
                writes,
                &mut cache,
            )?;
        }
        if let Some(artifacts) = output.effect_pipeline_artifacts.clone() {
            self.put_artifact(
                FrontendArtifactKey::project(FrontendArtifactKind::EffectPipelineArtifacts),
                artifacts,
                writes,
                &mut cache,
            )?;
        }
        if let Some(effects) = output.effects.clone() {
            self.put_artifact(
                FrontendArtifactKey::project(FrontendArtifactKind::EffectFacts),
                effects,
                writes,
                &mut cache,
            )?;
        }
        if let Some(entry) = output.entry.clone() {
            self.put_artifact(
                FrontendArtifactKey::project(FrontendArtifactKind::ProjectEntry),
                entry,
                writes,
                &mut cache,
            )?;
        }
        if let Some(reachability) = output.reachability.clone() {
            self.put_artifact(
                FrontendArtifactKey::project(FrontendArtifactKind::ReachabilityFacts),
                reachability,
                writes,
                &mut cache,
            )?;
        }
        if let Some(checked) = output.checked.clone() {
            self.put_artifact(
                FrontendArtifactKey::project(FrontendArtifactKind::CheckedProject),
                checked,
                writes,
                &mut cache,
            )?;
        }
        for parsed in &output.parsed_sources {
            self.put_artifact(
                FrontendArtifactKey::source(FrontendArtifactKind::ParsedSource, parsed.source),
                parsed.clone(),
                writes,
                &mut cache,
            )?;
        }
        for source in diagnostic_sources(output) {
            self.put_artifact(
                FrontendArtifactKey::source(FrontendArtifactKind::Diagnostics, source),
                DiagnosticSet {
                    diagnostics: output
                        .diagnostics
                        .iter()
                        .filter(|diagnostic| diagnostic.primary.span.source == source)
                        .cloned()
                        .collect(),
                },
                writes,
                &mut cache,
            )?;
        }
        self.put_body_artifact_reuse_index(output, writes.reuse, writes.disk, &mut cache)?;
        self.put_metadata_summaries(output, writes.reuse, writes.disk, &mut cache)?;
        self.put_frontend_artifact_manifest(writes.reuse, writes.disk, &mut cache)?;
        Ok(cache)
    }

    fn put_artifact<T: Clone + etas_core::memory::RetainedSize + 'static>(
        &mut self,
        key: FrontendArtifactKey,
        value: T,
        writes: ArtifactWriteOptions,
        cache: &mut CacheReuseReport,
    ) -> Result<(), FrontendSessionError> {
        let memory_only = crate::artifact::persistence_class(&key)
            == crate::artifact::PersistenceClass::MemoryOnly;
        if memory_only && !writes.retain_memory {
            return Ok(());
        }
        let cache_key = key.to_cache_key();
        let fingerprint = self
            .manifest
            .get(&key)
            .map(|record| record.fingerprint)
            .unwrap_or_else(|| fingerprint_text(&[cache_key.to_string().as_str()]));
        let meta = self
            .manifest
            .get(&key)
            .map(|record| self.meta_for_record(record))
            .unwrap_or_else(|| {
                ArtifactMeta::new(
                    self.revision,
                    fingerprint,
                    FRONTEND_COMPILER_VERSION,
                    FRONTEND_ARTIFACT_SCHEMA_VERSION,
                )
                .with_std_version(&self.std_version)
                .with_options_hash(&self.options_hash)
            });
        // Rebuilt memory views must point at the current shared graph. A matching
        // fingerprint does not mean the old allocation is shared with this output.
        let refresh_memory_view = key.unit == FrontendUnitKey::Project && memory_only;
        if !refresh_memory_view
            && writes.reuse
            && self.artifact_is_reusable(&cache_key, &meta, writes.disk)?
        {
            cache.record_reused(cache_key);
            return Ok(());
        }
        let status = self
            .store
            .put_with_disk_access(
                CachedArtifact {
                    key: cache_key.clone(),
                    meta,
                    value,
                },
                writes.disk,
            )
            .map_err(cache_error)?;
        cache.record_put(cache_key, status);
        Ok(())
    }

    fn put_metadata_summaries(
        &mut self,
        output: &ProjectOutput,
        reuse_enabled: bool,
        disk_artifact_access: DiskCacheAccess,
        cache: &mut CacheReuseReport,
    ) -> Result<(), FrontendSessionError> {
        if let Some(sources) = output.sources.as_ref() {
            let summary = SourceFingerprintSummary::from_sources(sources);
            let dependencies = self.summary_dependencies([FrontendArtifactKey::project(
                FrontendArtifactKind::SourceSet,
            )]);
            self.put_metadata_summary(
                MetadataSummaryArtifact {
                    key: FrontendArtifactKey::project(
                        FrontendArtifactKind::SourceFingerprintSummary,
                    ),
                    fingerprint: summary.fingerprint(),
                    dependencies,
                    value: summary,
                },
                reuse_enabled,
                disk_artifact_access,
                cache,
            )?;
        }

        if let Some(modules) = output.modules.as_ref() {
            let summary =
                ModuleImportExportSummary::from_project(modules, output.import_graph.as_deref());
            let dependencies = self.summary_dependencies([
                FrontendArtifactKey::project(FrontendArtifactKind::ModuleIndex),
                FrontendArtifactKey::project(FrontendArtifactKind::ImportGraph),
            ]);
            self.put_metadata_summary(
                MetadataSummaryArtifact {
                    key: FrontendArtifactKey::project(
                        FrontendArtifactKind::ModuleImportExportSummary,
                    ),
                    fingerprint: summary.fingerprint(),
                    dependencies,
                    value: summary,
                },
                reuse_enabled,
                disk_artifact_access,
                cache,
            )?;
        }

        if !self.manifest.is_empty() {
            let summary = ArtifactDependencySummary::from_manifest(&self.manifest);
            let dependencies = self
                .manifest
                .cache_keys()
                .filter_map(|key| FrontendArtifactKey::from_cache_key(&key))
                .filter_map(|key| self.summary_dependency(key))
                .collect::<Vec<_>>();
            self.put_metadata_summary(
                MetadataSummaryArtifact {
                    key: FrontendArtifactKey::project(
                        FrontendArtifactKind::ArtifactDependencySummary,
                    ),
                    fingerprint: summary.fingerprint(),
                    dependencies,
                    value: summary,
                },
                reuse_enabled,
                disk_artifact_access,
                cache,
            )?;
        }

        let reuse_summary = ArtifactReuseStatsSummary::from_keys(
            cache.reused_artifacts.clone(),
            cache.stored_artifacts.clone(),
        );
        let dependencies = cache
            .reused_artifacts
            .iter()
            .chain(cache.stored_artifacts.iter())
            .filter_map(FrontendArtifactKey::from_cache_key)
            .filter_map(|key| self.summary_dependency(key))
            .collect::<Vec<_>>();
        self.put_metadata_summary(
            MetadataSummaryArtifact {
                key: FrontendArtifactKey::project(FrontendArtifactKind::ArtifactReuseStats),
                fingerprint: reuse_summary.fingerprint(),
                dependencies,
                value: reuse_summary,
            },
            reuse_enabled,
            disk_artifact_access,
            cache,
        )?;
        Ok(())
    }

    fn put_metadata_summary<T: Clone + etas_core::memory::RetainedSize + 'static>(
        &mut self,
        artifact: MetadataSummaryArtifact<T>,
        reuse_enabled: bool,
        disk_artifact_access: DiskCacheAccess,
        cache: &mut CacheReuseReport,
    ) -> Result<(), FrontendSessionError> {
        let record = FrontendArtifactRecord {
            key: artifact.key.clone(),
            revision: self.revision,
            fingerprint: artifact.fingerprint,
            dependencies: artifact.dependencies,
            diagnostics: Vec::new(),
        };
        self.manifest.record(record.clone());
        let cache_key = artifact.key.to_cache_key();
        let meta = self.meta_for_record(&record);
        if reuse_enabled && self.artifact_is_reusable(&cache_key, &meta, disk_artifact_access)? {
            cache.record_reused(cache_key);
            return Ok(());
        }
        let status = self
            .store
            .put_with_disk_access(
                CachedArtifact {
                    key: cache_key.clone(),
                    meta,
                    value: artifact.value,
                },
                disk_artifact_access,
            )
            .map_err(cache_error)?;
        cache.record_put(cache_key, status);
        Ok(())
    }

    fn summary_dependencies(
        &self,
        keys: impl IntoIterator<Item = FrontendArtifactKey>,
    ) -> Vec<FrontendArtifactDependency> {
        keys.into_iter()
            .filter_map(|key| self.summary_dependency(key))
            .collect()
    }

    fn summary_dependency(&self, key: FrontendArtifactKey) -> Option<FrontendArtifactDependency> {
        self.manifest
            .get(&key)
            .map(|record| FrontendArtifactDependency {
                key,
                fingerprint: Some(record.fingerprint),
            })
    }

    fn meta_for_record(&self, record: &FrontendArtifactRecord) -> ArtifactMeta {
        frontend_artifact_meta(
            self.revision,
            record.fingerprint,
            &self.std_version,
            &self.options_hash,
        )
        .with_dependencies(cache_dependencies(&record.dependencies))
    }

    fn meta_for_body_index_record(
        &self,
        record: &BodyArtifactReuseIndexRecord,
        dependencies: &[crate::artifact::FrontendArtifactDependency],
    ) -> ArtifactMeta {
        frontend_artifact_meta(
            record.project_revision(),
            record.artifact_fingerprint(),
            &self.std_version,
            &self.options_hash,
        )
        .with_dependencies(cache_dependencies(dependencies))
    }

    fn artifact_is_reusable(
        &self,
        key: &ArtifactKey,
        expected: &ArtifactMeta,
        disk_artifact_access: DiskCacheAccess,
    ) -> Result<bool, FrontendSessionError> {
        let Some(stored) = self
            .store
            .meta_with_disk_access(key, disk_artifact_access)
            .map_err(cache_error)?
        else {
            return Ok(false);
        };
        Ok(artifact_meta_matches(&stored, expected))
    }

    fn put_body_artifact_reuse_index(
        &mut self,
        output: &ProjectOutput,
        reuse_enabled: bool,
        disk_artifact_access: DiskCacheAccess,
        cache: &mut CacheReuseReport,
    ) -> Result<(), FrontendSessionError> {
        let index = self.body_artifact_reuse_index(output);
        if index.is_empty() {
            return Ok(());
        }
        let key = FrontendArtifactKey::project(FrontendArtifactKind::BodyArtifactReuseIndex)
            .to_cache_key();
        let meta = frontend_artifact_meta(
            self.revision,
            index.fingerprint(),
            &self.std_version,
            &self.options_hash,
        )
        .with_dependencies(index.dependencies());
        if reuse_enabled && self.artifact_is_reusable(&key, &meta, disk_artifact_access)? {
            cache.record_reused(key);
            return Ok(());
        }
        let status = self
            .store
            .put_with_disk_access(
                CachedArtifact {
                    key: key.clone(),
                    meta,
                    value: index,
                },
                disk_artifact_access,
            )
            .map_err(cache_error)?;
        cache.record_put(key, status);
        Ok(())
    }

    fn put_frontend_artifact_manifest(
        &mut self,
        reuse_enabled: bool,
        disk_artifact_access: DiskCacheAccess,
        cache: &mut CacheReuseReport,
    ) -> Result<(), FrontendSessionError> {
        if self.manifest.is_empty() {
            return Ok(());
        }
        let key =
            FrontendArtifactKey::project(FrontendArtifactKind::ArtifactManifest).to_cache_key();
        let meta = frontend_artifact_meta(
            self.revision,
            self.manifest.fingerprint(),
            &self.std_version,
            &self.options_hash,
        )
        .with_dependencies(manifest_dependency_keys(&self.manifest));
        if reuse_enabled && self.artifact_is_reusable(&key, &meta, disk_artifact_access)? {
            cache.record_reused(key);
            return Ok(());
        }
        let status = self
            .store
            .put_with_disk_access(
                CachedArtifact {
                    key: key.clone(),
                    meta,
                    value: self.manifest.clone(),
                },
                disk_artifact_access,
            )
            .map_err(cache_error)?;
        cache.record_put(key, status);
        Ok(())
    }

    pub(super) fn restore_cached_artifact_manifest(
        &mut self,
        disk_artifact_access: DiskCacheAccess,
    ) -> Result<(), FrontendSessionError> {
        if !self.manifest.is_empty() {
            return Ok(());
        }
        let Some(manifest) = self.load_frontend_artifact_manifest(disk_artifact_access)? else {
            return Ok(());
        };
        self.manifest = manifest;
        Ok(())
    }

    fn load_frontend_artifact_manifest(
        &self,
        disk_artifact_access: DiskCacheAccess,
    ) -> Result<Option<FrontendArtifactManifest>, FrontendSessionError> {
        let key =
            FrontendArtifactKey::project(FrontendArtifactKind::ArtifactManifest).to_cache_key();
        let Some(meta) = self
            .store
            .meta_with_disk_access(&key, disk_artifact_access)
            .map_err(cache_error)?
        else {
            return Ok(None);
        };
        if meta.compiler_version != FRONTEND_COMPILER_VERSION
            || meta.cache_schema_version != FRONTEND_ARTIFACT_SCHEMA_VERSION
            || meta.std_version.as_deref() != Some(self.std_version.as_str())
            || meta.options_hash.as_deref() != Some(self.options_hash.as_str())
        {
            return Ok(None);
        }
        let Some(artifact) = self
            .store
            .get_with_disk_access::<FrontendArtifactManifest>(&key, disk_artifact_access)
            .map_err(cache_error)?
        else {
            return Err(FrontendSessionError::Cache(format!(
                "artifact manifest metadata exists but payload is missing for {key}"
            )));
        };
        let expected = frontend_artifact_meta(
            artifact.meta.revision,
            artifact.value.fingerprint(),
            &self.std_version,
            &self.options_hash,
        )
        .with_dependencies(manifest_dependency_keys(&artifact.value));
        if !artifact_meta_matches(&artifact.meta, &expected) {
            return Ok(None);
        }
        Ok(Some(artifact.value))
    }

    fn load_body_artifact_reuse_index(
        &self,
        disk_artifact_access: DiskCacheAccess,
    ) -> Result<Option<BodyArtifactReuseIndex>, FrontendSessionError> {
        let key = FrontendArtifactKey::project(FrontendArtifactKind::BodyArtifactReuseIndex)
            .to_cache_key();
        let Some(meta) = self
            .store
            .meta_with_disk_access(&key, disk_artifact_access)
            .map_err(cache_error)?
        else {
            return Ok(None);
        };
        if meta.compiler_version != FRONTEND_COMPILER_VERSION
            || meta.cache_schema_version != FRONTEND_ARTIFACT_SCHEMA_VERSION
            || meta.std_version.as_deref() != Some(self.std_version.as_str())
            || meta.options_hash.as_deref() != Some(self.options_hash.as_str())
        {
            return Ok(None);
        }
        let Some(artifact) = self
            .store
            .get_with_disk_access::<BodyArtifactReuseIndex>(&key, disk_artifact_access)
            .map_err(cache_error)?
        else {
            return Ok(None);
        };
        let expected = frontend_artifact_meta(
            self.revision,
            artifact.value.fingerprint(),
            &self.std_version,
            &self.options_hash,
        )
        .with_dependencies(artifact.value.dependencies());
        if !crate::incremental::artifact_meta_matches(&artifact.meta, &expected) {
            return Ok(None);
        }
        Ok(Some(artifact.value))
    }

    fn body_artifact_reuse_index(&self, output: &ProjectOutput) -> BodyArtifactReuseIndex {
        let Some(units) = output.units.as_ref() else {
            return BodyArtifactReuseIndex::default();
        };
        let Some(sources) = output.sources.as_ref() else {
            return BodyArtifactReuseIndex::default();
        };
        let mut records = self
            .manifest
            .records
            .iter()
            .filter_map(|record| {
                let kind = match record.key.kind {
                    FrontendArtifactKind::TypeFacts => BodyArtifactReuseKind::TypeFacts,
                    FrontendArtifactKind::EffectFacts => BodyArtifactReuseKind::EffectFacts,
                    _ => return None,
                };
                let FrontendUnitKey::Unit(unit) = &record.key.unit else {
                    return None;
                };
                if unit.kind != BODY_UNIT_KIND {
                    return None;
                }
                let unit_id = etas_frontend_unit_id(unit.id);
                let identity = BodyArtifactIdentity::for_unit(unit_id, units, sources)?;
                Some(BodyArtifactReuseIndexRecord {
                    kind,
                    unit: unit_id.0,
                    revision: record.revision.0,
                    fingerprint: record.fingerprint.bytes(),
                    identity: BodyArtifactIdentityRecord {
                        source: identity.source.0,
                        item_index: identity.item_index,
                        item_kind: identity.item_kind,
                        impl_member: identity.impl_member,
                        text: identity.text,
                    },
                    dependencies: record
                        .dependencies
                        .iter()
                        .map(PersistedFrontendArtifactDependency::from_frontend)
                        .collect(),
                })
            })
            .collect::<Vec<_>>();
        records.sort_by_key(|record| (record.unit, record.kind as u8));
        BodyArtifactReuseIndex { records }
    }
}

fn etas_frontend_unit_id(id: u64) -> crate::UnitId {
    crate::UnitId(id as u32)
}

fn manifest_dependency_keys(manifest: &FrontendArtifactManifest) -> Vec<ArtifactKey> {
    let mut keys = manifest.cache_keys().collect::<Vec<_>>();
    keys.sort();
    keys.dedup();
    keys
}

#[cfg(test)]
mod tests {
    use etas_core::SourceId;
    use etas_utils::{PassControl, PassFailure};

    use crate::incremental::{CheckMode, SourceVersion};
    use crate::pipeline::{FrontendPipelineRequest, FrontendPipelineRun};
    use crate::{
        ProjectChangeSet, ProjectInput, SourceChange, SourceInput, SourceKind,
        session::FrontendSessionError,
    };

    use super::FrontendProjectState;

    #[test]
    fn pipeline_failure_preserves_pending_changes_for_retry() {
        let source = SourceId(41);
        let mut state = FrontendProjectState::new(
            ProjectInput::single_source(SourceInput {
                id: source,
                path: None,
                text: "flow main() -> unit { return; }".to_owned(),
                kind: SourceKind::SingleFileInput,
            }),
            etas_cache::MemoryArtifactStore::new(),
            std::sync::Arc::new(etas_std::standard_registry()),
            None,
        );
        state
            .apply_changes(ProjectChangeSet {
                revision: etas_cache::ProjectRevision(1),
                source_changes: vec![SourceChange::Replace {
                    source,
                    version: SourceVersion(1),
                    text: "flow main() -> unit { let value = 1; return; }".to_owned(),
                }],
                dependency_overlay_changes: Vec::new(),
                environment_change: None,
                option_changes: Vec::new(),
            })
            .expect("source replacement should be accepted");

        let error = state
            .check_with_pipeline(
                crate::incremental::CheckRequest {
                    mode: CheckMode::Incremental,
                    ..Default::default()
                },
                None,
                &|_| true,
                |FrontendPipelineRequest {
                     input,
                     incremental,
                     changed_sources,
                     project_wide_change,
                     pipeline_plan_change: _,
                     body_artifact_reuse: _reuse,
                     parsed_source_reuse: parsed_reuse,
                     check_scope: _scope,
                     collect_body_artifacts: _,
                     for_fir: _,
                     effect_revision: _,
                     fir_cache: _,
                     collect_timing,
                     std_registry: _,
                     standard_library: _,
                     memory_probe: _,
                 }| {
                    assert_eq!(
                        input.sources[0].text,
                        "flow main() -> unit { let value = 1; return; }"
                    );
                    assert!(incremental);
                    assert_eq!(changed_sources, vec![source]);
                    assert!(!project_wide_change);
                    assert!(parsed_reuse.is_empty());
                    assert!(!collect_timing);
                    FrontendPipelineRun {
                        body_counts: Default::default(),
                        output: crate::ProjectContext::new(input).into_project_output(),
                        reused_artifacts: Vec::new(),
                        control: PassControl::Failed(PassFailure::new(
                            "synthetic pipeline failure",
                        )),
                        records: Vec::new(),
                        memory_samples: Vec::new(),
                        candidate_contract: None,
                        candidate_emission: None,
                        candidate_descriptors: None,
                    }
                },
            )
            .expect_err("pipeline failure should be surfaced");

        assert_eq!(
            error,
            FrontendSessionError::Pipeline("synthetic pipeline failure".to_owned())
        );
        assert_eq!(state.pending_changed_sources, vec![source]);
        assert!(!state.pending_project_wide_change);
    }

    #[test]
    fn pipeline_failure_preserves_preceding_source_diagnostics() {
        let mut state = FrontendProjectState::new(
            ProjectInput::single_source(SourceInput::anonymous("flow main() -> unit { return; }")),
            etas_cache::MemoryArtifactStore::new(),
            std::sync::Arc::new(etas_std::standard_registry()),
            None,
        );
        let diagnostic = etas_core::Diagnostic::type_check(
            etas_core::TypeDiagnosticCode::TypeMismatch,
            etas_core::Span::empty(SourceId(0), etas_core::TextSize::ZERO),
            "source declaration has the wrong type",
        );
        let response = state
            .check_with_pipeline(Default::default(), None, &|_| true, |request| {
                let mut output = crate::ProjectContext::new(request.input).into_project_output();
                output.diagnostics.push(diagnostic.clone());
                FrontendPipelineRun {
                    body_counts: Default::default(),
                    output,
                    reused_artifacts: Vec::new(),
                    control: PassControl::Failed(PassFailure::new("definition projection failed")),
                    records: Vec::new(),
                    memory_samples: Vec::new(),
                    candidate_contract: None,
                    candidate_emission: None,
                    candidate_descriptors: None,
                }
            })
            .expect("preceding source diagnostics must remain available");
        assert_eq!(response.diagnostics.diagnostics, vec![diagnostic]);
        assert!(response.output.checked.is_none());
    }
}
