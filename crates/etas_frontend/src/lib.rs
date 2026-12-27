mod artifact;
pub mod code;
mod incremental;
pub mod kernels;
pub mod library_hir;
mod optimization;
mod output;
mod standard_requirements;
pub use standard_requirements::{StandardLibraryCatalogReason, StandardLibraryRequirements};
mod run_cache;
pub use run_cache::{CachedRunEntry, CompilerContextImage, RunEntryCache, RunPreparationCache};
mod package_metadata;
mod passes;
mod pipeline;
mod project;
mod residual;
mod session;
mod static_annotation;
pub use project::{StorageLayoutDescription, StorageLayoutDescriptionError};

#[cfg(feature = "disk-cache")]
pub use artifact::FrontendDiskArtifactStore;
pub use artifact::{
    ArtifactDependencySummary, ArtifactReuseStatsSummary, DiskCacheAccess,
    FRONTEND_ARTIFACT_SCHEMA_VERSION, FRONTEND_COMPILER_VERSION, FrontendArtifactKey,
    FrontendArtifactKind, FrontendArtifactManifest, FrontendUnitKey, ModuleImportExportSummary,
    SourceFingerprintSummary,
};
pub use etas_cache::ProjectRevision;
pub use incremental::{
    BodyCheckCounts, ChangeSummary, CheckMode, CheckRequest, CheckResponse, CheckRetention,
    CheckScope, CompilerOptionChange, DependencyOverlayChange, DiagnosticSet, EnvironmentChange,
    MemoryArtifactReuse, ProjectChangeSet, SnapshotDetailLevel, SourceChange, SourceVersion,
    TextEdit,
};
pub use optimization::{
    AgentEffectLegalityFacts, AgentExpressionLegalityFact, HirOptimizationGroup,
    HirOptimizationPassReport, HirOptimizationReport, HirPolicyTransformReport,
};
pub(crate) use output::ValidatedExternalEnvironment;
pub use output::{
    BLOCK_UNIT_KIND, BODY_UNIT_KIND, CheckOutput, CheckedProgram, CheckedProgramData,
    CheckedProject, DiagnosticDocument, DiagnosticDumpOptions, DiagnosticLabelRecord,
    DiagnosticRecord, DiagnosticSpanRecord, DiagnosticSuggestionRecord, DiagnosticTextEditRecord,
    EXPRESSION_UNIT_KIND, EntryPolicy, ExecutionTarget, ExternalModuleId, ExternalPackageId,
    ExternalSymbolId, ITEM_UNIT_KIND, MODULE_PART_UNIT_KIND, MODULE_UNIT_KIND, ModuleId,
    ModulePartId, ModulePath, OptimizationLevel, OptimizationLevelParseError, PROJECT_UNIT_KIND,
    PortableSignatureSource, ProjectCompileOptions, ProjectDependencySourcePackage, ProjectEntry,
    ProjectEntryFact, ProjectEntryResolution, ProjectEnvironmentInput,
    ProjectExternalActionArgKindInput, ProjectExternalActionGenericParamInput,
    ProjectExternalActionRequestInput, ProjectExternalActionRequestSignatureInput,
    ProjectExternalActionSignatureInput, ProjectExternalActionSummaryInput,
    ProjectExternalActionTraceEventSourceInput, ProjectExternalActionTraceInput,
    ProjectExternalAgentSignatureInput, ProjectExternalCallableGenericParamInput,
    ProjectExternalCallableGenericParamKindInput, ProjectExternalCallableSpecSatisfactionInput,
    ProjectExternalDefaultHandlerContributionInput, ProjectExternalDefaultHandlerEffectsInput,
    ProjectExternalDefinitionOriginsInput, ProjectExternalEffectArgInput,
    ProjectExternalEffectRefInput, ProjectExternalEffectRowInput,
    ProjectExternalEffectSummaryInput, ProjectExternalExportInput,
    ProjectExternalFlowSignatureInput, ProjectExternalLatentFlowSummaryInput,
    ProjectExternalModuleInput, ProjectExternalNamedSignatureInput,
    ProjectExternalPackageDependencyInput, ProjectExternalPackageInput,
    ProjectExternalParameterRequestInput, ProjectExternalPublicMetadataInput,
    ProjectExternalReExportInput, ProjectExternalRecordFieldInput,
    ProjectExternalRequestInstantiationInput, ProjectExternalSpecBoundInput,
    ProjectExternalSpecImplInput, ProjectExternalSpecKindInput, ProjectExternalSpecMethodInput,
    ProjectExternalSpecSignatureInput, ProjectExternalToolSchemaInput,
    ProjectExternalToolSignatureInput, ProjectExternalTraceSelectorBoundInput,
    ProjectExternalTraceSelectorOperandInput, ProjectExternalTraceSpecClauseInput,
    ProjectExternalTraceSpecClauseKindInput, ProjectExternalTraceSpecConformanceInput,
    ProjectExternalTraceSpecConformanceTargetInput, ProjectExternalTraceSpecSummaryInput,
    ProjectExternalTypeInput, ProjectExternalTypeSpecSatisfactionInput, ProjectId, ProjectInput,
    ProjectOutput, ProjectStableSourceKeyInput, ProjectStandaloneSourcePackage,
    ProjectToolBindingInput, SOURCE_FILE_UNIT_KIND, SharedEffectOutput, SignatureFallback,
    SourcePackageOriginError, StandardLibrary, StandardLibraryBehaviors, StandardLibraryContracts,
    StandardLibraryInterface, StandardLibraryMode, TopLevelLetFact, TopLevelLetFacts, UnitId,
};
pub use package_metadata::{
    PackageMetadataArtifact, PackageMetadataBinInput, PackageMetadataBuildInput,
    PackageMetadataDependencyInput, PackageMetadataError, PackageMetadataHeader,
    PackageMetadataToolBindingInput, build_package_metadata_artifact,
    build_package_metadata_artifact_from_checked, emit_package_metadata_artifact,
};
pub(crate) use project::ProjectContext;
pub use project::{
    AffectedModuleSet, AppliedCallableBehavior, AstBodyRef, AstImportRef, AstItemKind, AstItemRef,
    CallableApplicationError, CallableBehaviorError, CatalogModuleOrigin, CatalogModuleOriginKind,
    CheckedApplicationStats, CheckedCallableApplication, CheckedCallableInstance,
    CheckedCallableRoot, CheckedCompilation, CheckedCompilationSession, CheckedExecutionBindings,
    CheckedExecutionReachability, CheckedReachabilityError, ExecutionLoweringInputs, ExportTable,
    ExportedItem, FsSourceLoader, HirBodyBindings, HirExprPathResolution, HirItemBindings,
    HirOutput, HirPathResolution, ImportEdge, ImportGraph, ImportTarget, LoadedProjectInput,
    ModuleCatalog, ModuleExport, ModuleExportTable, ModuleExportTarget, ModuleIndex, ModuleInfo,
    ModuleKey, ModuleNamespaceNode, ModuleNamespaceTree, ModuleOrigin, ModulePart, ModuleRecord,
    ModuleTopoOrder, ParseOutput, ParsedSource, ProjectSourceLoadOptions, ProjectSourceLoadScope,
    ProjectSourceLoader, ReExport, ReachabilityFacts, ResolvedImport, ResolvedImports,
    ResolvedModulePath, ResolvedModuleTarget, ResolvedPaths, ResolvedWildcardImport,
    RuntimeSourceReason, RuntimeSourceReasonKind, RuntimeSourceRequirement,
    RuntimeSourceRequirements, SemanticDependency, SourceBundle, SourceFile, SourceInput,
    SourceKind, SourceLoader, SourceSet, UnitKind, UnitNode, UnitTarget, UnitTree,
};
pub use residual::{
    CheckedResidualApplication, CheckedResidualBinding, CheckedResidualPlan, CheckedResidualPlans,
    ResidualActionError, ResidualBindingError,
};
pub use session::fir_cache::FirSnapshot;
pub use session::{
    AllocationSnapshot, CheckMemoryReport, DefinitionTarget, DiagnosticDelta,
    FrontendArtifactStore, FrontendCacheConfig, FrontendMemoryProbe, FrontendSession,
    FrontendSessionError, FrontendSessionOptions, FrontendSessionStore, PassMemorySample,
    ProjectMemoryUsage, ProjectSemanticDelta, ProjectSemanticSnapshot, ProjectSessionId,
    SnapshotDefinitionTargets,
};

use etas_core::{Diagnostic, SourceFile as CoreSourceFile};
pub use etas_hir::HirDumpOptions;
use etas_hir::dump_hir as dump_hir_text;

pub use etas_syntax::DumpOptions;
use etas_syntax::dump_parse;

pub use passes::{
    AwaitSiteId, BranchFact, ConcurrencyFacts, ConcurrencyPlanFact, ConcurrencySiteFact,
    ContinuationTransferFact, ContinuationTransferId, ResourceConflict, ResourceGuardCall,
    ResourceGuardCallablePlan, ResourceGuardPlan, ResourceValueSelector, RuntimeResourceSelector,
    SchedulingDecision, TaskAwaitFact, TaskBranchFact, TaskBranchShape, TaskScopeFact, TaskSiteId,
    TaskStartFact, compiled_freezable_types,
};
pub use passes::{
    CpuCallableOrigin, CpuCaptureContract, CpuFreezeContract, CpuParallelEligibilityFact,
    CpuParallelEligibilityFacts, CpuParallelRejection,
};

pub struct Frontend;

impl Frontend {
    pub fn parse(&self, input: SourceInput) -> ParseOutput {
        let source = CoreSourceFile::new(input.id, input.path, input.text);
        let parsed = etas_syntax::parse_program(source.clone());
        ParseOutput {
            source,
            parsed: std::sync::Arc::new(parsed),
        }
    }

    pub fn lower(&self, parsed: &ParseOutput) -> Result<HirOutput, etas_hir::HirTreeIndexError> {
        let hir = etas_hir::lower_program(&parsed.parsed.value);
        Ok(HirOutput {
            hir: etas_hir::HirRevision::try_new(hir)?,
        })
    }

    pub fn check(&self, input: SourceInput) -> CheckOutput {
        self.check_project(ProjectInput::single_source(input))
            .into_check_output()
    }

    pub fn check_project(&self, mut input: ProjectInput) -> ProjectOutput {
        let registry = if input.options.standard_library_mode
            == StandardLibraryMode::SourceBootstrap
        {
            input.options.standard_library_artifact = Some(etas_std::compiler_contract_identity());
            etas_std::compiler_contract_registry()
        } else {
            etas_std::standard_registry()
        };
        let mut session = FrontendSession::with_std_registry(std::sync::Arc::new(registry));
        let project = session.open_project(input);
        session
            .check(project, CheckRequest::one_shot())
            .expect("one-shot frontend check uses a valid project session")
            .output
    }

    /// Check the complete std source package without an entry flow. The caller
    /// supplies all manifest-selected sources using FullSourceTree discovery.
    /// Only the explicit compiler/host ABI is predeclared. The complete legacy
    /// std registry is not constructed by this source build entry point.
    pub fn check_standard_library_source(&self, mut input: ProjectInput) -> ProjectOutput {
        input.options.entry_policy = EntryPolicy::Optional;
        input.options.standard_library_mode = StandardLibraryMode::SourceBootstrap;
        self.check_project(input)
    }
}

pub fn dump_ast(parse_output: &ParseOutput, options: DumpOptions) -> String {
    dump_parse(&parse_output.parsed, options)
}

pub fn dump_hir(check_output: &CheckOutput, options: HirDumpOptions) -> String {
    let hir = check_output
        .hir
        .as_ref()
        .expect("dump_hir requires a CheckOutput produced by the frontend check pipeline");
    dump_hir_text(&hir.hir, options)
}

pub fn dump_diagnostics(
    diagnostics: &[Diagnostic],
    options: DiagnosticDumpOptions,
) -> DiagnosticDocument {
    let mut records = diagnostics
        .iter()
        .map(|diagnostic| diagnostic_record(diagnostic, options))
        .collect::<Vec<_>>();
    records.sort_by(|left, right| {
        (
            left.primary.source.0,
            left.primary.start,
            left.primary.end,
            left.message.as_str(),
        )
            .cmp(&(
                right.primary.source.0,
                right.primary.start,
                right.primary.end,
                right.message.as_str(),
            ))
    });
    DiagnosticDocument {
        diagnostics: records,
    }
}

pub fn diagnostics(output: &CheckOutput) -> &[Diagnostic] {
    &output.diagnostics
}

pub fn source_file(input: SourceInput) -> CoreSourceFile {
    CoreSourceFile::new(input.id, input.path, input.text)
}

fn diagnostic_record(diagnostic: &Diagnostic, options: DiagnosticDumpOptions) -> DiagnosticRecord {
    DiagnosticRecord {
        code: format!("{:?}", diagnostic.code),
        phase: format!("{:?}", diagnostic.phase),
        severity: format!("{:?}", diagnostic.severity),
        message: diagnostic.message.clone(),
        primary: DiagnosticSpanRecord {
            source: diagnostic.primary.span.source,
            start: diagnostic.primary.span.range.start.0,
            end: diagnostic.primary.span.range.end.0,
            label: diagnostic.primary.label.clone(),
        },
        labels: if options.include_labels {
            diagnostic
                .labels
                .iter()
                .map(|label| DiagnosticLabelRecord {
                    source: label.span.source,
                    start: label.span.range.start.0,
                    end: label.span.range.end.0,
                    style: format!("{:?}", label.style),
                    message: label.message.clone(),
                })
                .collect()
        } else {
            Vec::new()
        },
        notes: if options.include_notes {
            diagnostic.notes.clone()
        } else {
            Vec::new()
        },
        help: options
            .include_notes
            .then(|| diagnostic.help.clone())
            .flatten(),
        suggestions: if options.include_suggestions {
            diagnostic
                .suggestions
                .iter()
                .map(|suggestion| DiagnosticSuggestionRecord {
                    title: suggestion.title.clone(),
                    applicability: format!("{:?}", suggestion.applicability),
                    edits: suggestion
                        .edits
                        .iter()
                        .map(|edit| DiagnosticTextEditRecord {
                            start: edit.range.start.0,
                            end: edit.range.end.0,
                            replacement: edit.replacement.clone(),
                        })
                        .collect(),
                })
                .collect()
        } else {
            Vec::new()
        },
    }
}

pub use residual::{ResidualApplicationImage, ResidualPlanImage};

pub use run_cache::RuntimeEntryPayload;
