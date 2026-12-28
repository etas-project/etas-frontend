use crate::{
    ProjectContext,
    code::{
        definition::{DefinitionSourceCaptureInput, DefinitionSources},
        descriptor::ProjectionError,
        identity::{DefinitionOrigins, SourceDeclaration, standard_package_key},
    },
    passes::artifacts::{
        CALLABLE_OUTPUT_FACTS, COMPACT_SOURCE_DECLARATIONS, DEFINITION_SOURCES, HIR_OUTPUT,
        MODULE_CATALOG, MODULE_INDEX, PARSED_SOURCE_SET, RESOLVED_IMPORTS, SOURCE_SET,
        VALIDATED_EXTERNAL_ENVIRONMENT, global_with_diagnostics,
    },
};
use etas_core::{Diagnostic, SourceId, Span, TextRange, TextSize, TypeDiagnosticCode};
use etas_utils::{
    ArtifactSet, Pass, PassContext, PassDescriptor, PassKind, PassManager, PassResult,
    PreservedArtifacts,
};
use std::sync::Arc;

pub struct RetainDefinitionSourcesPass {
    pub(crate) compact: bool,
}

impl Pass<ProjectContext> for RetainDefinitionSourcesPass {
    fn descriptor(&self) -> PassDescriptor {
        PassDescriptor::new("RetainDefinitionSourcesPass", PassKind::Analysis)
            .requires(ArtifactSet::from([
                HIR_OUTPUT,
                if self.compact {
                    COMPACT_SOURCE_DECLARATIONS
                } else {
                    PARSED_SOURCE_SET
                },
                MODULE_INDEX,
                SOURCE_SET,
                VALIDATED_EXTERNAL_ENVIRONMENT,
                CALLABLE_OUTPUT_FACTS,
                MODULE_CATALOG,
                RESOLVED_IMPORTS,
            ]))
            .produces(global_with_diagnostics([DEFINITION_SOURCES]))
    }

    fn run(
        &mut self,
        context: &mut ProjectContext,
        _: &PassContext<ProjectContext>,
        manager: &mut PassManager<ProjectContext>,
    ) -> PassResult {
        if context.diagnostics.iter().any(|diagnostic| {
            diagnostic.severity == etas_core::Severity::Error
                && !matches!(
                    diagnostic.code,
                    etas_core::DiagnosticCode::Effect(
                        etas_core::EffectDiagnosticCode::RuntimeRequiredInPhase1
                    )
                )
        }) {
            return PassResult::changed(
                PreservedArtifacts::All,
                ArtifactSet::one(DEFINITION_SOURCES),
            );
        }
        let (Some(hir), Some(types), Some(bindings), Some(sources), Some(items), Some(catalog)) = (
            &context.hir,
            &context.signature_types,
            &context.hir_body_bindings,
            &context.sources,
            &context.hir_item_bindings,
            &context.module_catalog,
        ) else {
            return PassResult::failed(
                "definition source retention requires HIR, type facts, AST body bindings, and source set",
            );
        };
        let declarations;
        let declarations = if self.compact {
            context
                .fir_source_declarations
                .as_deref()
                .expect("declared compact sources")
        } else {
            declarations = SourceDeclaration::capture(&context.parsed_sources);
            &declarations
        };
        match DefinitionSources::capture(DefinitionSourceCaptureInput {
            declarations,
            parsed: &context.parsed_sources,
            sources,
            hir: &hir.hir,
            bodies: bindings,
            items,
            catalog,
            facts: &types.facts,
            options: &context.input.options.reflection,
            revisions: context
                .candidate
                .as_ref()
                .map(|candidate| &candidate.revisions)
                .unwrap_or(&Default::default()),
            original: context.candidate.as_ref().map(|candidate| {
                candidate
                    .overlay
                    .frozen()
                    .checked()
                    .definition_sources
                    .as_ref()
            }),
        }) {
            Ok(mut archive) => {
                // Freeze all module parts as one revision. The body checker,
                // method identity and residual projections need the checked
                // origins and source spans, not the parser's expression trees.
                // Candidate overlays can carry edits absent from source text.
                if context.fir_source_declarations.is_some()
                    && let (Some(modules), Some(environment)) =
                        (&context.modules, &context.validated_external_environment)
                {
                    let origins = standard_package_key(&context.std_registry).and_then(|package| {
                        DefinitionOrigins::source_modules_from_inputs(
                            &hir.hir,
                            modules,
                            sources,
                            declarations,
                            environment,
                            package,
                        )
                    });
                    match origins {
                        Ok(origins) => archive.release_parsed_sources(Ok(origins)),
                        Err(ProjectionError::Invalid(reason)) => {
                            archive.release_parsed_sources(Err(reason))
                        }
                        // Leave other errors for their original consumer to
                        // report with the original projection error variant.
                        Err(_) => {}
                    }
                    if archive.installed_origins().is_some() {
                        context.fir_source_declarations = None;
                    }
                }
                context.definition_sources = Some(Arc::new(archive));
            }
            Err(error) => {
                // Programmatic settings have no source span. Register their exact
                // representation as a virtual diagnostic source, never an Etas input.
                let text = format!("reflection body entry: {:?}\n", error.entry);
                let Some(id) = sources
                    .files
                    .iter()
                    .map(|source| source.id.0)
                    .max()
                    .and_then(|id| id.checked_add(1))
                else {
                    return PassResult::failed(
                        "reflection configuration diagnostic source identity space is exhausted",
                    );
                };
                let source = crate::SourceFile::from_input(&crate::SourceInput {
                    id: SourceId(id),
                    path: None,
                    text: text.clone(),
                    kind: crate::SourceKind::VirtualGenerated,
                });
                let mut sources = sources.clone();
                Arc::make_mut(&mut sources).files.push(source);
                context.sources = Some(sources);
                context.diagnostics.push(Diagnostic::type_check(
                    TypeDiagnosticCode::InvalidReflectionConfiguration,
                    Span::new(
                        SourceId(id),
                        TextRange::new(TextSize::ZERO, TextSize::new(text.len())),
                    ),
                    format!(
                        "invalid reflection body entry `{}`: {}",
                        error.entry, error.reason
                    ),
                ));
            }
        }
        let preserved = if self.compact && context.fir_source_declarations.is_none() {
            PreservedArtifacts::Some(
                manager
                    .available_artifacts()
                    .difference(&ArtifactSet::one(COMPACT_SOURCE_DECLARATIONS)),
            )
        } else {
            PreservedArtifacts::All
        };
        PassResult::changed(preserved, ArtifactSet::one(DEFINITION_SOURCES))
    }
}
