use etas_core::{Diagnostic, EffectDiagnosticCode, Span};
use etas_hir::{HirAnnotationArg, HirArg, HirExpr, HirExprId, HirItemId, ResolveResult};
use etas_hir_analysis::HirAnalysisContext;
use etas_std::StdLimitKind;
use etas_types::{
    Assignable, SymbolTypeFact, Type, TypeId, TypeOutput, TypeRelation,
    pipeline::symbols::TypeSymbolIndex,
};

use crate::diagnostic_anchor::{DiagnosticAnchor, materialize_effect_diagnostic};
use crate::{
    Effect, EffectMaterializationInputs, EffectRegistry, EffectRow, EffectSet, EffectSummary,
    ExternalEffectSummaryMetadata, FrontendRejectionReason, InterpreterSupport, LimitKind,
    RequirementFact, RequirementSet, ToolProviderBindingMetadata, effect_var_id_from_name,
};

mod indexes;
use indexes::{CallableIndexes, ExternalIndexes};
use std::sync::{Arc, OnceLock};

use super::state::EffectState;
use crate::infer::unit::EffectUnit;

type LexicalScopes =
    std::sync::Arc<std::collections::HashMap<etas_hir::SymbolId, Option<etas_hir::ScopeId>>>;

/// Immutable views shared by all solver sweeps and workers for one typed program.
pub(crate) struct EffectIndexes<'a> {
    pub(crate) work: Arc<crate::infer::analysis::parallel::WorkIndex>,
    external: Arc<ExternalIndexes<'a>>,
    callables: OnceLock<Arc<CallableIndexes>>,
    pub(crate) callbacks: super::spec_methods::CallbackIndex,
    deferred_std_paths: Vec<HirExprId>,
    argument_writes: std::sync::Arc<super::argument_values::ArgumentWrites>,
    symbol_lexical_scopes: LexicalScopes,
    type_symbols: std::sync::Arc<TypeSymbolIndex>,
    std_paths: Vec<HirExprId>,
}

impl<'a> EffectIndexes<'a> {
    pub(crate) fn callable_index_builds(&self) -> usize {
        usize::from(self.callables.get().is_some())
    }

    pub(crate) fn descriptor_graphs_validated(&self) -> usize {
        self.external.descriptor_graphs_validated()
    }

    pub(crate) fn new(
        input: &crate::infer::analysis::EffectAnalysisInput<'a>,
        control: Option<&dyn etas_utils::PipelineExecutionControl>,
    ) -> Result<Self, etas_utils::PipelineInterruption> {
        let hir = input.hir;
        let types = input.types;
        let argument_writes = super::argument_values::ArgumentWrites::build(hir, control)?;
        let mut work = crate::infer::analysis::parallel::WorkIndex::new(hir);
        let mut observe = work.observer(hir, types);
        let (deferred_std_paths, std_paths) = hir
            .exprs
            .iter()
            .filter_map(|(id, expr)| {
                observe(id, expr);
                let HirExpr::Path(path) = expr else {
                    return None;
                };
                let ResolveResult::Resolved(symbol) = path.resolution else {
                    return None;
                };
                matches!(
                    hir.symbols.get(symbol)?.def,
                    etas_hir::SymbolDef::ImportAlias { .. }
                )
                .then_some(id)
            })
            .partition(|expr| {
                types
                    .facts
                    .generic_instantiations
                    .get(expr)
                    .is_some_and(|fact| !fact.deferred_effect_row_obligations.is_empty())
            });
        drop(observe);
        work.index_implicit_calls(hir, types);
        Ok(Self {
            external: Arc::new(ExternalIndexes::new(input, control)?),
            callbacks: Default::default(),
            callables: OnceLock::new(),
            work: Arc::new(work),
            deferred_std_paths,
            argument_writes: argument_writes.into(),
            symbol_lexical_scopes: std::sync::Arc::new({
                let mut scopes = std::collections::HashMap::new();
                for scope in hir.scopes.iter() {
                    for symbol in &scope.symbols {
                        scopes
                            .entry(*symbol)
                            .and_modify(|entry| {
                                if *entry != Some(scope.id) {
                                    *entry = None;
                                }
                            })
                            .or_insert(Some(scope.id));
                    }
                }
                scopes
            }),
            type_symbols: std::sync::Arc::new(TypeSymbolIndex::build(hir)),
            std_paths,
        })
    }
}

pub(crate) struct EffectSemantics<'a> {
    pub(crate) reserved_wave: bool,
    pub(super) component_memory: Option<etas_utils::MemoryLease>,
    pub(super) work: Arc<crate::infer::analysis::parallel::WorkIndex>,
    pub(super) external: Arc<ExternalIndexes<'a>>,
    pub(super) callables: Arc<CallableIndexes>,
    pub(crate) dependencies: crate::infer::analysis::dependencies::RoundDependencies,
    pub(super) external_defaults:
        &'a [crate::AnchoredExternalMetadata<crate::ExternalParameterDefaultMetadata>],
    pub(super) loop_traces: crate::infer::ordered_trace::LoopTraces,
    pub(super) trace_equations: crate::infer::recursive_trace::TraceEquations,
    pub(super) external_projection_nodes: std::cell::Cell<usize>,
    pub(crate) external_parameter_projections: std::cell::RefCell<
        std::sync::Arc<
            std::collections::BTreeMap<
                etas_code::CodeFingerprint,
                crate::facts::ExternalParameterProjection,
            >,
        >,
    >,
    pub(super) spec_facts: std::sync::Arc<etas_types::SpecFacts>,
    pub(crate) spec_method_targets: std::sync::Arc<
        std::collections::HashMap<HirExprId, std::collections::BTreeSet<EffectUnit>>,
    >,
    pub(super) argument_writes: std::sync::Arc<super::argument_values::ArgumentWrites>,
    pub(crate) relink: std::collections::HashSet<etas_hir::HirItemId>,
    pub(crate) analysis_units: std::sync::Arc<std::collections::BTreeSet<EffectUnit>>,
    pub(super) discovered_external_method_sources: super::incremental::MethodSources,
    pub(crate) external_implementations:
        &'a [crate::AnchoredExternalMetadata<crate::ExternalSpecImplementationMetadata>],
    pub(crate) method_evidence: std::cell::RefCell<
        std::sync::Arc<
            std::collections::BTreeMap<
                etas_code::CodeFingerprint,
                std::sync::Arc<crate::facts::MetadataSpecMethodDefinition>,
            >,
        >,
    >,
    pub(crate) method_callback_graphs: Arc<super::spec_methods::MethodCallbackGraphs>,
    pub(crate) frozen_graphs: std::sync::Arc<
        std::collections::BTreeMap<
            etas_code::CodeFingerprint,
            std::sync::Arc<crate::FrozenCallableGraph>,
        >,
    >,
    pub(crate) generic_effect_rows:
        std::cell::RefCell<std::collections::HashMap<HirExprId, Vec<(String, EffectRow)>>>,
    pub(crate) discovered_spec_targets: super::incremental::SpecTargets,
    pub(crate) spec_unit_targets: std::sync::Arc<
        std::collections::HashMap<etas_hir::HirItemId, std::collections::BTreeSet<EffectUnit>>,
    >,
    pub(crate) discovered_spec_unit_targets: std::cell::RefCell<
        std::collections::HashMap<etas_hir::HirItemId, std::collections::BTreeSet<EffectUnit>>,
    >,
    pub(crate) symbol_lexical_scopes: LexicalScopes,
    pub(crate) callable_summaries:
        std::cell::RefCell<super::callable_summary::CallableSummaryCache>,
    pub(crate) query_control: Option<&'a dyn etas_utils::PipelineExecutionControl>,
    pub(crate) callable_environments:
        std::cell::RefCell<crate::infer::analysis::input::CallableEnvironments>,
    pub(crate) callable_environment_nodes: std::cell::Cell<usize>,
    pub(crate) parameter_projections: std::cell::RefCell<
        std::sync::Arc<
            std::collections::BTreeMap<
                etas_code::CodeFingerprint,
                crate::facts::NativeParameterProjection,
            >,
        >,
    >,
    pub(super) call_input_substitution:
        std::cell::RefCell<super::call_input_substitution::InputSubstitution>,
    pub(super) projection_evaluation:
        std::cell::RefCell<super::return_projection::ProjectionEvaluation>,
    pub(super) parameter_projection_index:
        std::cell::RefCell<super::parameter_projection::NativeParameterProjectionIndex>,
    pub(crate) type_queries: std::rc::Rc<super::type_queries::EffectTypeQueries>,
    pub(crate) global_values: std::sync::Arc<super::state::LatentEnv>,
    pub(crate) call_results: std::sync::Arc<super::state::LatentEnv>,
    pub(crate) discovered_call_results: std::cell::RefCell<super::state::DiscoveredCallResults>,
    pub(crate) checked_read_expressions:
        std::collections::BTreeMap<EffectUnit, std::collections::BTreeSet<HirExprId>>,
    pub(crate) discovered_global_values: super::state::LatentEnv,
    pub(super) type_indexes: Arc<super::latent_shape::TypeIndexes>,
    pub(crate) lambda_capture_references: std::cell::RefCell<
        std::collections::HashMap<HirExprId, super::lambda_capture::LambdaReferences>,
    >,
    pub(crate) captured_values:
        std::sync::Arc<std::collections::HashMap<EffectUnit, super::state::LatentEnv>>,
    pub(crate) discovered_value_captures:
        std::collections::HashMap<EffectUnit, super::state::LatentEnv>,
    pub(crate) frozen_calls:
        std::sync::Arc<std::collections::HashMap<HirItemId, crate::FrozenCallableSummary>>,
    pub(crate) parameter_effects:
        std::sync::Arc<std::collections::HashMap<etas_hir::SymbolId, EffectSummary>>,
    pub(crate) frozen_parameter_effects:
        std::sync::Arc<std::collections::HashMap<etas_hir::SymbolId, EffectSummary>>,
    pub(crate) frozen_call_targets: std::collections::HashMap<HirExprId, HirItemId>,
    pub(crate) call_completion_exits:
        std::collections::HashMap<(EffectUnit, HirExprId), crate::CallableExitSummary>,
    pub(crate) hir: &'a etas_hir::HirRevision,
    pub(crate) residual_identity: Option<&'a dyn crate::ResidualIdentityProvider>,
    pub(crate) source_snapshots: std::sync::Arc<crate::infer::analysis::EffectSourceSnapshots<'a>>,
    pub(crate) context: HirAnalysisContext,
    pub(crate) types: &'a TypeOutput,
    pub(crate) std_registry: &'a etas_std::StdRegistry,
    pub(crate) memory_provenance:
        std::sync::Arc<crate::infer::memory_provenance::MemoryProvenanceQuery<'a>>,
    pub(crate) type_symbols: std::sync::Arc<TypeSymbolIndex>,
    pub(crate) registry: &'a EffectRegistry,
    pub(crate) summary_changes: super::publication::SummaryChanges,
    pub(crate) published:
        std::collections::HashMap<EffectUnit, super::publication::PublishedSummary>,
    pub(crate) inputs: EffectMaterializationInputs,
    pub(super) snapshots: crate::infer::domain::SummarySnapshots,
    pub(super) pure_exprs: super::pure_sites::PureSites<HirExprId>,
    pub(super) pure_stmts: super::pure_sites::PureSites<etas_hir::HirStmtId>,
    pub(crate) diagnostics: Vec<Diagnostic>,
    pub(super) diagnostic_materialization_errors: Vec<crate::EffectPipelineError>,
    pub(super) requested_types: std::cell::RefCell<Vec<etas_types::Type>>,
    pub(crate) tool_bindings: &'a [ToolProviderBindingMetadata],
    pub(crate) external_summaries:
        &'a [crate::AnchoredExternalMetadata<ExternalEffectSummaryMetadata>],
}

impl<'a> EffectSemantics<'a> {
    pub(super) fn record_trace_fact(&mut self, fact: crate::infer::recursive_trace::TraceFact) {
        self.trace_equations.record_fact(fact);
        if let Some(facts) = self.loop_traces.facts_mut() {
            facts.insert(fact);
        }
    }

    #[cfg(test)]
    pub(crate) fn new(
        hir: &'a etas_hir::HirRevision,
        types: &'a TypeOutput,
        std_registry: &'a etas_std::StdRegistry,
        registry: &'a EffectRegistry,
        tool_bindings: &'a [ToolProviderBindingMetadata],
        external_summaries: &'a [crate::AnchoredExternalMetadata<ExternalEffectSummaryMetadata>],
    ) -> Self {
        let context = HirAnalysisContext::new(hir);
        let units =
            crate::infer::unit::collect::EffectUnitCollector::collect_with_context(&context);
        let memory_provenance =
            std::sync::Arc::new(crate::infer::memory_provenance::MemoryProvenanceQuery::new(
                types,
                std_registry,
                &units,
                &context,
            ));
        let input = crate::infer::analysis::EffectAnalysisInput {
            type_indexes: Default::default(),
            external_defaults: &[],
            spec_unit_targets: Default::default(),
            spec_method_targets: Default::default(),
            external_implementations: &[],
            method_evidence: Default::default(),
            frozen_graphs: Default::default(),
            callable_environments: Default::default(),
            parameter_projections: Default::default(),
            external_parameter_projections: Default::default(),
            global_values: Default::default(),
            call_results: Default::default(),
            captured_values: Default::default(),
            frozen_calls: Default::default(),
            parameter_effects: Default::default(),
            frozen_parameter_effects: Default::default(),
            hir,
            residual_identity: None,
            source_snapshots: Default::default(),
            types,
            std_registry,
            registry,
            tool_bindings,
            external_summaries,
            memory_provenance,
        };
        let indexes = EffectIndexes::new(&input, None).unwrap();
        let mut semantics =
            Self::from_input(input, &indexes, Default::default(), Default::default());
        semantics.analysis_units = std::sync::Arc::new(units.into_iter().collect());
        semantics
    }

    pub(crate) fn from_input(
        input: crate::infer::analysis::EffectAnalysisInput<'a>,
        indexes: &EffectIndexes<'a>,
        type_queries: std::rc::Rc<super::type_queries::EffectTypeQueries>,
        callable_summaries: super::callable_summary::CallableSummaryCache,
    ) -> Self {
        Self::with_transfers(input, indexes, type_queries, callable_summaries, None)
    }

    pub(crate) fn with_transfers(
        input: crate::infer::analysis::EffectAnalysisInput<'a>,
        indexes: &EffectIndexes<'a>,
        type_queries: std::rc::Rc<super::type_queries::EffectTypeQueries>,
        callable_summaries: super::callable_summary::CallableSummaryCache,
        retained: Option<&mut super::incremental::Transfers>,
    ) -> Self {
        let crate::infer::analysis::EffectAnalysisInput {
            type_indexes,
            external_defaults,
            spec_unit_targets,
            spec_method_targets,
            external_implementations,
            method_evidence,
            frozen_graphs,
            callable_environments,
            parameter_projections,
            external_parameter_projections,
            global_values,
            call_results,
            captured_values,
            frozen_calls,
            parameter_effects,
            frozen_parameter_effects,
            hir,
            residual_identity,
            source_snapshots,
            types,
            std_registry,
            registry,
            tool_bindings,
            external_summaries,
            memory_provenance,
        } = input;
        let mut semantics = Self {
            work: indexes.work.clone(),
            reserved_wave: false,
            component_memory: None,
            external: indexes.external.clone(),
            callables: Default::default(),
            dependencies: Default::default(),
            external_defaults,
            spec_unit_targets,
            discovered_spec_unit_targets: Default::default(),
            spec_method_targets,
            argument_writes: indexes.argument_writes.clone(),
            residual_identity,
            source_snapshots,
            analysis_units: Default::default(),
            relink: Default::default(),
            discovered_external_method_sources: Default::default(),
            external_implementations,
            method_evidence: std::cell::RefCell::new(method_evidence),
            method_callback_graphs: Default::default(),
            frozen_graphs,
            generic_effect_rows: Default::default(),
            discovered_spec_targets: Default::default(),
            symbol_lexical_scopes: indexes.symbol_lexical_scopes.clone(),
            callable_summaries: callable_summaries.into(),
            query_control: None,
            callable_environment_nodes: std::cell::Cell::new(
                callable_environments
                    .values()
                    .map(|snapshot| {
                        1 + snapshot
                            .parameters
                            .values()
                            .map(|sources| 1 + sources.len())
                            .sum::<usize>()
                    })
                    .sum(),
            ),
            callable_environments: std::cell::RefCell::new(callable_environments),
            loop_traces: Default::default(),
            trace_equations: Default::default(),
            call_input_substitution: Default::default(),
            projection_evaluation: Default::default(),
            parameter_projection_index: std::cell::RefCell::new(
                retained.and_then(|t| t.recipes.take()).unwrap_or_else(|| {
                    super::parameter_projection::NativeParameterProjectionIndex::new(
                        &parameter_projections,
                    )
                }),
            ),
            parameter_projections: std::cell::RefCell::new(parameter_projections),
            type_queries,
            external_projection_nodes: std::cell::Cell::new(
                external_parameter_projections
                    .values()
                    .map(|entry| 1 + etas_code::descriptor::ValueProjectionStep::nodes(&entry.path))
                    .sum(),
            ),
            external_parameter_projections: std::cell::RefCell::new(external_parameter_projections),
            global_values,
            call_results,
            discovered_call_results: Default::default(),
            checked_read_expressions: Default::default(),
            discovered_global_values: Default::default(),
            lambda_capture_references: Default::default(),
            captured_values,
            discovered_value_captures: Default::default(),
            frozen_calls,
            parameter_effects,
            frozen_parameter_effects,
            frozen_call_targets: Default::default(),
            call_completion_exits: Default::default(),
            hir,
            context: HirAnalysisContext::new(hir),
            spec_facts: type_indexes.specs(types).clone(),
            type_indexes,
            types,
            std_registry,
            memory_provenance,
            type_symbols: indexes.type_symbols.clone(),
            registry,
            summary_changes: Default::default(),
            published: Default::default(),
            inputs: EffectMaterializationInputs::default(),
            snapshots: Default::default(),
            pure_exprs: Default::default(),
            pure_stmts: Default::default(),
            diagnostics: Vec::new(),
            diagnostic_materialization_errors: Vec::new(),
            requested_types: Default::default(),
            tool_bindings,
            external_summaries,
        };
        semantics.method_callback_graphs = indexes.callbacks.get(&semantics);
        semantics.callables = indexes
            .callables
            .get_or_init(|| {
                semantics.collect_std_callable_values(&indexes.std_paths);
                let references = semantics.collect_callable_references();
                Arc::new(CallableIndexes {
                    active_agent_methods: Default::default(),
                    capture_sites: Default::default(),
                    references,
                    standard: std::mem::take(&mut semantics.inputs.std_callable_values),
                    native_targets: std::mem::take(&mut semantics.inputs.native_call_targets),
                    actions: std::mem::take(&mut semantics.inputs.std_action_calls),
                    rows: std::mem::take(semantics.generic_effect_rows.get_mut()),
                    diagnostics: std::mem::take(&mut semantics.diagnostics),
                })
            })
            .clone();
        semantics
            .diagnostics
            .clone_from(&semantics.callables.diagnostics);
        semantics
            .generic_effect_rows
            .get_mut()
            .clone_from(&semantics.callables.rows);
        // Deferred effect-row obligations can depend on the current sweep.
        // They cannot form a portable callable_reference_key until resolved.
        semantics.collect_std_callable_values(&indexes.deferred_std_paths);
        semantics
    }

    pub(crate) fn type_lookup(&self) -> &etas_types::ty::TypeLookupIndex {
        self.type_queries.index.get_or_init(|| {
            if self.type_queries.read_only {
                etas_types::ty::TypeLookupIndex::new(&self.types.store)
            } else {
                etas_types::ty::TypeLookupIndex::for_substitutions(&self.types.store)
            }
        })
    }

    pub(crate) fn into_parts(
        mut self,
    ) -> Result<(EffectMaterializationInputs, Vec<Diagnostic>), crate::EffectPipelineError> {
        if let Some(error) = self.diagnostic_materialization_errors.into_iter().next() {
            return Err(error);
        }
        let requested = self.requested_types.into_inner();
        if !requested.is_empty() {
            return Err(crate::EffectPipelineError::TypeMaterializationRequired(
                requested,
            ));
        }
        // Descriptor publication has finished. The per-sweep expression
        // state and instantiation caches no longer contribute to the result.
        drop(self.callable_summaries);
        drop(self.discovered_call_results);
        drop(self.call_results);
        drop(self.trace_equations);
        drop(self.type_indexes);
        drop(self.type_queries);
        drop(self.captured_values);
        drop(self.discovered_value_captures);
        // Publish the same immutable summary for all remaining pure sites.
        let pure = EffectSummary::shared_default();
        self.inputs.expr_effects.reserve(self.pure_exprs.len());
        self.inputs.stmt_effects.reserve(self.pure_stmts.len());
        for expr in self.pure_exprs.iter() {
            self.inputs
                .expr_effects
                .entry(expr)
                .or_insert_with(|| pure.clone());
        }
        for stmt in self.pure_stmts.iter() {
            self.inputs
                .stmt_effects
                .entry(stmt)
                .or_insert_with(|| pure.clone());
        }
        // No need to copy the declaration facts into each worker or sweep.
        // Publish them once, together with the solved transfer facts.
        self.inputs
            .std_callable_values
            .extend(self.callables.standard.clone());
        self.inputs
            .std_action_calls
            .extend(self.callables.actions.clone());
        for (expr, targets) in &self.callables.native_targets {
            self.inputs
                .native_call_targets
                .entry(*expr)
                .or_default()
                .extend(targets);
        }
        self.inputs.generic_effect_rows = self.generic_effect_rows.into_inner();
        self.inputs.method_evidence =
            std::sync::Arc::unwrap_or_clone(self.method_evidence.into_inner());
        for ((_, call), targets) in self.discovered_spec_targets.into_inner() {
            self.inputs
                .native_call_targets
                .entry(call)
                .or_default()
                .extend(targets);
        }
        self.inputs.frozen_callable_graphs = self
            .frozen_graphs
            .iter()
            .map(|(key, proof)| (*key, proof.identity.clone()))
            .collect();
        self.inputs.callable_environments =
            std::sync::Arc::unwrap_or_clone(self.callable_environments.into_inner())
                .into_iter()
                .map(|(id, frame)| (id, std::sync::Arc::unwrap_or_clone(frame)))
                .collect();
        self.inputs.external_parameter_projections =
            std::sync::Arc::unwrap_or_clone(self.external_parameter_projections.into_inner());
        self.inputs.parameter_projections =
            std::sync::Arc::unwrap_or_clone(self.parameter_projections.into_inner());
        Ok((self.inputs, self.diagnostics))
    }

    pub(crate) fn incomplete_at(
        &mut self,
        span: Span,
        message: impl Into<String>,
        mut state: EffectState,
    ) -> EffectState {
        self.mark_incomplete_at(span, message, &mut state);
        state
    }

    pub(super) fn mark_incomplete_at(
        &mut self,
        span: Span,
        message: impl Into<String>,
        state: &mut EffectState,
    ) {
        self.diagnostics.push(Diagnostic::effect_check(
            EffectDiagnosticCode::IncompleteEffectFacts,
            span,
            message,
        ));
        state.mark_incomplete();
    }

    pub(crate) fn incomplete_at_anchor(
        &mut self,
        anchor: DiagnosticAnchor,
        message: impl Into<String>,
        mut state: EffectState,
    ) -> EffectState {
        match materialize_effect_diagnostic(
            self.hir,
            EffectDiagnosticCode::IncompleteEffectFacts,
            anchor,
            message,
        ) {
            Ok(diagnostic) => self.diagnostics.push(diagnostic),
            Err(error) => self.diagnostic_materialization_errors.push(error),
        }
        state.mark_incomplete();
        state
    }

    pub(crate) fn incomplete_summary_at_anchor(
        &mut self,
        anchor: DiagnosticAnchor,
        message: impl Into<String>,
    ) -> EffectSummary {
        match materialize_effect_diagnostic(
            self.hir,
            EffectDiagnosticCode::IncompleteEffectFacts,
            anchor,
            message,
        ) {
            Ok(diagnostic) => self.diagnostics.push(diagnostic),
            Err(error) => self.diagnostic_materialization_errors.push(error),
        }
        let mut summary = EffectSummary::local();
        summary.support = InterpreterSupport::Rejected(FrontendRejectionReason::UnresolvedEffect);
        summary
    }

    pub(crate) fn is_unresolved_try_error(&self, ty: etas_types::TypeId) -> bool {
        matches!(self.types.store.get(ty), Some(Type::Var(_)))
    }

    pub(crate) fn try_error_types_match(
        &self,
        target: etas_types::TypeId,
        escaping: etas_types::TypeId,
    ) -> bool {
        if target == escaping {
            return true;
        }
        let relation = TypeRelation::new(&self.types.store);
        relation.assignable(target, escaping).is_ok()
            && relation.assignable(escaping, target).is_ok()
    }

    pub(crate) fn try_capture_error(
        &self,
        target_error: Option<etas_types::TypeId>,
        escaping_errors: &[etas_types::TypeId],
    ) -> Option<(etas_types::TypeId, etas_types::TypeId)> {
        let [escaping] = escaping_errors else {
            return None;
        };
        match target_error {
            Some(target) if self.is_unresolved_try_error(target) => Some((*escaping, *escaping)),
            Some(target) if self.try_error_types_match(target, *escaping) => {
                Some((target, *escaping))
            }
            Some(_) => None,
            None => Some((*escaping, *escaping)),
        }
    }

    pub(crate) fn summary_from_public_row(&self, row: EffectRow, span: Span) -> EffectSummary {
        let mut summary = EffectSummary::local();
        self.apply_public_row_to_summary(&mut summary, &row, span);
        summary
    }

    pub(crate) fn apply_public_row_to_summary(
        &self,
        summary: &mut EffectSummary,
        row: &EffectRow,
        span: Span,
    ) {
        for effect in row.effects.iter() {
            self.apply_effect_to_summary(summary, effect.clone(), span);
        }
        if row.open.is_some() {
            summary.record_escaping_effect_row(EffectRow {
                effects: EffectSet::new(),
                open: row.open,
            });
        }
    }

    pub(crate) fn summary_for_invoked_flow_row(&self, row: EffectRow, span: Span) -> EffectSummary {
        let mut summary = self.summary_from_public_row(row.clone(), span);
        for effect in row.effects.iter().filter(|effect| effect.is_action()) {
            summary.record_requested_action(effect.clone());
        }
        summary.requested_actions.open = row.open;
        summary
    }

    pub(crate) fn apply_effect_to_summary(
        &self,
        summary: &mut EffectSummary,
        effect: Effect,
        _span: Span,
    ) {
        match &effect {
            Effect::Action(action) => {
                summary.record_escaping_effect(effect.clone());
                if let Some(reason) = self
                    .registry
                    .runtime_requirement_reason_for_action_ref(action)
                {
                    summary.require_runtime(reason);
                }
            }
            Effect::AppliedAction(action) => {
                summary.record_escaping_effect(effect.clone());
                if let Some(reason) = self
                    .registry
                    .runtime_requirement_reason_for_action_ref(&action.action)
                {
                    summary.require_runtime(reason);
                }
            }
            Effect::Tag(tag) => {
                summary.record_escaping_effect(effect.clone());
                if let Some(reason) = self.registry.runtime_requirement_reason(*tag) {
                    summary.require_runtime(reason);
                }
            }
            Effect::Applied { tag, .. } => {
                summary.record_escaping_effect(effect.clone());
                if let Some(reason) = self.registry.runtime_requirement_reason(*tag) {
                    summary.require_runtime(reason);
                }
            }
            Effect::Error(_) | Effect::Var(_) => {
                summary.record_escaping_effect(effect);
            }
        }
    }

    pub(crate) fn apply_runtime_support_for_row(
        &self,
        summary: &mut EffectSummary,
        row: &EffectRow,
    ) {
        for effect in row.effects.iter() {
            match effect {
                Effect::Action(action) => {
                    if let Some(reason) = self
                        .registry
                        .runtime_requirement_reason_for_action_ref(action)
                    {
                        summary.require_runtime(reason);
                    }
                }
                Effect::AppliedAction(action) => {
                    if let Some(reason) = self
                        .registry
                        .runtime_requirement_reason_for_action_ref(&action.action)
                    {
                        summary.require_runtime(reason);
                    }
                }
                Effect::Tag(tag) => {
                    if let Some(reason) = self.registry.runtime_requirement_reason(*tag) {
                        summary.require_runtime(reason);
                    }
                }
                Effect::Applied { tag, .. } => {
                    if let Some(reason) = self.registry.runtime_requirement_reason(*tag) {
                        summary.require_runtime(reason);
                    }
                }
                Effect::Error(_) | Effect::Var(_) => {}
            }
        }
    }

    pub(crate) fn row_from_type_ref(&self, row: &etas_types::EffectRowRef) -> EffectRow {
        let effects = row
            .effects
            .iter()
            .filter_map(|effect| self.effect_from_type_ref(effect))
            .collect::<Vec<_>>();
        EffectRow {
            effects: EffectSet::from_iter(effects),
            open: row.tail.as_deref().map(effect_var_id_from_name),
        }
    }

    pub(crate) fn effect_from_type_ref(&self, effect: &etas_types::EffectRef) -> Option<Effect> {
        if self.is_core_error_effect_name(&effect.name) {
            if let Some(etas_types::EffectArgRef::Type(error)) = effect.args.first() {
                return Some(Effect::Error(*error));
            }
        }
        if let Some(action) = self.registry.action_by_name(&effect.name) {
            let args = effect.args.clone();
            return if args.is_empty() {
                Some(Effect::Action(action))
            } else {
                Some(Effect::AppliedAction(crate::ActionInstanceRef {
                    action,
                    args,
                }))
            };
        }
        let tag = self.registry.tag_by_name(&effect.name)?;
        if effect.args.is_empty() {
            Some(Effect::Tag(tag))
        } else {
            let args = effect
                .args
                .iter()
                .map(|argument| match argument {
                    etas_types::EffectArgRef::Type(ty) => Some(*ty),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()?;
            Some(Effect::Applied { tag, args })
        }
    }

    pub(crate) fn is_core_error_effect_name(&self, name: &str) -> bool {
        name == "Error"
            || self.registry.tag_by_name(name) == Some(crate::ERROR_TAG)
            || (name.starts_with("std.") && name.rsplit('.').next() == Some("Error"))
    }

    pub(crate) fn summary_for_item_signature(
        &self,
        item: HirItemId,
        span: Span,
    ) -> Option<EffectSummary> {
        let signature = self.types.facts.item_signatures.get(&item)?;
        match signature {
            etas_types::ItemSignature::Flow(signature) => signature.effects.as_ref(),
            etas_types::ItemSignature::Agent(signature) => signature.callable()?.effects.as_ref(),
            etas_types::ItemSignature::Tool(signature) => signature.effects.as_ref(),
            etas_types::ItemSignature::TopLevelLet(_) => None,
        }
        .map(|row| self.summary_from_public_row(self.row_from_type_ref(row), span))
        .or_else(|| match signature {
            etas_types::ItemSignature::Flow(_)
            | etas_types::ItemSignature::Agent(_)
            | etas_types::ItemSignature::Tool(_) => Some(EffectSummary::local()),
            etas_types::ItemSignature::TopLevelLet(_) => None,
        })
    }

    pub(crate) fn summary_for_item_public_effects(
        &self,
        item: HirItemId,
        span: Span,
    ) -> Option<EffectSummary> {
        self.summary_for_item_signature(item, span)
    }

    pub(crate) fn summary_for_agent_call(
        &self,
        item: HirItemId,
        span: Span,
    ) -> Option<EffectSummary> {
        if !matches!(self.hir.items.get(item), Some(etas_hir::HirItem::Agent(_))) {
            return None;
        }
        let Some(etas_types::ItemSignature::Agent(signature)) =
            self.types.facts.item_signatures.get(&item)
        else {
            return None;
        };
        let method = signature.default_entry.as_ref()?.method?;
        let body = self.types.facts.agent_methods.get(&method)?.body;
        let mut summary = self.summary_for_item_public_effects(body, span)?;
        if let Some(declaration_summary) = self.unit_summary(&EffectUnit::Item(body)) {
            summary.seq_assign(declaration_summary);
        }
        self.apply_agent_annotation_requirements(item, &mut summary);
        Some(summary)
    }

    pub(crate) fn apply_agent_annotation_requirements(
        &self,
        item: HirItemId,
        summary: &mut EffectSummary,
    ) {
        let Some(annotations) = self.hir.item_annotations.get(&item) else {
            return;
        };
        let mut requirements = RequirementSet::new();
        for annotation in annotations {
            if annotation_name(annotation) != "limits" {
                continue;
            }
            for arg in &annotation.args {
                let value = match arg {
                    HirAnnotationArg::Positional { value, .. }
                    | HirAnnotationArg::Named { value, .. } => *value,
                };
                for limit in self.agent_limit_annotation_entries(value) {
                    if let Some(requirement) = self.limit_requirement_from_expr(limit) {
                        requirements.insert(RequirementFact::Limit(requirement));
                    }
                }
            }
        }
        summary.requirements.union_assign(&requirements);
    }

    pub(crate) fn agent_limit_annotation_entries(&self, expr: HirExprId) -> Vec<HirExprId> {
        match self.hir.exprs.get(expr) {
            Some(HirExpr::Array { elems, .. }) | Some(HirExpr::List { elems, .. }) => elems.clone(),
            _ => vec![expr],
        }
    }

    pub(crate) fn has_tool_binding(&self, item: HirItemId) -> bool {
        let Some(etas_hir::HirItem::Tool(tool)) = self.hir.items.get(item) else {
            return false;
        };
        let Some(tool_name) = self.exported_symbol_name(tool.symbol) else {
            return false;
        };
        self.tool_bindings
            .iter()
            .any(|binding| binding.tool == tool_name)
    }

    pub(crate) fn exported_symbol_name(&self, symbol: etas_hir::SymbolId) -> Option<Vec<String>> {
        let symbol_data = self.hir.symbols.get(symbol)?;
        let mut segments = self
            .hir
            .modules_arena
            .get(symbol_data.defining_module)
            .and_then(|module| module.name.as_ref())
            .map(|name| {
                name.segments
                    .iter()
                    .map(|segment| segment.name.to_string())
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default();
        segments.push(symbol_data.name.to_string());
        Some(segments)
    }

    pub(crate) fn callee_symbol(&self, callee: HirExprId) -> Option<etas_hir::SymbolId> {
        match self.hir.exprs.get(callee)? {
            HirExpr::Path(path) => match path.resolution {
                ResolveResult::Resolved(symbol) => self.hir.canonical_source_symbol(symbol),
                _ => None,
            },
            _ => None,
        }
    }

    pub(crate) fn is_typed_flow_expr(&self, expr: HirExprId) -> bool {
        self.types
            .facts
            .expr_types
            .get(&expr)
            .and_then(|ty| self.types.store.get(*ty))
            .is_some_and(|ty| matches!(ty, Type::Function(_)))
    }

    pub(crate) fn flow_type_for_expr(&self, expr: HirExprId) -> Option<&etas_types::FlowType> {
        let ty = self.types.facts.expr_types.get(&expr)?;
        let Type::Function(flow) = self.types.store.get(*ty)? else {
            return None;
        };
        Some(flow)
    }

    pub(crate) fn checked_callable_type_for_expr(
        &self,
        expr: HirExprId,
    ) -> Option<&etas_types::FlowType> {
        let ty = *self.types.facts.expr_types.get(&expr)?;
        let callable = match self.types.store.get(ty)? {
            Type::Function(flow) => return Some(flow),
            _ => {
                self.types
                    .facts
                    .agent_signature(ty)?
                    .default_entry
                    .as_ref()?
                    .callable_type
            }
        };
        match self.types.store.get(callable)? {
            Type::Function(flow) => Some(flow),
            _ => None,
        }
    }

    pub(crate) fn is_nominal_constructor_callee(&self, callee: HirExprId) -> bool {
        if let Some(ty) = self.types.facts.expr_types.get(&callee).copied() {
            if self.types.facts.agent_signature(ty).is_some() {
                return false;
            }
            match self.types.store.get(ty) {
                Some(Type::Nominal(_)) => return true,
                Some(Type::Applied { constructor, .. }) => {
                    if matches!(
                        self.types.store.get(TypeId(constructor.0)),
                        Some(Type::Nominal(_))
                    ) {
                        return true;
                    }
                }
                _ => {}
            }
        }
        let Some(HirExpr::Path(path)) = self.hir.exprs.get(callee) else {
            return false;
        };
        let ResolveResult::Resolved(symbol) = path.resolution else {
            return false;
        };
        matches!(
            self.type_symbols
                .symbol_fact(self.hir, &self.types.facts, symbol),
            Some(
                SymbolTypeFact::Type { .. }
                    | SymbolTypeFact::NominalType { .. }
                    | SymbolTypeFact::TypeAlias { .. }
            )
        )
    }
}

pub(super) fn external_summary_matches_path(
    summary: &crate::ExternalEffectSummaryMetadata,
    path: &[String],
) -> bool {
    summary.item == path
        && summary
            .import_root
            .as_ref()
            .map(|root| module_path_has_import_root(path, root))
            .unwrap_or(true)
}

fn module_path_has_import_root(path: &[String], root: &str) -> bool {
    let root_segments = root
        .split('.')
        .filter(|segment| !segment.is_empty())
        .collect::<Vec<_>>();
    !root_segments.is_empty()
        && path.len() >= root_segments.len()
        && path
            .iter()
            .zip(root_segments)
            .all(|(segment, root_segment)| segment == root_segment)
}

pub(super) fn limit_kind_from_std(kind: StdLimitKind) -> LimitKind {
    match kind {
        StdLimitKind::Iterations => LimitKind::Iterations,
        StdLimitKind::Tokens => LimitKind::Tokens,
        StdLimitKind::ContextTokens => LimitKind::ContextTokens,
        StdLimitKind::Cost => LimitKind::Cost,
        StdLimitKind::WallTime => LimitKind::WallTime,
        StdLimitKind::Attempts => LimitKind::Attempts,
        StdLimitKind::Concurrency => LimitKind::Concurrency,
    }
}

pub(super) fn annotation_name(annotation: &etas_hir::HirAnnotation) -> String {
    annotation
        .path
        .segments
        .iter()
        .map(|segment| segment.name.as_str())
        .collect::<Vec<_>>()
        .join(".")
}

pub(super) fn arg_expr(arg: &HirArg) -> Option<HirExprId> {
    match arg {
        HirArg::Positional(expr) | HirArg::Named { value: expr, .. } => Some(*expr),
    }
}

#[cfg(test)]
mod tests {
    use super::{EffectSemantics, external_summary_matches_path};
    use etas_core::SourceId;
    use etas_hir::{HirExpr, lower_program};
    use etas_types::{EffectArgRef, TypeOutput};

    #[test]
    pub(crate) fn external_summary_import_root_matches_multi_segment_prefix() {
        let summary = crate::ExternalEffectSummaryMetadata {
            body_root: None,
            callable_contract: None,
            behavior: None,
            handler_requests: None,
            returned_callables: None,
            callable_graph_key: None,
            callable_values: vec![],
            object_values: vec![],
            default_handler_effects: None,
            package: Some("company-agents@1.0.0#company.agents".to_owned()),
            import_root: Some("company.agents".to_owned()),
            item: vec![
                "company".to_owned(),
                "agents".to_owned(),
                "writer".to_owned(),
                "run".to_owned(),
            ],
            param_names: Vec::new(),
            generic_params: Vec::new(),
            type_param_names: Vec::new(),
            effect_param_names: Vec::new(),
            public_effects: Default::default(),
            requested_actions: Default::default(),
            handled_requested_actions: Default::default(),
            latent_flows: Vec::new(),
            action_trace: Default::default(),
        };

        assert!(external_summary_matches_path(
            &summary,
            &["company", "agents", "writer", "run"]
                .into_iter()
                .map(str::to_owned)
                .collect::<Vec<_>>()
        ));
        assert!(!external_summary_matches_path(
            &summary,
            &["company", "other", "writer", "run"]
                .into_iter()
                .map(str::to_owned)
                .collect::<Vec<_>>()
        ));
    }

    #[test]
    pub(crate) fn static_value_specialization_uses_resolved_source_and_intrinsic_semantics() {
        let parsed = etas_syntax::parse_program(etas_core::SourceFile::new(
            SourceId(0),
            None,
            r#"
import std.text.trim;

flow normalize(input: string) -> string {
  return trim(input);
}

flow main() -> unit {
  normalize("  example.com  ");
  return;
}
"#,
        ));
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let hir = etas_hir::HirRevision::try_new(lower_program(&parsed.value)).unwrap();
        let call = hir
            .exprs
            .iter()
            .find_map(|(expr, data)| match data {
                HirExpr::Call { callee, .. }
                    if matches!(
                        hir.exprs.get(*callee),
                        Some(HirExpr::Path(path))
                            if path.segments.last().is_some_and(|segment| segment.name == "normalize")
                    ) =>
                {
                    Some(expr)
                }
                _ => None,
            })
            .expect("normalize call should lower");
        let types = TypeOutput::default();
        let std_registry = etas_std::standard_registry();
        let registry = crate::EffectRegistry::with_standard_effects_from(&std_registry);
        let semantics = EffectSemantics::new(&hir, &types, &std_registry, &registry, &[], &[]);

        let value = semantics
            .effect_arg_from_expr_path(call, &[])
            .expect("resolved source and std intrinsic should evaluate");

        assert_eq!(value, EffectArgRef::String("example.com".to_owned()));
    }

    #[test]
    pub(crate) fn static_value_specialization_has_no_fixed_depth_limit() {
        let mut source = String::new();
        source.push_str("import std.text.trim;\n");
        for index in 0..32 {
            let next = index + 1;
            source.push_str(&format!(
                "flow f{index}(value: string) -> string {{ return f{next}(value); }}\n"
            ));
        }
        source.push_str(
            "flow f32(value: string) -> string { return trim(value); }\n\
             flow main() -> unit { f0(\"  deep.example  \"); return; }\n",
        );
        let parsed =
            etas_syntax::parse_program(etas_core::SourceFile::new(SourceId(0), None, source));
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let hir = etas_hir::HirRevision::try_new(lower_program(&parsed.value)).unwrap();
        let call = hir
            .exprs
            .iter()
            .find_map(|(expr, data)| match data {
                HirExpr::Call { callee, .. }
                    if matches!(
                        hir.exprs.get(*callee),
                        Some(HirExpr::Path(path))
                            if path.segments.last().is_some_and(|segment| segment.name == "f0")
                    ) =>
                {
                    Some(expr)
                }
                _ => None,
            })
            .expect("f0 call should lower");
        let types = TypeOutput::default();
        let std_registry = etas_std::standard_registry();
        let registry = crate::EffectRegistry::with_standard_effects_from(&std_registry);
        let semantics = EffectSemantics::new(&hir, &types, &std_registry, &registry, &[], &[]);

        let value = semantics
            .effect_arg_from_expr_path(call, &[])
            .expect("deep acyclic source call chain should evaluate");

        assert_eq!(value, EffectArgRef::String("deep.example".to_owned()));
    }

    #[test]
    pub(crate) fn static_value_specialization_does_not_guess_url_parser_semantics() {
        let parsed = etas_syntax::parse_program(etas_core::SourceFile::new(
            SourceId(0),
            None,
            r#"
flow parse_url(input: string) -> i32 {
  return 0;
}

flow main() -> unit {
  parse_url("https://example.com/status");
  return;
}
"#,
        ));
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let hir = etas_hir::HirRevision::try_new(lower_program(&parsed.value)).unwrap();
        let call = hir
            .exprs
            .iter()
            .find_map(|(expr, data)| matches!(data, HirExpr::Call { .. }).then_some(expr))
            .expect("parse_url call should lower");
        let types = TypeOutput::default();
        let std_registry = etas_std::standard_registry();
        let registry = crate::EffectRegistry::with_standard_effects_from(&std_registry);
        let semantics = EffectSemantics::new(&hir, &types, &std_registry, &registry, &[], &[]);

        let error = semantics
            .effect_arg_from_expr_path(call, &["host".to_owned()])
            .expect_err("arbitrary call shape must not be assigned URL semantics");

        assert!(
            matches!(
                error,
                etas_hir_analysis::static_string::StaticStringEvaluationError::UnsupportedExpression { .. }
            ),
            "{error:?}"
        );
    }

    #[test]
    pub(crate) fn static_value_specialization_reports_source_call_cycles() {
        let parsed = etas_syntax::parse_program(etas_core::SourceFile::new(
            SourceId(0),
            None,
            r#"
flow recurse(value: string) -> string {
  return recurse(value);
}

flow main() -> unit {
  recurse("example.com");
  return;
}
"#,
        ));
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let hir = etas_hir::HirRevision::try_new(lower_program(&parsed.value)).unwrap();
        let call = hir
            .exprs
            .iter()
            .find_map(|(expr, data)| match data {
                HirExpr::Call { callee, args, .. }
                    if !args.is_empty()
                        && matches!(
                            hir.exprs.get(*callee),
                            Some(HirExpr::Path(path))
                                if path.segments.last().is_some_and(|segment| segment.name == "recurse")
                        ) =>
                {
                    Some(expr)
                }
                _ => None,
            })
            .expect("recurse call should lower");
        let types = TypeOutput::default();
        let std_registry = etas_std::standard_registry();
        let registry = crate::EffectRegistry::with_standard_effects_from(&std_registry);
        let semantics = EffectSemantics::new(&hir, &types, &std_registry, &registry, &[], &[]);

        let error = semantics
            .effect_arg_from_expr_path(call, &[])
            .expect_err("recursive static evaluation must fail closed");

        assert!(
            matches!(
                error,
                etas_hir_analysis::static_string::StaticStringEvaluationError::Cycle { .. }
            ),
            "{error:?}"
        );
    }

    #[test]
    pub(crate) fn static_value_specialization_rejects_multiple_return_exits() {
        let parsed = etas_syntax::parse_program(etas_core::SourceFile::new(
            SourceId(0),
            None,
            r#"
flow ambiguous(value: string) -> string {
  return value;
  return "wrong";
}

flow main() -> unit {
  ambiguous("expected");
  return;
}
"#,
        ));
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let hir = etas_hir::HirRevision::try_new(lower_program(&parsed.value)).unwrap();
        let call = hir
            .exprs
            .iter()
            .find_map(|(expr, data)| match data {
                HirExpr::Call { callee, .. }
                    if matches!(
                        hir.exprs.get(*callee),
                        Some(HirExpr::Path(path))
                            if path.segments.last().is_some_and(|segment| segment.name == "ambiguous")
                    ) =>
                {
                    Some(expr)
                }
                _ => None,
            })
            .expect("ambiguous call should lower");
        let types = TypeOutput::default();
        let std_registry = etas_std::standard_registry();
        let registry = crate::EffectRegistry::with_standard_effects_from(&std_registry);
        let semantics = EffectSemantics::new(&hir, &types, &std_registry, &registry, &[], &[]);

        let error = semantics
            .effect_arg_from_expr_path(call, &[])
            .expect_err("multiple return exits must not be guessed");

        assert!(matches!(
            error,
            etas_hir_analysis::static_string::StaticStringEvaluationError::UnsupportedCall { .. }
        ));
    }
}
