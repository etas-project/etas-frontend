use std::collections::BTreeSet;

use etas_hir::{ExprView, HirItemId, HirVisitor, walk_item};
use etas_utils::{
    ArtifactSet, Pass, PassContext, PassControl, PassDescriptor, PassKind, PassManager, PassResult,
    Pipeline, PreservedArtifacts, UnitKey,
};

use crate::{
    BODY_UNIT_KIND, CheckScope, ProjectContext,
    passes::artifacts::{
        ANALYSIS_REACHABILITY_FACTS, DIAGNOSTICS, DIRECT_APPLICATIONS, HIR_OUTPUT, RESOLVED_PATHS,
        SIGNATURE_FACTS, TYPE_ENVIRONMENT, TYPE_OUTPUT,
    },
    passes::{FinalizeTypeFactsPass, TypeCheckBodyPass},
    project::instantiation::DirectApplications,
};

pub struct CompleteTypedAnalysisReachabilityPass;

impl Pass<ProjectContext> for CompleteTypedAnalysisReachabilityPass {
    fn descriptor(&self) -> PassDescriptor {
        PassDescriptor::new("CompleteTypedAnalysisReachabilityPass", PassKind::Transform)
            .requires(ArtifactSet::from([
                HIR_OUTPUT,
                RESOLVED_PATHS,
                ANALYSIS_REACHABILITY_FACTS,
                SIGNATURE_FACTS,
                TYPE_ENVIRONMENT,
                TYPE_OUTPUT,
                DIAGNOSTICS,
            ]))
            .produces(ArtifactSet::from([
                ANALYSIS_REACHABILITY_FACTS,
                TYPE_OUTPUT,
                DIAGNOSTICS,
            ]))
    }

    fn run(
        &mut self,
        context: &mut ProjectContext,
        _: &PassContext<ProjectContext>,
        manager: &mut PassManager<ProjectContext>,
    ) -> PassResult {
        if context.check_scope != CheckScope::EntryReachable {
            return PassResult::unchanged();
        }
        if context
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.severity == etas_core::Severity::Error)
        {
            return PassResult::unchanged();
        }
        let mut changed = false;
        loop {
            if let Some(control) = manager.execution_control()
                && let Err(interruption) = control.checkpoint()
            {
                return PassResult::interrupted(interruption);
            }
            let (roots, prepared) = match checked_targets(context, manager.execution_control()) {
                Ok(roots) => roots,
                Err(crate::project::instantiation::InstantiationError::Invalid(reason)) => {
                    return PassResult::failed(reason);
                }
                Err(crate::project::instantiation::InstantiationError::Source { span, reason }) => {
                    context.diagnostics.push(etas_core::Diagnostic::type_check(
                        etas_core::TypeDiagnosticCode::IncompleteTypeFacts,
                        span,
                        reason,
                    ));
                    return PassResult::changed(
                        PreservedArtifacts::All,
                        self.descriptor().produces,
                    );
                }
                Err(crate::project::instantiation::InstantiationError::Interrupted(
                    interruption,
                )) => return PassResult::interrupted(interruption),
                Err(crate::project::instantiation::InstantiationError::Resource {
                    owner,
                    reason,
                }) => {
                    if context.candidate.is_some() || manager.execution_control().is_some() {
                        return PassResult::interrupted(etas_utils::PipelineInterruption {
                            kind: etas_utils::PipelineInterruptionKind::ResourceLimit,
                            reason,
                        });
                    }
                    let Some(item) = context
                        .hir
                        .as_ref()
                        .and_then(|hir| hir.hir.items.get(owner))
                    else {
                        return PassResult::failed(
                            "resource diagnostic has no checked callable owner",
                        );
                    };
                    context.diagnostics.push(etas_core::Diagnostic::type_check(
                        etas_core::TypeDiagnosticCode::CompilerResourceLimit,
                        item.span(),
                        reason,
                    ));
                    return PassResult::changed(
                        PreservedArtifacts::All,
                        self.descriptor().produces,
                    );
                }
            };
            let (items, bodies) =
                match super::runtime_requirements::source_analysis_closure(context, roots) {
                    Ok(closure) => closure,
                    Err(reason) => return PassResult::failed(reason),
                };
            let Some(reachability) = &mut context.reachability else {
                return PassResult::failed("typed analysis requires entry reachability facts");
            };
            if items.is_subset(&reachability.analysis_items)
                && bodies.is_subset(&reachability.analysis_bodies)
            {
                // Publish only the converged revision. Earlier rounds add
                // bodies and replace the type facts before the next query.
                manager
                    .analyses_mut()
                    .insert(DIRECT_APPLICATIONS, Some(prepared));
                break;
            }
            drop(prepared);
            // This is a finite monotone closure over checked HIR bodies. Already
            // materialized body deltas are reused by the ordinary body passes.
            let added = bodies
                .difference(&reachability.analysis_bodies)
                .copied()
                .collect::<Vec<_>>();
            reachability.analysis_items.extend(items);
            reachability.analysis_bodies.extend(bodies);
            changed = true;
            let mut body = TypeCheckBodyPass::pipeline(
                context.streams_type_bodies() && context.fir_cache.is_some(),
            );
            for unit in &added {
                // ExtendTypeFactsPass still merges all newly reachable bodies
                // in order, regardless of how their type deltas were obtained.
                if let Some(artifact) =
                    crate::session::fir_cache::restore_newly_reachable(context, *unit)
                {
                    manager.mark_artifact_ref_available(artifact);
                    continue;
                }
                let unit = Some(UnitKey::new(BODY_UNIT_KIND, unit.0.into()));
                let control = manager.run_nested_pipeline(&mut body, context, unit);
                if control != PassControl::Continue {
                    return PassResult {
                        control,
                        ..PassResult::unchanged()
                    };
                }
            }
            if added.is_empty() {
                continue;
            }
            let mut completion = Pipeline::new("frontend.typed_reachable_bodies")
                .pass(FinalizeTypeFactsPass::additional(added));
            let control = manager.run_nested_pipeline(&mut completion, context, None);
            if control != PassControl::Continue {
                return PassResult {
                    control,
                    ..PassResult::unchanged()
                };
            }
        }
        if changed {
            PassResult::changed(
                PreservedArtifacts::All,
                ArtifactSet::from([ANALYSIS_REACHABILITY_FACTS, TYPE_OUTPUT]),
            )
        } else {
            PassResult::unchanged()
        }
    }
}

fn checked_targets(
    context: &ProjectContext,
    control: Option<&dyn etas_utils::PipelineExecutionControl>,
) -> Result<(Vec<HirItemId>, DirectApplications), crate::project::instantiation::InstantiationError>
{
    let (Some(hir), Some(types), Some(reachability)) =
        (&context.hir, &context.types, &context.reachability)
    else {
        return Err("typed analysis requires HIR, type and reachability facts".into());
    };
    struct Targets<'a> {
        facts: &'a etas_types::TypeFacts,
        hir: &'a etas_hir::HirProgram,
        store: &'a etas_types::TypeStore,
        items: BTreeSet<HirItemId>,
        missing: bool,
    }
    impl<'view, 'hir> HirVisitor<'view, 'hir> for Targets<'_> {
        fn enter_expr(&mut self, expr: ExprView<'view, 'hir>) {
            if let Some(pack) = self.facts.existential_packs.get(&expr.id()) {
                for witness in &pack.witnesses {
                    match &witness.target {
                        etas_types::method::MethodTarget::Source { callable, .. }
                        | etas_types::method::MethodTarget::Agent { callable, .. } => {
                            self.items.insert(*callable);
                        }
                        _ => {}
                    }
                }
            }
            if let Some(fact) = self.facts.checked_method_calls.get(&expr.id()) {
                match &fact.target {
                    etas_types::method::MethodTarget::Source { callable, .. }
                    | etas_types::method::MethodTarget::Agent { callable, .. } => {
                        self.items.insert(*callable);
                        return;
                    }
                    _ => {}
                }
            }
            // A reflected source callable can later be compiled and invoked.
            // Analyze its frozen contract, without adding a runtime call edge.
            if let etas_hir::HirExpr::Reflect(_) = expr.data()
                && let Some(etas_types::CheckedReflectionTarget::Callable { declaration }) = self
                    .facts
                    .reflections
                    .get(&expr.id())
                    .map(|fact| &fact.target)
                && let Some(symbol) = self.hir.canonical_source_symbol(*declaration)
                && let Some(etas_hir::SymbolDef::Item { item }) =
                    self.hir.symbols.get(symbol).map(|symbol| &symbol.def)
                && matches!(
                    self.hir.items.get(*item),
                    Some(etas_hir::HirItem::Flow(_) | etas_hir::HirItem::Tool(_))
                )
            {
                self.items.insert(*item);
            }
            if let etas_hir::HirExpr::Path(path) = expr.data()
                && let Some(mut symbol) = match &path.resolution {
                    etas_hir::ResolveResult::Resolved(symbol) => Some(*symbol),
                    etas_hir::ResolveResult::PartiallyResolved(partial) => partial.resolved_prefix,
                    _ => None,
                }
            {
                let mut visited = BTreeSet::new();
                while let Some(target) = self.hir.source_import_targets.get(&symbol) {
                    if !visited.insert(symbol) {
                        self.missing = true;
                        return;
                    }
                    symbol = *target;
                }
                match self.hir.symbols.get(symbol).map(|symbol| &symbol.def) {
                    Some(etas_hir::SymbolDef::TopLevelLet {
                        item,
                        classification,
                        ..
                    }) if !matches!(
                        classification,
                        etas_hir::TopLevelLetClassification::ResourceHandle(_)
                    ) =>
                    {
                        self.items.insert(*item);
                    }
                    Some(etas_hir::SymbolDef::Item { item })
                        if matches!(
                            self.hir.items.get(*item),
                            Some(etas_hir::HirItem::Flow(_) | etas_hir::HirItem::Tool(_))
                        ) && matches!(
                            self.facts
                                .expr_types
                                .get(&expr.id())
                                .and_then(|ty| self.store.get(*ty)),
                            Some(etas_types::Type::Function(_))
                        ) =>
                    {
                        // Retain latent behavior without granting invocation authority.
                        self.items.insert(*item);
                    }
                    Some(etas_hir::SymbolDef::Item { item })
                        if matches!(
                            self.hir.items.get(*item),
                            Some(etas_hir::HirItem::Agent(_))
                        ) =>
                    {
                        self.items.insert(*item);
                    }
                    _ => {}
                }
            }
            if let Some(symbol) = self.facts.agent_method_calls.get(&expr.id()) {
                match self.facts.agent_methods.get(symbol) {
                    Some(method) => {
                        self.items.insert(method.body);
                    }
                    None => self.missing = true,
                }
            }
            if let Some(symbol) = self.facts.source_flow_calls.get(&expr.id()) {
                match self.hir.symbols.get(*symbol).map(|symbol| &symbol.def) {
                    Some(etas_hir::SymbolDef::Item { item }) => {
                        self.items.insert(*item);
                    }
                    _ => self.missing = true,
                }
            }
        }
    }
    let view = hir.view();
    let mut targets = Targets {
        facts: &types.facts,
        hir: &hir.hir,
        store: &types.store,
        items: reachability.analysis_items.clone(),
        missing: false,
    };
    for item in &reachability.analysis_items {
        walk_item(&view, *item, &mut targets);
    }
    let prepared = DirectApplications::prepare(
        &hir.hir,
        types,
        context.candidate.as_ref().map_or_else(
            etas_code::descriptor::DescriptorLimits::default,
            |candidate| candidate.descriptor_limits,
        ),
        control,
        Some(&mut targets.items),
    )?;
    if targets.missing
        || targets
            .items
            .iter()
            .any(|item| hir.hir.items.get(*item).is_none())
    {
        return Err("typed invocation has no checked source method body".into());
    }
    Ok((targets.items.into_iter().collect(), prepared))
}
