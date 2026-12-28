use etas_utils::{
    ArtifactRef, ArtifactSet, Pass, PassContext, PassDescriptor, PassKind, PassManager, PassResult,
    PreservedArtifacts,
};

use crate::passes::artifacts::{
    BOUND_METHOD_ORIGINS, HIR_OUTPUT, TYPE_ENVIRONMENT, TYPE_OUTPUT, unit_kind_with_diagnostics,
};
use crate::{BODY_UNIT_KIND, ProjectContext};

use super::type_check_common::{body_unit_id, hir_item_for_body_unit};

pub struct TypeCheckBodyPass;

impl TypeCheckBodyPass {
    pub(crate) fn pipeline(lazy_cache: bool) -> etas_utils::Pipeline<ProjectContext> {
        let body = etas_utils::Pipeline::new("frontend.type_body").pass(Self);
        if lazy_cache {
            etas_utils::Pipeline::new("frontend.restore_or_check")
                .pass(RestoreOrCheckBodyPass(body))
        } else {
            body
        }
    }
}

/// Restore and commit at the body's ordinal. Only actual cache misses run
/// TypeCheckBodyPass and contribute to the type-check execution count.
struct RestoreOrCheckBodyPass(etas_utils::Pipeline<ProjectContext>);

impl Pass<ProjectContext> for RestoreOrCheckBodyPass {
    fn descriptor(&self) -> PassDescriptor {
        let mut pass = TypeCheckBodyPass.descriptor();
        pass.name = "RestoreOrCheckBodyPass";
        pass
    }

    fn run(
        &mut self,
        context: &mut ProjectContext,
        cx: &PassContext<ProjectContext>,
        manager: &mut PassManager<ProjectContext>,
    ) -> PassResult {
        if context.streams_type_bodies()
            && let Ok(unit) = body_unit_id(cx)
            && let Some(output) = crate::session::fir_cache::restore_at_commit(context, unit)
        {
            return consume(context, unit, output, true);
        }
        PassResult {
            control: manager.run_nested_pipeline(&mut self.0, context, cx.current_unit),
            ..PassResult::unchanged()
        }
    }
}

impl Pass<ProjectContext> for TypeCheckBodyPass {
    fn descriptor(&self) -> PassDescriptor {
        PassDescriptor::new("TypeCheckBodyPass", PassKind::Transform)
            .scope(etas_utils::PassScope::Unit(BODY_UNIT_KIND))
            .requires(ArtifactSet::from([
                HIR_OUTPUT,
                TYPE_ENVIRONMENT,
                BOUND_METHOD_ORIGINS,
            ]))
            .produces(unit_kind_with_diagnostics(TYPE_OUTPUT, BODY_UNIT_KIND))
    }

    fn run(
        &mut self,
        context: &mut ProjectContext,
        pass_context: &PassContext<ProjectContext>,
        manager: &mut PassManager<ProjectContext>,
    ) -> PassResult {
        let unit = match body_unit_id(pass_context) {
            Ok(unit) => unit,
            Err(failure) => {
                return PassResult {
                    control: etas_utils::PassControl::Failed(failure),
                    changed: false,
                    preserved: PreservedArtifacts::All,
                    produced: ArtifactSet::new(),
                };
            }
        };
        let item = match hir_item_for_body_unit(context, pass_context) {
            Ok(item) => item,
            Err(failure) => {
                return PassResult {
                    control: etas_utils::PassControl::Failed(failure),
                    changed: false,
                    preserved: PreservedArtifacts::All,
                    produced: ArtifactSet::new(),
                };
            }
        };
        if context.type_body_outputs.contains_key(&unit) {
            return PassResult::unchanged();
        }
        let (Some(hir), Some(base)) = (&context.hir, &context.type_environment) else {
            return PassResult::failed("body type check requires prepared signature environment");
        };
        if let Some(application) = context
            .candidate
            .as_ref()
            .and_then(|candidate| candidate.bound_application.as_ref())
            .filter(|application| application.owner == item)
        {
            let result = match manager.execution_control() {
                Some(control) => etas_types::check_instantiated_body_delta_revision_controlled(
                    &hir.hir,
                    base,
                    item,
                    &application.arguments,
                    context.std_registry.clone(),
                    control,
                ),
                None => etas_types::check_instantiated_body_delta_revision(
                    &hir.hir,
                    base,
                    item,
                    &application.arguments,
                    context.std_registry.clone(),
                ),
            };
            let output = match result {
                Ok(output) => output,
                Err(etas_types::BodyInstantiationError::Interrupted(interruption)) => {
                    return PassResult::interrupted(interruption);
                }
                Err(error) => return PassResult::failed(error.to_string()),
            };
            context
                .diagnostics
                .extend(output.diagnostics().iter().cloned());
            let Some(candidate) = context.candidate.as_mut() else {
                return PassResult::failed("bound body lost its candidate environment");
            };
            if candidate.bound_body.replace(output).is_some() {
                return PassResult::failed("bound candidate body was checked more than once");
            }
            context.body_counts.type_checked += 1;
            return PassResult::changed(
                PreservedArtifacts::All,
                ArtifactSet::from_iter([ArtifactRef::unit_kind(TYPE_OUTPUT, BODY_UNIT_KIND)]),
            );
        }
        let output = match check_body(
            &hir.hir,
            base,
            item,
            &context.std_registry,
            manager.execution_control(),
        ) {
            Ok(output) => output,
            Err(interruption) => return PassResult::interrupted(interruption),
        };
        context.body_counts.type_checked += 1;
        if context.streams_type_bodies() {
            return consume(context, unit, std::sync::Arc::new(output), false);
        }
        context
            .diagnostics
            .extend(output.diagnostics.iter().cloned());
        context
            .type_body_outputs
            .insert(unit, std::sync::Arc::new(output));
        PassResult::changed(
            PreservedArtifacts::All,
            ArtifactSet::from_iter([ArtifactRef::unit_kind(TYPE_OUTPUT, BODY_UNIT_KIND)]),
        )
    }
}

fn consume(
    context: &mut ProjectContext,
    unit: crate::UnitId,
    body: std::sync::Arc<etas_types::BodyTypeOutput>,
    reused: bool,
) -> PassResult {
    use etas_utils::compiler_memory::{self, Owner};
    compiler_memory::retained(Owner::BodyTypes, || {
        let mut sizes = etas_core::memory::MemoryVisitor::default();
        if std::sync::Arc::strong_count(&body) == 1 {
            sizes.enqueue(&body);
        }
        sizes.retained_bytes() as usize
    });
    let result = context.commit_checked_body(unit, body, reused);
    compiler_memory::retained(Owner::BodyTypes, || 0);
    match result {
        Ok(()) => PassResult::changed(
            PreservedArtifacts::All,
            ArtifactSet::from_iter([ArtifactRef::unit_kind(TYPE_OUTPUT, BODY_UNIT_KIND)]),
        ),
        Err(error) => PassResult::failed(error),
    }
}

fn check_body(
    hir: &etas_hir::HirRevision,
    base: &etas_types::SignatureEnvironment,
    item: etas_hir::HirItemId,
    registry: &std::sync::Arc<etas_std::StdRegistry>,
    control: Option<&dyn etas_utils::PipelineExecutionControl>,
) -> Result<etas_types::BodyTypeOutput, etas_utils::PipelineInterruption> {
    match control {
        Some(control) => etas_types::check_body_delta_revision_controlled(
            hir,
            base,
            item,
            registry.clone(),
            control,
        ),
        None => Ok(etas_types::check_body_delta_revision(
            hir,
            base,
            item,
            registry.clone(),
        )),
    }
}

/// Source installation checks independent body deltas against one frozen
/// signature environment. Publish in unit order for stable IDs and diagnostics.
pub struct CheckLibraryBodiesPass(pub etas_utils::UnitSelector);

impl Pass<ProjectContext> for CheckLibraryBodiesPass {
    fn descriptor(&self) -> PassDescriptor {
        PassDescriptor::new("CheckLibraryBodiesPass", PassKind::Transform).requires(
            ArtifactSet::from([HIR_OUTPUT, TYPE_ENVIRONMENT, BOUND_METHOD_ORIGINS]),
        )
    }

    fn run(
        &mut self,
        context: &mut ProjectContext,
        _: &PassContext<ProjectContext>,
        manager: &mut PassManager<ProjectContext>,
    ) -> PassResult {
        use etas_utils::{UnitOrder, UnitProvider};
        let mut produced = ArtifactSet::new();
        let mut work = Vec::new();
        for key in context.units(&self.0, UnitOrder::Stable) {
            produced.insert_ref(ArtifactRef::unit(TYPE_OUTPUT, key));
            produced.insert_ref(ArtifactRef::unit(
                crate::passes::artifacts::DIAGNOSTICS,
                key,
            ));
            let unit = crate::UnitId(key.id as u32);
            if !context.type_body_outputs.contains_key(&unit) {
                let item = match hir_item_for_body_unit(context, &PassContext::new(Some(key))) {
                    Ok(item) => item,
                    Err(failure) => return PassResult::failed(failure.message),
                };
                work.push((unit, item));
            }
        }
        if work.is_empty() {
            return PassResult {
                produced,
                ..PassResult::unchanged()
            };
        }
        let control = manager.execution_control();
        let executor = etas_utils::CompilerExecutor::for_request(8).limited(work.len() / 8);
        let stream = context.streams_type_bodies();
        // Only one bounded wave of checked bodies is pending at a time.
        // Published library snapshots retain their own independently readable rows.
        let wave = if stream {
            executor.jobs().max(1) * 4
        } else {
            work.len()
        };
        for batch in work.chunks(wave) {
            let hir = &context.hir.as_ref().expect("prepared library HIR").hir;
            let base = context
                .type_environment
                .as_ref()
                .expect("prepared signature environment");
            let registry = &context.std_registry;
            let bodies = match executor.try_map(batch, control, |(_, item)| {
                check_body(hir, base, *item, registry, control)
            }) {
                Ok(bodies) => bodies,
                Err(interruption) => return PassResult::interrupted(interruption),
            };
            context.body_counts.type_checked += batch.len();
            use etas_utils::compiler_memory::{self, Owner};
            if stream {
                compiler_memory::retained(Owner::BodyTypes, || {
                    let mut sizes = etas_core::memory::MemoryVisitor::default();
                    sizes.enqueue(&bodies);
                    sizes.retained_bytes() as usize
                });
            }
            for (&(unit, _), body) in batch.iter().zip(bodies) {
                if stream {
                    if let Err(error) =
                        context.commit_checked_body(unit, std::sync::Arc::new(body), false)
                    {
                        compiler_memory::retained(Owner::BodyTypes, || 0);
                        return PassResult::failed(error);
                    }
                } else {
                    context.diagnostics.extend(body.diagnostics.iter().cloned());
                    context
                        .type_body_outputs
                        .insert(unit, std::sync::Arc::new(body));
                }
            }
            if stream {
                compiler_memory::retained(Owner::BodyTypes, || 0);
            }
        }
        PassResult::changed(PreservedArtifacts::All, produced)
    }
}
