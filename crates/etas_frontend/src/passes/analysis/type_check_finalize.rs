use etas_utils::{
    ArtifactSet, Pass, PassContext, PassDescriptor, PassKind, PassManager, PassResult,
    PreservedArtifacts,
};

use crate::passes::artifacts::{HIR_OUTPUT, SIGNATURE_FACTS, TYPE_ENVIRONMENT, TYPE_OUTPUT};
use crate::{CheckScope, ProjectContext, UnitId};

impl ProjectContext {
    /// Session clients own independent local snapshots. One-shot FIR checks
    /// can move each checked (or restored) body into the current round.
    pub(crate) fn streams_type_bodies(&self) -> bool {
        self.for_fir
            && !self.collect_body_artifacts
            && self.candidate.is_none()
            && !(self.fir_cache.is_some()
                && self.input.options.standard_library_mode
                    == crate::StandardLibraryMode::SourceBootstrap)
            && self.body_artifact_reuse.type_outputs.is_empty()
    }

    pub(super) fn commit_checked_body(
        &mut self,
        unit: UnitId,
        body: std::sync::Arc<etas_types::BodyTypeOutput>,
        reused: bool,
    ) -> Result<(), String> {
        let stream = &mut self.type_stream;
        // The initial pass and each finite reachability extension use stable
        // unit order. Earlier discoveries always retain their published IDs.
        if stream.last.is_some_and(|last| unit <= last) {
            return Err("out-of-order body in a type reachability round".into());
        }
        let base = self
            .type_environment
            .as_ref()
            .ok_or("missing signature environment")?;
        if stream.active.is_none() {
            let mut commit = match self.types.take() {
                Some(output) => etas_types::BodyCommit::resume(base, output)?,
                None => etas_types::BodyCommit::start(base),
            };
            if self.input.options.standard_library_mode
                != crate::StandardLibraryMode::SourceBootstrap
            {
                commit.retire_body_dependencies();
            }
            stream.active = Some(commit);
        }
        if !body.diagnostics.is_empty() {
            // Initially restored diagnostics used to precede freshly checked
            // ones. Preserve that order even though cache decoding is lazy.
            if reused && let Some(cursor) = &mut stream.reused_cursor {
                self.diagnostics
                    .splice(*cursor..*cursor, body.diagnostics.iter().cloned());
                *cursor += body.diagnostics.len();
            } else {
                self.diagnostics.extend(body.diagnostics.iter().cloned());
            }
            stream.diagnostics.insert(unit, body.diagnostics.clone());
        }
        if let Some(cache) = &mut self.fir_cache {
            cache.stage_body(unit, &body);
        }
        let commit = stream.active.as_mut().unwrap();
        commit.consume(base, body)?;
        stream.committed += 1;
        stream.last = Some(unit);
        Ok(())
    }

    fn finish_streamed_types(&mut self) -> PassResult {
        use etas_utils::compiler_memory as memory;
        let Some(base) = &self.type_environment else {
            return PassResult::failed("missing signature environment");
        };
        let stream = &mut self.type_stream;
        let commit = stream
            .active
            .take()
            .unwrap_or_else(|| etas_types::BodyCommit::start(base));
        let mut output = match commit.finish() {
            Ok(output) => output,
            Err(error) => return PassResult::failed(error),
        };
        if stream.prefix != 0 && !stream.diagnostics.is_empty() {
            output.diagnostics.truncate(base.diagnostics().len());
            output
                .diagnostics
                .extend(stream.diagnostics.values().flatten().cloned());
        }
        memory::count("types.replay_start", stream.prefix);
        memory::count("types.committed_total", stream.committed);
        memory::count("types.committed_round", stream.committed - stream.prefix);
        stream.prefix = stream.committed;
        stream.reused_cursor = None;
        stream.last = None;
        publish(self, output)
    }
}

pub struct FinalizeTypeFactsPass;

impl Pass<ProjectContext> for FinalizeTypeFactsPass {
    fn descriptor(&self) -> PassDescriptor {
        PassDescriptor::new("FinalizeTypeFactsPass", PassKind::Transform)
            .requires(ArtifactSet::from([
                HIR_OUTPUT,
                SIGNATURE_FACTS,
                TYPE_ENVIRONMENT,
            ]))
            .produces(ArtifactSet::from([HIR_OUTPUT, TYPE_OUTPUT]))
    }

    fn run(
        &mut self,
        context: &mut ProjectContext,
        _pass_context: &PassContext<ProjectContext>,
        _manager: &mut PassManager<ProjectContext>,
    ) -> PassResult {
        if context.streams_type_bodies() {
            return context.finish_streamed_types();
        }
        let Some(base) = &context.type_environment else {
            return PassResult::failed("type finalization requires prepared signature environment");
        };
        // A cache can also contain bodies discovered in later rounds. Merge
        // those only when reached, just as in a cold build, for identical IDs.
        let units = if context.check_scope == CheckScope::EntryReachable {
            let Some(reachable) = &context.reachability else {
                return PassResult::failed("type finalization requires entry reachability");
            };
            reachable
                .analysis_bodies
                .iter()
                .copied()
                .collect::<Vec<_>>()
        } else {
            let mut units = context
                .type_body_outputs
                .keys()
                .copied()
                .collect::<Vec<_>>();
            units.sort_unstable();
            units
        };
        let bodies = units
            .iter()
            .filter_map(|unit| context.type_body_outputs.get(unit).map(AsRef::as_ref));
        let bound = context
            .candidate
            .as_ref()
            .and_then(|candidate| candidate.bound_body.as_ref());
        let result = match bound {
            Some(bound) => etas_types::finalize_body_deltas_with_application(base, bodies, bound),
            None if context
                .candidate
                .as_ref()
                .is_some_and(|candidate| candidate.bound_application.is_some()) =>
            {
                return PassResult::failed("bound candidate body was not checked");
            }
            None => etas_types::finalize_body_deltas(base, bodies),
        };
        match result {
            Ok(output) => publish(context, output),
            Err(error) => PassResult::failed(error),
        }
    }
}

impl FinalizeTypeFactsPass {
    pub(crate) fn additional(units: Vec<UnitId>) -> impl Pass<ProjectContext> {
        ExtendTypeFactsPass(units)
    }
}

struct ExtendTypeFactsPass(Vec<UnitId>);

impl Pass<ProjectContext> for ExtendTypeFactsPass {
    fn descriptor(&self) -> PassDescriptor {
        PassDescriptor::new("ExtendTypeFactsPass", PassKind::Transform)
            .requires(ArtifactSet::from([
                HIR_OUTPUT,
                SIGNATURE_FACTS,
                TYPE_ENVIRONMENT,
                TYPE_OUTPUT,
            ]))
            .produces(ArtifactSet::from([HIR_OUTPUT, TYPE_OUTPUT]))
    }

    fn run(
        &mut self,
        context: &mut ProjectContext,
        _: &PassContext<ProjectContext>,
        _: &mut PassManager<ProjectContext>,
    ) -> PassResult {
        if context.streams_type_bodies() {
            let stream = &context.type_stream;
            if stream.committed - stream.prefix != self.0.len() {
                return PassResult::failed("newly reachable body has no type delta");
            }
            return context.finish_streamed_types();
        }
        let (Some(base), Some(previous), Some(reachable)) = (
            &context.type_environment,
            context.types.take(),
            &context.reachability,
        ) else {
            return PassResult::failed(
                "type extension requires previously finalized reachable types",
            );
        };
        let bound = context
            .candidate
            .as_ref()
            .and_then(|candidate| candidate.bound_body.as_ref());
        let mut bodies = Vec::with_capacity(self.0.len());
        for unit in &self.0 {
            let Some(body) = context.type_body_outputs.get(unit) else {
                return PassResult::failed("newly reachable body has no type delta");
            };
            if bound.is_some_and(|bound| body.owner == bound.owner()) {
                return PassResult::failed(
                    "instantiated body cannot replace a separately checked generic body",
                );
            }
            bodies.push(body.as_ref());
        }
        let old_count = previous.diagnostics.len();
        let mut output = match previous.extend_body_deltas(base, bodies) {
            Ok(output) => output,
            Err(error) => return PassResult::failed(error),
        };
        // Diagnostics use source unit order, independent of discovery order.
        // No clean round needs to revisit earlier units.
        if output.diagnostics.len() != old_count {
            output.diagnostics.truncate(base.diagnostics().len());
            output.diagnostics.extend(
                reachable
                    .analysis_bodies
                    .iter()
                    .filter_map(|unit| context.type_body_outputs.get(unit))
                    .flat_map(|body| &body.diagnostics)
                    .chain(bound.into_iter().flat_map(|body| body.diagnostics()))
                    .cloned(),
            );
        }
        publish(context, output)
    }
}

fn publish(context: &mut ProjectContext, mut output: etas_types::TypeOutput) -> PassResult {
    if let Err(error) = super::collection_literals::reify(
        context.hir.as_mut().expect("type checking has HIR"),
        &mut output,
    ) {
        return PassResult::failed(error);
    }
    context
        .diagnostics
        .extend(super::standard_library::execution_role_diagnostics(
            &context.hir.as_ref().unwrap().hir,
            &context.std_registry,
            &output,
        ));
    let hir = &context.hir.as_ref().unwrap().hir;
    context.diagnostics.extend(super::field_visibility::check(
        hir,
        &output,
        context.input.options.standard_library_mode,
    ));
    let layouts = match hir.runtime_captures() {
        Ok(layouts) => layouts,
        Err(reason) => return PassResult::failed(reason),
    };
    match super::lexical_capture::escape_diagnostics(hir, &output.facts, layouts) {
        Ok(diagnostics) => context.diagnostics.extend(diagnostics),
        Err(reason) => return PassResult::failed(reason),
    }
    match super::session_lease::check(hir, &mut output, layouts) {
        Ok(diagnostics) => context.diagnostics.extend(diagnostics),
        Err(reason) => return PassResult::failed(reason),
    }
    context.types = Some(output);
    PassResult::changed(
        PreservedArtifacts::All,
        ArtifactSet::from([HIR_OUTPUT, TYPE_OUTPUT]),
    )
}
