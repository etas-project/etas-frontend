//! A source Agent's receiver origins are local to one HIR and one type
//! arena. Unlike portable repairs, only unchanged coordinates can consume
//! this record. Replay task bindings through the normal refinement pass.
use std::sync::Arc;

use etas_effects::{
    infer::domain::{revision_codec::with_receiver_origins, trace_codec::TraceCodecScope},
    pipeline::RevisionAnalysis,
};
use etas_hir::HirExprId;
use etas_types::{
    EffectRowRef, ResolvedEffectRowInstantiation, Type, TypeOutput,
    pipeline::finalize::task_rows::refine_task_value_rows_with_changes,
};
use serde::{Deserialize, Serialize};

use super::{EFFECT_BUDGET, EffectRecord, NodeFacts, ProjectContext, encode};

#[derive(Default, Serialize, Deserialize)]
pub(crate) struct Refinements(Vec<Step>);

type Solution = (HirExprId, Vec<(String, EffectRowRef)>);

#[derive(Serialize, Deserialize)]
struct Step {
    before: usize,
    derived: Vec<Type>,
    rows: Option<Vec<Solution>>,
}

impl Refinements {
    pub fn record(&mut self, before: usize, types: &TypeOutput) {
        let derived = types
            .store
            .iter_local_types()
            .skip(before - types.store.base_len())
            .cloned()
            .collect::<Vec<_>>();
        self.0.push(Step {
            before,
            derived,
            rows: None,
        });
    }

    pub fn changed(&mut self, solved: Vec<ResolvedEffectRowInstantiation>) {
        // The final, stable refinement is checked again by the caller.
        self.0.last_mut().expect("recorded task round").rows =
            Some(solved.into_iter().map(|v| (v.call, v.bindings)).collect());
    }

    pub fn apply(self, context: &mut ProjectContext) -> Option<()> {
        let hir = &context.hir.as_ref()?.hir;
        let mut types = context.types.clone()?;
        for step in self.0 {
            if step.before != types.store.len() {
                return None;
            }
            for row in step.derived {
                Arc::make_mut(&mut types.store).intern(row);
            }
            if let Some(rows) = step.rows {
                let solved = rows
                    .into_iter()
                    .map(|(call, bindings)| ResolvedEffectRowInstantiation { call, bindings })
                    .collect::<Vec<_>>();
                refine_task_value_rows_with_changes(hir, &mut types, &solved).ok()?;
            }
        }
        context.types = Some(types);
        Some(())
    }
}

// Cap both the on-disk record and the temporary decode buffer. Oversized
// revisions may still reuse the independent parse and body layers.
const EXPANDED: usize = 64 << 20;

pub(super) fn pack(
    analysis: RevisionAnalysis,
    nodes: NodeFacts,
    refinements: Refinements,
) -> Option<Vec<u8>> {
    let bytes = with_receiver_origins(|| encode((analysis, nodes, refinements), EXPANDED))?;
    let capacity = zstd::zstd_safe::compress_bound(bytes.len()).min(EFFECT_BUDGET);
    let mut compressed = Vec::with_capacity(capacity);
    zstd::bulk::Compressor::new(3)
        .ok()?
        .compress_to_buffer(&bytes, &mut compressed)
        .ok()?;
    Some(compressed)
}

pub(super) fn unpack(
    record: EffectRecord<'_>,
) -> Option<(RevisionAnalysis, NodeFacts, Refinements)> {
    record.decode_agent_facts(|bytes| {
        let size = zstd::zstd_safe::get_frame_content_size(bytes).ok()??;
        let capacity = usize::try_from(size).ok()?.min(EXPANDED);
        let bytes = zstd::bulk::decompress(bytes, capacity).ok()?;
        // Bincode charges for decoded primitives as well as their short
        // varint representation. Keep this allowance local to Agent facts.
        let _trace = TraceCodecScope::enter();
        let (value, used) = with_receiver_origins(|| {
            bincode::serde::borrow_decode_from_slice(
                &bytes,
                bincode::config::standard().with_limit::<{ 2 * EXPANDED }>(),
            )
        })
        .ok()?;
        (used == bytes.len()).then_some(value)
    })
}
