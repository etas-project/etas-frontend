//! A source Agent's receiver origins are local to one HIR and one type
//! arena. Unlike portable repairs, only unchanged coordinates can consume
//! this record. Replay task bindings through the normal refinement pass.
use std::sync::Arc;

use etas_effects::{
    infer::domain::{revision_codec::with_shared_rows, trace_codec::TraceCodecScope},
    pipeline::{RevisionAnalysis, RevisionCapture},
};
use etas_hir::HirExprId;
use etas_types::{
    EffectRowRef, ResolvedEffectRowInstantiation, Type, TypeOutput,
    pipeline::finalize::task_rows::refine_task_value_rows_with_changes,
};
use serde::{Deserialize, Serialize};

use super::{EFFECT_BUDGET, EffectRecord, ProjectContext, pages};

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
        let _stage = etas_utils::compiler_memory::stage("effects.cache.refine_tasks");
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

pub(crate) fn capture_agent(analysis: &RevisionAnalysis) -> Option<Vec<u8>> {
    let _stage = etas_utils::compiler_memory::stage("effects.cache.pack_analysis");
    let _trace = TraceCodecScope::enter();
    with_shared_rows(|| pages::append(Vec::with_capacity(EFFECT_BUDGET), analysis))
}

pub(super) fn pack(capture: RevisionCapture, refinements: Refinements) -> Option<Vec<u8>> {
    let RevisionCapture::Encoded(bytes, suspension) = capture else {
        return None;
    };
    // Complete the transaction only after the ordinary task row checks.
    let split = bytes.len() as u32;
    let mut bytes = pages::append(bytes, (suspension, refinements))?;
    if bytes.len() > EFFECT_BUDGET - 4 {
        return None;
    }
    bytes.extend_from_slice(&split.to_le_bytes());
    Some(bytes)
}

pub(super) fn unpack(record: EffectRecord<'_>) -> Option<(RevisionAnalysis, Refinements)> {
    record.decode_agent_facts(|bytes| {
        let (bytes, split) = bytes.split_at_checked(bytes.len().checked_sub(4)?)?;
        let (analysis, tail) =
            bytes.split_at_checked(u32::from_le_bytes(split.try_into().ok()?) as usize)?;
        let (suspension, refinements) = pages::decode(tail)?;
        let _trace = TraceCodecScope::enter();
        let mut revision: RevisionAnalysis = with_shared_rows(|| pages::decode(analysis))?;
        revision.restore_suspension(suspension);
        Some((revision, refinements))
    })
}
