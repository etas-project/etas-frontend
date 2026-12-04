//! Optional compiler evidence for method sites. The matching executable layout
//! already contains the selected targets, witness slots and default argument ABI.
use crate::{CheckedProgram, CheckedProgramData};
use etas_hir::HirExprId;
use etas_types::{
    TypeFacts,
    facts::{
        CheckedBoundMethodValueFact, CheckedMethodCallFact,
        existentials::CheckedExistentialPackFact,
    },
};
use etas_utils::ProfileHandle;
use serde::{Deserialize, Serialize};
use std::{collections::HashMap, sync::Arc};

#[derive(Serialize, Deserialize)]
struct MethodSites {
    calls: HashMap<HirExprId, CheckedMethodCallFact>,
    bound: HashMap<HirExprId, CheckedBoundMethodValueFact>,
    packs: HashMap<HirExprId, CheckedExistentialPackFact>,
}

pub(super) fn separate(
    program: &CheckedProgram,
    profile: &ProfileHandle,
) -> Option<(Arc<TypeFacts>, Vec<u8>)> {
    if program.methods_in_prepared_layouts() {
        return None;
    }
    let original = &program.types;
    if original.checked_method_calls.is_empty()
        && original.bound_method_values.is_empty()
        && original.existential_packs.is_empty()
    {
        return Some((original.clone(), Vec::new()));
    }
    let mut types = original.as_ref().clone();
    let sites = MethodSites {
        calls: std::mem::take(&mut types.checked_method_calls),
        bound: std::mem::take(&mut types.bound_method_values),
        packs: std::mem::take(&mut types.existential_packs),
    };
    let raw = crate::library_hir::encode_prepared_value(&sites).ok()?;
    Some((
        Arc::new(types),
        super::entry::pack(&raw, "method_proofs", profile)?,
    ))
}

#[derive(Serialize, Deserialize)]
pub(super) struct Section<'a> {
    pub layout_format: Option<[u8; 8]>,
    pub sdk_required: bool,
    pub data: &'a [u8],
}

impl Section<'_> {
    pub fn load(
        &self,
        program: &mut CheckedProgramData,
        accepted: Option<[u8; 8]>,
        profile: &ProfileHandle,
    ) -> Option<()> {
        if self.data.is_empty() {
            return Some(());
        }
        if accepted.is_some() && accepted == self.layout_format {
            program.lowered_methods_sdk_required = Some(self.sdk_required);
            profile.counter("run.skipped_method_proof_bytes", self.data.len() as u64);
        } else {
            let raw = super::entry::unpack(self.data)?;
            let sites: MethodSites = crate::library_hir::decode_prepared_value(&raw).ok()?;
            let types = Arc::make_mut(&mut program.types);
            types.checked_method_calls = sites.calls;
            types.bound_method_values = sites.bound;
            types.existential_packs = sites.packs;
        }
        Some(())
    }
}
