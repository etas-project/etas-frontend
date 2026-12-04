//! Optional compiler evidence for method sites. The matching executable layout
//! already contains the selected targets, witness slots and default argument ABI.
use crate::{CheckedProgram, CheckedProgramData};
use etas_hir::{HirExprId, SymbolDef, SymbolId};
use etas_types::{
    SymbolTypeFact, TypeFacts, TypeId,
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

const WITH_BINDINGS: &[u8; 8] = b"ETASBND1";

#[derive(Serialize, Deserialize)]
enum LexicalBinding {
    Local(bool),
    Parameter,
    Field,
}

impl LexicalBinding {
    fn checked(
        program: &CheckedProgram,
        symbol: SymbolId,
        fact: &SymbolTypeFact,
    ) -> Option<(TypeId, Self)> {
        match fact {
            SymbolTypeFact::Local { ty, mutable } => Some((*ty, Self::Local(*mutable))),
            SymbolTypeFact::Field { ty } => Some((*ty, Self::Field)),
            // Type binders and authored defaults are also declarations used by
            // compiler and descriptor services. Ordinary parameters are frame slots.
            SymbolTypeFact::Param { ty }
                if matches!(
                    program.symbols.get(symbol).map(|s| &s.def),
                    Some(SymbolDef::Param { .. })
                ) && !program.parameter_defaults.contains_key(&symbol) =>
            {
                Some((*ty, Self::Parameter))
            }
            _ => None,
        }
    }
    fn into_fact(self, ty: TypeId) -> SymbolTypeFact {
        match self {
            Self::Local(mutable) => SymbolTypeFact::Local { ty, mutable },
            Self::Parameter => SymbolTypeFact::Param { ty },
            Self::Field => SymbolTypeFact::Field { ty },
        }
    }
}

pub(super) fn separate(
    program: &CheckedProgram,
    profile: &ProfileHandle,
) -> Option<(Arc<TypeFacts>, Vec<u8>)> {
    if program.methods_in_prepared_layouts() {
        return None;
    }
    let original = &program.types;
    let mut lexicals: Vec<_> = original
        .symbol_types
        .iter()
        .filter_map(|(&symbol, fact)| {
            let (ty, kind) = LexicalBinding::checked(program, symbol, fact)?;
            Some((symbol, ty, kind))
        })
        .collect();
    if lexicals.is_empty()
        && original.checked_method_calls.is_empty()
        && original.bound_method_values.is_empty()
        && original.existential_packs.is_empty()
    {
        return Some((original.clone(), Vec::new()));
    }
    let mut types = original.as_ref().clone();
    lexicals.sort_unstable_by_key(|l| l.0);
    for &(symbol, _, _) in &lexicals {
        types.symbol_types.remove(&symbol);
    }
    types.symbol_types.shrink_to_fit();
    let sites = MethodSites {
        calls: std::mem::take(&mut types.checked_method_calls),
        bound: std::mem::take(&mut types.bound_method_values),
        packs: std::mem::take(&mut types.existential_packs),
    };
    let raw = crate::library_hir::encode_prepared_value(&sites).ok()?;
    let methods = super::entry::pack(&raw, "method_proofs", profile)?;
    let raw = crate::library_hir::encode_prepared_value(&lexicals).ok()?;
    let lexicals = super::entry::pack(&raw, "lexical_binding_proofs", profile)?;
    let mut section = WITH_BINDINGS.to_vec();
    bincode::serde::encode_into_std_write(
        (methods, lexicals),
        &mut section,
        bincode::config::standard(),
    )
    .ok()?;
    Some((Arc::new(types), section))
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
        has_bindings: bool,
        profile: &ProfileHandle,
    ) -> Option<()> {
        if self.data.is_empty() {
            return Some(());
        }
        let matched = accepted.is_some() && accepted == self.layout_format;
        let methods = if let Some(data) = self.data.strip_prefix(WITH_BINDINGS) {
            let ((methods, lexicals), used): ((&[u8], &[u8]), _) =
                bincode::serde::borrow_decode_from_slice(data, bincode::config::standard()).ok()?;
            if used != data.len() {
                return None;
            }
            if matched && has_bindings {
                profile.counter(
                    "run.skipped_lexical_binding_proof_bytes",
                    lexicals.len() as u64,
                );
            } else {
                let raw = super::entry::unpack(lexicals)?;
                let slots: Vec<(SymbolId, TypeId, LexicalBinding)> =
                    crate::library_hir::decode_prepared_value(&raw).ok()?;
                Arc::make_mut(&mut program.types).symbol_types.extend(
                    slots
                        .into_iter()
                        .map(|(symbol, ty, kind)| (symbol, kind.into_fact(ty))),
                );
            }
            methods
        } else {
            self.data
        };
        if matched {
            program.lowered_methods_sdk_required = Some(self.sdk_required);
            profile.counter("run.skipped_method_proof_bytes", methods.len() as u64);
        } else {
            let raw = super::entry::unpack(methods)?;
            let sites: MethodSites = crate::library_hir::decode_prepared_value(&raw).ok()?;
            let types = Arc::make_mut(&mut program.types);
            types.checked_method_calls = sites.calls;
            types.bound_method_values = sites.bound;
            types.existential_packs = sites.packs;
        }
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Frontend, ProjectInput, SourceInput};

    #[test]
    fn prepared_slots_release_lexical_facts_while_compiler_inspection_restores_them() {
        let source = "module app; flow plus(value: i32, bias: i32 = 2) -> i32 { var n = value; return n + bias; } flow main() -> i32 { return plus(40); }";
        let output =
            Frontend.check_project(ProjectInput::single_source(SourceInput::anonymous(source)));
        assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
        let mut checked = output.checked.unwrap();
        let original = checked.types.clone();
        let (types, bytes) = separate(&checked, &ProfileHandle::disabled()).unwrap();
        let lookup = |name| checked.symbols.iter().find(|s| s.name == name).unwrap().id;
        let (local, param, default) = (lookup("n"), lookup("value"), lookup("bias"));
        assert!(!types.symbol_types.contains_key(&local));
        assert!(!types.symbol_types.contains_key(&param));
        assert!(types.symbol_types.contains_key(&default));
        let prepared = Arc::make_mut(&mut checked);
        prepared.types = types;
        let tag = *b"TESTSLOT";
        let section = Section {
            layout_format: Some(tag),
            sdk_required: false,
            data: &bytes,
        };
        section
            .load(prepared, Some(tag), true, &ProfileHandle::disabled())
            .unwrap();
        assert!(!prepared.types.symbol_types.contains_key(&local));
        section
            .load(prepared, None, false, &ProfileHandle::disabled())
            .unwrap();
        assert_eq!(prepared.types.symbol_types, original.symbol_types);
    }
}
