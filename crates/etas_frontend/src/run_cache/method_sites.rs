//! Archive compiler evidence separately from the instructions that execute it.
use super::ArchivedCallableSymbols;
use crate::{CheckedProgram, CheckedProgramData};
use etas_hir::{HirExprId, HirStmtId, SymbolDef, SymbolId};
use etas_types::{
    CheckedIndexKind, CheckedSliceKind, SymbolTypeFact, TypeFacts, TypeId,
    facts::{
        CheckedBoundMethodValueFact, CheckedMethodCallFact,
        existentials::CheckedExistentialPackFact,
    },
    method::MethodIndex,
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

#[derive(Serialize, Deserialize)]
struct AccessProofs {
    indices: HashMap<HirExprId, CheckedIndexKind>,
    slices: HashMap<HirExprId, CheckedSliceKind>,
    errors: HashMap<HirExprId, TypeId>,
    statements: HashMap<HirStmtId, TypeId>,
}

#[derive(Clone, Copy)]
pub(super) enum LayoutCoverage {
    Methods,
    Bindings,
    Accesses,
    Declarations,
}

const WITH_DECLARATIONS: &[u8; 8] = b"ETASDEC1";
const WITH_METHOD_INDEX: &[u8; 8] = b"ETASDEC2";
const WITH_ACCESSES: &[u8; 8] = b"ETASACC1";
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
    if !original.symbol_types.values().any(|fact| {
        matches!(
            fact,
            SymbolTypeFact::Flow { .. }
                | SymbolTypeFact::Tool { .. }
                | SymbolTypeFact::EffectAction { .. }
        )
    }) && lexicals.is_empty()
        && original.methods.entries().next().is_none()
        && original.checked_method_calls.is_empty()
        && original.bound_method_values.is_empty()
        && original.existential_packs.is_empty()
        && original.index_facts.is_empty()
        && original.slice_facts.is_empty()
        && original.checked_index_errors.is_empty()
        && original.stmt_types.is_empty()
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
        calls: std::mem::take(&mut types.checked_method_calls).into_map(),
        bound: std::mem::take(&mut types.bound_method_values),
        packs: std::mem::take(&mut types.existential_packs),
    };
    let raw = crate::library_hir::encode_prepared_value(&sites).ok()?;
    let methods = super::entry::pack(&raw, "method_proofs", profile)?;
    let raw = crate::library_hir::encode_prepared_value(&lexicals).ok()?;
    let lexicals = super::entry::pack(&raw, "lexical_binding_proofs", profile)?;
    let accesses = AccessProofs {
        indices: std::mem::take(&mut types.index_facts),
        slices: std::mem::take(&mut types.slice_facts),
        errors: std::mem::take(&mut types.checked_index_errors),
        statements: std::mem::take(&mut types.stmt_types),
    };
    let raw = crate::library_hir::encode_prepared_value(&accesses).ok()?;
    let accesses = super::entry::pack(&raw, "access_proofs", profile)?;
    let declarations = ArchivedCallableSymbols::separate(&mut types, profile)?;
    let compiler_methods = std::mem::take(&mut types.methods);
    let method_index = pack_method_index(&compiler_methods, profile)?;
    let mut section = WITH_METHOD_INDEX.to_vec();
    bincode::serde::encode_into_std_write(
        (methods, lexicals, accesses, declarations, method_index),
        &mut section,
        bincode::config::standard(),
    )
    .ok()?;
    Some((Arc::new(types), section))
}

pub(crate) fn pack_method_index(index: &MethodIndex, profile: &ProfileHandle) -> Option<Vec<u8>> {
    let raw = crate::library_hir::encode_prepared_value(index).ok()?;
    super::entry::pack(&raw, "compiler_method_index", profile)
}

pub(crate) fn unpack_method_index(packed: &[u8]) -> Option<Arc<MethodIndex>> {
    crate::library_hir::decode_prepared_value(&super::entry::unpack(packed)?).ok()
}

#[derive(Serialize, Deserialize)]
pub(super) struct Section<'a> {
    pub layout_format: Option<[u8; 8]>,
    pub sdk_required: bool,
    pub data: &'a [u8],
}

impl Section<'_> {
    pub(super) fn omits_method_index(&self, accepted: Option<([u8; 8], LayoutCoverage)>) -> bool {
        matches!(accepted, Some((format, LayoutCoverage::Declarations)) if self.layout_format == Some(format))
            && (self.data.is_empty() || self.data.starts_with(WITH_METHOD_INDEX))
    }

    pub fn load(
        &self,
        program: &mut CheckedProgramData,
        accepted: Option<([u8; 8], LayoutCoverage)>,
        profile: &ProfileHandle,
    ) -> Option<()> {
        if self.data.is_empty() {
            return Some(());
        }
        let coverage = accepted
            .filter(|(format, _)| Some(*format) == self.layout_format)
            .map(|(_, coverage)| coverage);
        let (methods, lexicals, accesses, declarations) = if let Some(data) =
            self.data.strip_prefix(WITH_METHOD_INDEX)
        {
            type Sections<'a> = (&'a [u8], &'a [u8], &'a [u8], &'a [u8], &'a [u8]);
            let ((methods, lexicals, accesses, declarations, index), used): (Sections<'_>, _) =
                bincode::serde::borrow_decode_from_slice(data, bincode::config::standard()).ok()?;
            if used != data.len() {
                return None;
            }
            if self.omits_method_index(accepted) {
                profile.counter(
                    "run.skipped_compiler_method_index_bytes",
                    index.len() as u64,
                );
            } else {
                Arc::make_mut(&mut program.types).methods = unpack_method_index(index)?;
            }
            (methods, Some(lexicals), Some(accesses), Some(declarations))
        } else if let Some(data) = self.data.strip_prefix(WITH_DECLARATIONS) {
            type Sections<'a> = (&'a [u8], &'a [u8], &'a [u8], &'a [u8]);
            let ((methods, lexicals, accesses, declarations), used): (Sections<'_>, _) =
                bincode::serde::borrow_decode_from_slice(data, bincode::config::standard()).ok()?;
            if used != data.len() {
                return None;
            }
            (methods, Some(lexicals), Some(accesses), Some(declarations))
        } else if let Some(data) = self.data.strip_prefix(WITH_ACCESSES) {
            let ((methods, lexicals, accesses), used): ((&[u8], &[u8], &[u8]), _) =
                bincode::serde::borrow_decode_from_slice(data, bincode::config::standard()).ok()?;
            if used != data.len() {
                return None;
            }
            (methods, Some(lexicals), Some(accesses), None)
        } else if let Some(data) = self.data.strip_prefix(WITH_BINDINGS) {
            let ((methods, lexicals), used): ((&[u8], &[u8]), _) =
                bincode::serde::borrow_decode_from_slice(data, bincode::config::standard()).ok()?;
            if used != data.len() {
                return None;
            }
            (methods, Some(lexicals), None, None)
        } else {
            (self.data, None, None, None)
        };
        if let Some(accesses) = accesses {
            if matches!(
                coverage,
                Some(LayoutCoverage::Accesses | LayoutCoverage::Declarations)
            ) {
                profile.counter("run.skipped_access_proof_bytes", accesses.len() as u64);
            } else {
                let raw = super::entry::unpack(accesses)?;
                let proofs: AccessProofs = crate::library_hir::decode_prepared_value(&raw).ok()?;
                let types = Arc::make_mut(&mut program.types);
                types.index_facts = proofs.indices;
                types.slice_facts = proofs.slices;
                types.checked_index_errors = proofs.errors;
                types.stmt_types = proofs.statements;
            }
        }
        if let Some(lexicals) = lexicals {
            if matches!(
                coverage,
                Some(
                    LayoutCoverage::Bindings
                        | LayoutCoverage::Accesses
                        | LayoutCoverage::Declarations
                )
            ) {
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
        }
        if let Some(declarations) = declarations {
            if matches!(coverage, Some(LayoutCoverage::Declarations)) {
                ArchivedCallableSymbols::attach(program, declarations, profile);
            } else {
                Arc::make_mut(&mut program.types)
                    .symbol_types
                    .extend(ArchivedCallableSymbols::decode(declarations)?);
                program.archived_callable_symbols = None;
            }
        }
        if coverage.is_some() {
            program.lowered_methods_sdk_required = Some(self.sdk_required);
            profile.counter("run.skipped_method_proof_bytes", methods.len() as u64);
        } else {
            let raw = super::entry::unpack(methods)?;
            let sites: MethodSites = crate::library_hir::decode_prepared_value(&raw).ok()?;
            let types = Arc::make_mut(&mut program.types);
            types.checked_method_calls = sites.calls.into();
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
        let source = "
            module app;
            type Counter = { value: i32 };
            impl Counter { public flow get(self) -> i32 { return self.value; } }
            flow plus(value: i32, bias: i32 = 2) -> i32 {
                var n = value;
                let nums = [n, bias];
                return nums[0] + bias;
            }
            flow main() -> i32 { return (Counter { value = plus(40) }).get(); }
        ";
        let output =
            Frontend.check_project(ProjectInput::single_source(SourceInput::anonymous(source)));
        assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
        let mut checked = output.checked.unwrap();
        let original = checked.types.clone();
        let (types, bytes) = separate(&checked, &ProfileHandle::disabled()).unwrap();
        let lookup = |name| checked.symbols.iter().find(|s| s.name == name).unwrap().id;
        let (local, param, default) = (lookup("n"), lookup("value"), lookup("bias"));
        let declaration = lookup("plus");
        assert!(original.methods.entries().next().is_some());
        assert!(!original.index_facts.is_empty() && !original.stmt_types.is_empty());
        assert!(types.index_facts.is_empty() && types.stmt_types.is_empty());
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
            .load(
                prepared,
                Some((tag, LayoutCoverage::Declarations)),
                &ProfileHandle::disabled(),
            )
            .unwrap();
        assert!(!prepared.types.symbol_types.contains_key(&local));
        assert!(!prepared.types.symbol_types.contains_key(&declaration));
        assert_eq!(
            prepared.compiler_symbol_type(&declaration),
            original.symbol_types.get(&declaration)
        );
        assert!(prepared.types.index_facts.is_empty() && prepared.types.stmt_types.is_empty());
        assert!(prepared.types.methods.entries().next().is_none());
        section
            .load(prepared, None, &ProfileHandle::disabled())
            .unwrap();
        assert_eq!(prepared.types.symbol_types, original.symbol_types);
        assert_eq!(
            prepared.types.methods.entries().collect::<Vec<_>>(),
            original.methods.entries().collect::<Vec<_>>(),
        );
        assert_eq!(prepared.types.index_facts, original.index_facts);
        assert_eq!(prepared.types.stmt_types, original.stmt_types);
        assert_eq!(
            prepared.types.checked_index_errors,
            original.checked_index_errors
        );
    }
}
