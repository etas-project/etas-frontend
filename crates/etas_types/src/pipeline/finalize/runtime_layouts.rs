use crate::{
    CallableSignature, ItemSignature, TypeFacts, TypeId, TypeInterner, TypeSubstitutionError,
};

pub(super) fn materialize(
    facts: &TypeFacts,
    interner: &mut TypeInterner,
) -> Result<(), TypeSubstitutionError> {
    // Dense IDs permit one bit per candidate instead of a duplicate root
    // entry per expression. Invalid IDs must still reach the verifier.
    let mut roots = Roots {
        seen: vec![0; interner.store().len().div_ceil(64)],
        values: Vec::new(),
    };
    roots.extend(
        facts
            .expr_types
            .values()
            .copied()
            .chain(facts.stmt_types.values().copied())
            .chain(facts.pattern_types.values().copied()),
    );
    for signature in facts.item_signatures.values() {
        match signature {
            ItemSignature::Flow(signature) | ItemSignature::Tool(signature) => {
                callable_roots(signature, &mut roots)
            }
            ItemSignature::Agent(signature) => {
                if let Some(callable) = signature.callable() {
                    callable_roots(callable, &mut roots);
                }
            }
            ItemSignature::TopLevelLet(signature) => roots.push(signature.ty),
        }
    }
    for projections in facts.field_projections.values() {
        for projection in projections {
            roots.extend([projection.receiver, projection.output]);
        }
    }
    for call in facts.std_intrinsic_calls.values() {
        roots.push(call.callable_type);
        callable_roots(&call.signature, &mut roots);
    }
    // The materializer sorts and deduplicates the complete root set.
    crate::ty::TypeRepresentationMaterializer::with_acyclic_enum_payloads(
        interner.store(),
        &facts.enum_layouts,
    )?
    .materialize(interner, roots.values)
}

struct Roots {
    seen: Vec<u64>,
    values: Vec<TypeId>,
}

impl Roots {
    fn push(&mut self, id: TypeId) {
        if let Some(word) = self.seen.get_mut(id.0 as usize / 64) {
            let mask = 1u64 << (id.0 % 64);
            if *word & mask != 0 {
                return;
            }
            *word |= mask;
        }
        self.values.push(id);
    }

    fn extend(&mut self, ids: impl IntoIterator<Item = TypeId>) {
        for id in ids {
            self.push(id);
        }
    }
}

fn callable_roots(signature: &CallableSignature, roots: &mut Roots) {
    roots.extend(signature.params.iter().copied());
    roots.push(signature.output);
}
