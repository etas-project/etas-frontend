use super::*;

/// Resolve each overload set once. Every member, including those reached
/// through an import, identifies the same ordered candidate set.
#[derive(Default)]
pub(super) struct Overloads {
    by_item: HashMap<HirItemId, Option<Arc<[HirItemId]>>>,
}

impl Overloads {
    pub(super) fn new(output: &ArtifactManifestInput<'_>) -> Self {
        let mut result = Self::default();
        let Some(hir) = output.hir.as_ref().map(|output| &output.hir) else {
            return result;
        };
        for symbols in hir.flow_overloads.values() {
            let items = symbols.iter().filter_map(|&symbol| {
                let item = symbol_source_item(symbol, hir)?;
                matches!(hir.items.get(item), Some(HirItem::Flow(flow)) if flow.symbol == symbol)
                    .then_some(item)
            }).collect::<Arc<[_]>>();
            let complete = (items.len() == symbols.len()).then_some(&items);
            for &item in items.iter() {
                result.by_item.insert(item, complete.cloned());
            }
        }
        result
    }

    pub(super) fn members(&self, item: HirItemId) -> Option<&[HirItemId]> {
        self.by_item.get(&item)?.as_deref()
    }

    /// A previous revision checks its saved edges, so the item itself must
    /// also change when a candidate is added, removed or reordered. The
    /// checked default refers to a parameter ID, not the default expression.
    pub(super) fn inputs(
        &self,
        output: &ArtifactManifestInput<'_>,
        item: HirItemId,
        flow: &etas_hir::HirFlowDecl,
    ) -> Option<blake3::Hash> {
        let group = match self.by_item.get(&item) {
            Some(group) => group.as_deref()?,
            None => &[],
        };
        let hir = &output.hir.as_ref()?.hir;
        let ItemSignature::Flow(signature) = output
            .signature_types
            .as_ref()?
            .facts
            .item_signatures
            .get(&item)?
        else {
            return None;
        };
        let interface = signature.parameter_interface.as_ref()?;
        if interface.len() != flow.params.len() || interface.len() != signature.params.len() {
            return None;
        }
        let mut defaults = Vec::new();
        for (&parameter, slot) in flow.params.iter().zip(interface) {
            if slot.default.is_some() {
                let &expr = hir.parameter_defaults.get(&parameter)?;
                let span = hir.exprs.get(expr)?.span(&hir.blocks);
                let source = output
                    .sources
                    .as_ref()?
                    .files
                    .iter()
                    .find(|file| file.id == span.source)?;
                defaults.push(
                    source
                        .text
                        .get(span.range.start.to_usize()..span.range.end.to_usize())?,
                );
            }
        }
        let mut hash = blake3::Hasher::new();
        bincode::serde::encode_into_std_write(
            (flow.symbol, group, signature, defaults),
            &mut hash,
            bincode::config::standard(),
        )
        .ok()?;
        Some(hash.finalize())
    }
}
