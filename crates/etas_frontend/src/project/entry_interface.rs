//! Host-facing entry contracts, resolved while the checked revision is available.
use etas_effects::{HostRequirementKind, InterpreterSupport, RequirementFact, TraceSpecClauseFact};
use etas_hir::{HirItem, HirItemId};
use etas_types::{ItemSignature, PrimitiveType, Type};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

#[derive(Debug, Default, serde::Serialize, serde::Deserialize, etas_core::RetainedSize)]
pub(crate) struct EntryInterfaces {
    argument_arrays: BTreeSet<HirItemId>,
    console_items: BTreeSet<HirItemId>,
    traces: BTreeMap<HirItemId, Vec<TraceSpecClauseFact>>,
}

impl EntryInterfaces {
    pub(crate) fn lower(
        hir: &etas_hir::HirRevision,
        types: &etas_types::TypeFacts,
        store: &etas_types::TypeStore,
        effects: &etas_effects::EffectFacts,
        entry: Option<HirItemId>,
    ) -> Arc<Self> {
        let mut interfaces = Self::default();
        for (&item, signature) in &types.item_signatures {
            if matches!(signature, ItemSignature::Flow(s) if matches!(s.params.as_slice(),
                [ty] if matches!(store.get(*ty), Some(Type::Array(inner))
                    if matches!(store.get(*inner), Some(Type::Primitive(PrimitiveType::String))))))
                && matches!(hir.items.get(item), Some(HirItem::Flow(_)))
            {
                interfaces.argument_arrays.insert(item);
            }
        }
        for (&item, support) in &effects.interpreter_support.items {
            if includes_console(support) {
                interfaces.console_items.insert(item);
            }
        }
        if let (Some(entry), Some(support)) = (entry, &effects.interpreter_support.entry) {
            if includes_console(support) {
                interfaces.console_items.insert(entry);
            } else {
                interfaces.console_items.remove(&entry);
            }
        }
        let mut clauses = BTreeMap::<_, BTreeSet<_>>::new();
        for (&item, requirements) in &effects.requirements.items {
            for requirement in requirements.iter() {
                if let RequirementFact::TraceSpec(policy) = requirement {
                    clauses.entry(item).or_default().insert(policy.clone());
                }
            }
        }
        for (&item, policies) in &effects.trace_specs.items {
            clauses
                .entry(item)
                .or_default()
                .extend(policies.iter().cloned());
        }
        for (&item, summary) in &effects.item_effects {
            for requirement in summary.trace_spec_obligations.iter() {
                if let RequirementFact::TraceSpec(policy) = requirement {
                    clauses.entry(item).or_default().insert(policy.clone());
                }
            }
        }
        interfaces.traces = clauses
            .into_iter()
            .filter(|(_, set)| !set.is_empty())
            .map(|(id, set)| (id, set.into_iter().collect()))
            .collect();
        Arc::new(interfaces)
    }
}

fn includes_console(support: &InterpreterSupport) -> bool {
    match support {
        InterpreterSupport::LocalOnly | InterpreterSupport::Rejected(_) => false,
        InterpreterSupport::RequiresHost(host) => {
            host.kinds.contains(&HostRequirementKind::Console)
        }
        InterpreterSupport::RequiresInterpreterOrchestration(services) => {
            services.host.kinds.contains(&HostRequirementKind::Console)
        }
    }
}

impl crate::CheckedProgramData {
    pub fn entry_accepts_string_array(&self, item: HirItemId) -> bool {
        self.entry_interfaces.argument_arrays.contains(&item)
    }
    pub fn entry_uses_console(&self, item: HirItemId) -> bool {
        self.entry_interfaces.console_items.contains(&item)
    }
    pub fn entry_trace_clauses(&self, item: HirItemId) -> &[TraceSpecClauseFact] {
        self.entry_interfaces
            .traces
            .get(&item)
            .map_or(&[], Vec::as_slice)
    }
}
