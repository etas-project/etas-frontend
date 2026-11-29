//! Checked entry images carry monitor rules and owner revisions. Site bindings
//! and mutable invocation state are established by the executing interpreter.
use super::*;
use etas_code::residual::{model::ResidualKind, target::validate_backend_support};
use etas_effects::residual::TracePlanImage;
use serde::{Deserialize, Serialize};

// Identity metadata includes tagged descriptor data and uses self-describing CBOR.
#[derive(Serialize, Deserialize)]
pub(crate) struct ResidualImage(Option<Vec<u8>>);

#[derive(Serialize, Deserialize)]
struct Monitors {
    identities: Arc<DefinitionIdentityIndex>,
    limits: DescriptorLimits,
    foreign_type_bindings: bool,
    revisions: BTreeMap<HirItemId, RevisionInputs>,
    plans: Vec<Plan>,
}

#[derive(Serialize, Deserialize)]
struct Plan {
    item: HirItemId,
    type_fact_index: usize,
    rules: TracePlanImage,
    references: BTreeSet<ResidualObligationRef>,
}

impl ResidualImage {
    pub(crate) fn capture(checked: &CheckedResidualPlans) -> Option<Self> {
        if checked.is_empty() {
            return Some(Self(None));
        }
        let binding = checked.binding()?;
        let mut plans = Vec::with_capacity(checked.plans.len());
        for plan in checked.plans() {
            plans.push(Plan {
                item: plan.item,
                type_fact_index: plan.type_fact_index,
                rules: TracePlanImage::capture(&plan.plan)?,
                references: plan.references.clone(),
            });
        }
        let monitors = Monitors {
            plans,
            identities: checked.identities.clone()?,
            foreign_type_bindings: checked.foreign_type_bindings,
            limits: checked.limits,
            revisions: binding
                .revisions
                .iter()
                .map(|(item, rev)| (*item, rev.inputs().clone()))
                .collect(),
        };
        let mut bytes = Vec::new();
        ciborium::ser::into_writer(&monitors, &mut bytes).ok()?;
        Some(Self(Some(bytes)))
    }

    pub(crate) fn restore(
        self,
        target: &ResidualTargetCapabilities,
    ) -> Option<CheckedResidualPlans> {
        let mut checked = CheckedResidualPlans::empty_for_target(target.clone());
        let Some(bytes) = self.0 else {
            return Some(checked);
        };
        let monitors: Monitors = ciborium::de::from_reader(bytes.as_slice()).ok()?;
        checked.identities = Some(monitors.identities);
        checked.foreign_type_bindings = monitors.foreign_type_bindings;
        checked.limits = monitors.limits;
        for entry in monitors.plans {
            let plan = entry.rules.restore(monitors.limits)?;
            let first = plan.obligations().iter().next()?;
            let contract = first.identity().contract;
            let ResidualKind::TraceContract { monitor } = *first.kind() else {
                return None;
            };
            let support = validate_backend_support(&plan, target).ok()?;
            checked
                .by_item
                .entry(entry.item)
                .or_default()
                .push(checked.plans.len());
            checked.plans.push(Arc::new(CheckedResidualPlan {
                item: entry.item,
                type_fact_index: entry.type_fact_index,
                contract,
                monitor,
                references: entry.references,
                plan: Arc::new(plan),
                support,
            }));
        }
        let revisions = monitors
            .revisions
            .into_iter()
            .map(|(item, inputs)| (item, RevisionInfo::new(inputs)))
            .collect();
        let binding = checked.bind_revisions(revisions).ok()?;
        Some(checked.with_binding(binding))
    }
}
