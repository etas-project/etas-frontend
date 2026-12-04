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
    #[serde(default)]
    applications: Option<BTreeMap<HirItemId, Vec<super::application::ApplicationImage>>>,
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
    pub(crate) fn capture(program: &crate::CheckedProgram) -> Option<Self> {
        let checked = program.residual_plans();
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
        let applications = checked
            .items()
            .map(|item| {
                let applications = checked.executable_applications(program, item).ok()?;
                Some((
                    item,
                    applications
                        .iter()
                        .map(|app| super::application::ApplicationImage::capture(app))
                        .collect(),
                ))
            })
            .collect::<Option<_>>()?;
        let monitors = Monitors {
            applications: Some(applications),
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
        if let Some(applications) = monitors.applications {
            if !applications.keys().copied().eq(checked.items()) {
                return None;
            }
            let mut bound = BTreeMap::new();
            for (item, templates) in applications {
                let owner = checked
                    .item_plans(item)
                    .next()?
                    .plan()
                    .obligations()
                    .iter()
                    .next()?
                    .identity()
                    .owner;
                let applications = templates
                    .into_iter()
                    .map(|image| image.bind(owner, checked.limits).map(Arc::new))
                    .collect::<Result<Vec<_>, _>>()
                    .ok()?;
                bound.insert(item, applications);
            }
            checked.applications = Some(bound);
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
