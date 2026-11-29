//! One portable rule template per checked trace conformance, shared by all
//! its source obligations. The same linker builds source and archived plans.
use super::*;
use etas_code::{
    descriptor::DescriptorLimits,
    residual::{
        identity::{ObligationIdentityInputs, PlanHash},
        monitor::TraceMonitorImage,
    },
};
use serde::{Deserialize, Serialize};

#[derive(Serialize, Deserialize)]
pub struct TracePlanImage {
    hash: PlanHash,
    monitor: TraceMonitorImage,
    obligations: Vec<ObligationIdentityInputs>,
}

impl TracePlanImage {
    pub fn capture(plan: &SemanticResidualPlan) -> Option<Self> {
        let first = plan.obligations().iter().next()?;
        let SemanticPlanComponent::Trace(component) = plan.component_for(first.id())? else {
            return None;
        };
        let monitor = component.monitor();
        let mut obligations = Vec::with_capacity(plan.obligations().len());
        for obligation in plan.obligations().iter() {
            if !matches!(obligation.kind(), ResidualKind::TraceContract { monitor: id } if *id == monitor.template_id())
            {
                return None;
            }
            obligations.push(obligation.identity().clone());
        }
        Some(Self {
            hash: plan.hash(),
            monitor: TraceMonitorImage::capture(monitor),
            obligations,
        })
    }

    pub fn restore(self, descriptors: DescriptorLimits) -> Option<SemanticResidualPlan> {
        let limits = ResidualPlanLimits::default();
        let monitor = self.monitor.restore(limits.monitor, descriptors)?;
        let plan = build(&monitor, self.obligations, limits).ok()?;
        (plan.hash() == self.hash).then_some(plan)
    }
}

pub(super) fn build(
    monitor: &TraceComponentMonitor,
    identities: Vec<ObligationIdentityInputs>,
    limits: ResidualPlanLimits,
) -> Result<SemanticResidualPlan, ResidualPlanFailure> {
    let layout = BindingLayout::new(BTreeMap::new(), limits.layout)
        .map_err(|e| ResidualPlanFailure::Plan(format!("{e:?}")))?;
    let mut obligations = ResidualObligationSet::new(limits.obligation_set());
    let mut components = Vec::with_capacity(identities.len());
    let mut mappings = Vec::with_capacity(identities.len());
    for identity in identities {
        let obligation = ResidualObligation::new(
            identity,
            ResidualKind::TraceContract {
                monitor: monitor.template_id(),
            },
            layout.id(),
            limits.identity,
        )
        .map_err(|e| ResidualPlanFailure::Identity(format!("{e:?}")))?;
        let component = monitor
            .compile_component(obligation.clone(), &layout, limits.component())
            .map_err(|e| ResidualPlanFailure::Plan(format!("{e:?}")))?;
        mappings.push(SemanticPlanMapping {
            obligation: obligation.id(),
            component: component.id(),
        });
        if !obligations
            .insert(obligation)
            .map_err(|e| ResidualPlanFailure::Plan(format!("{e:?}")))?
        {
            return Err(ResidualPlanFailure::Plan(
                "duplicate residual obligation identity".into(),
            ));
        }
        components.push(SemanticPlanComponent::Trace(Box::new(component)));
    }
    SemanticResidualPlan::build(
        obligations,
        components,
        vec![layout],
        mappings,
        limits.plan(),
    )
    .map_err(|e| ResidualPlanFailure::Plan(format!("{e:?}")))
}
