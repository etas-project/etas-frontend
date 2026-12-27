use etas_hir::{HirExprId, HirHandlerArmId};

use crate::intraprocedural::{AbstractDomain, Control};

use super::{AnalysisUnit, CallSite, CallTarget, HirAnalysisBody, UnitContext};

pub trait InterproceduralSemantics {
    type Unit: AnalysisUnit;
    type Domain: AbstractDomain;
    type Summary: AbstractDomain;

    fn body_of(&self, unit: Self::Unit) -> HirAnalysisBody;

    fn begin_component(&mut self, _units: &[Self::Unit], _cyclic: bool) {}

    fn end_component(
        &mut self,
        _units: &[Self::Unit],
        _summaries: &mut super::SummaryStore<Self::Unit, Self::Summary>,
    ) {
    }

    /// Select the unit whose transfer or call discovery is about to read analysis facts.
    fn select_unit(&mut self, _unit: Self::Unit) {}

    fn begin_unit(&mut self, context: UnitContext<Self::Unit>) -> Self::Domain;

    fn end_unit(
        &mut self,
        context: UnitContext<Self::Unit>,
        exit: Control<Self::Domain>,
    ) -> Self::Summary;

    fn stabilize_summary(
        &mut self,
        _context: UnitContext<Self::Unit>,
        summary: Self::Summary,
        _current: Option<&Self::Summary>,
    ) -> Self::Summary {
        summary
    }

    fn external_summary(&mut self, context: UnitContext<Self::Unit>) -> Self::Summary;

    fn missing_summary(&mut self, context: UnitContext<Self::Unit>) -> Self::Summary;

    /// May be false only if the body cannot add edges or publish facts
    /// during discovery. Summary transfer still runs for every dirty unit.
    fn needs_body_discovery(&self, _unit: Self::Unit) -> bool {
        true
    }

    /// Recollect edges for an otherwise reusable transfer. Implementations
    /// must invalidate bodies whose summaries or recursive inputs can change.
    fn refresh_edges(&self, _unit: Self::Unit) -> bool {
        false
    }

    fn unit_dependencies(&self, _unit: Self::Unit) -> Vec<Self::Unit> {
        Vec::new()
    }

    fn call_target(
        &mut self,
        context: UnitContext<Self::Unit>,
        call: HirExprId,
        callee: HirExprId,
        state: &Self::Domain,
    ) -> CallTarget<Self::Unit>;

    fn method_call_target(
        &mut self,
        _context: UnitContext<Self::Unit>,
        _call: HirExprId,
        _state: &Self::Domain,
    ) -> Option<Self::Unit> {
        None
    }

    fn spec_method_call_target(
        &mut self,
        _context: UnitContext<Self::Unit>,
        _call: HirExprId,
        _state: &Self::Domain,
    ) -> Option<Self::Unit> {
        None
    }

    fn handler_arm_dependency(
        &mut self,
        _context: UnitContext<Self::Unit>,
        _arm: HirHandlerArmId,
    ) -> Option<Self::Unit> {
        None
    }

    fn anonymous_flow_dependency(
        &mut self,
        _context: UnitContext<Self::Unit>,
        _expr: HirExprId,
    ) -> Option<Self::Unit> {
        None
    }

    fn expression_dependencies(
        &mut self,
        _context: UnitContext<Self::Unit>,
        _expr: HirExprId,
    ) -> Vec<Self::Unit> {
        Vec::new()
    }

    fn direct_call(
        &mut self,
        context: UnitContext<Self::Unit>,
        site: CallSite<Self::Unit>,
        callee: Self::Unit,
        summary: &Self::Summary,
        state: Self::Domain,
    ) -> Self::Domain;

    fn dynamic_call(
        &mut self,
        context: UnitContext<Self::Unit>,
        site: CallSite<Self::Unit>,
        state: Self::Domain,
    ) -> Self::Domain;

    fn external_call(
        &mut self,
        context: UnitContext<Self::Unit>,
        site: CallSite<Self::Unit>,
        state: Self::Domain,
    ) -> Self::Domain;

    fn incomplete_call(
        &mut self,
        context: UnitContext<Self::Unit>,
        site: CallSite<Self::Unit>,
        state: Self::Domain,
    ) -> Self::Domain;
}
