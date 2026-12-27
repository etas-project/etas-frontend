use etas_core::Span;
use etas_hir::{
    HirArg, HirBlockId, HirExprId, HirGenericArg, HirHandlerArmId, HirPatId, HirStmtId,
    ResolvedActionRef, SymbolId,
};

use crate::intraprocedural::{AbstractDomain, Control};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UnhandledReason {
    pub hook: &'static str,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AnalysisStep<D> {
    Handled(D),
    Unhandled { state: D, reason: UnhandledReason },
}

impl<D> AnalysisStep<D> {
    pub fn handled(state: D) -> Self {
        Self::Handled(state)
    }

    pub fn unhandled(state: D, hook: &'static str) -> Self {
        Self::Unhandled {
            state,
            reason: UnhandledReason { hook },
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HandleParts<D>
where
    D: AbstractDomain,
{
    pub body: Control<D>,
    pub handler: HandlerParts<D>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HandlerParts<D>
where
    D: AbstractDomain,
{
    Expr {
        expr: HirExprId,
        control: Control<D>,
    },
}

impl<D> HandleParts<D>
where
    D: AbstractDomain,
{
    pub fn into_joined_control(self) -> Control<D> {
        let mut joined = self.body;
        match self.handler {
            HandlerParts::Expr { control, .. } => {
                joined.join_assign(&control);
            }
        }
        joined
    }
}

pub trait HirAnalysisSemantics {
    type Domain: AbstractDomain;

    fn analysis_context(&self) -> &crate::HirAnalysisContext;

    fn incomplete_facts(&mut self, state: Self::Domain) -> Self::Domain;

    /// Opt in only when repeating a body on the same abstract input is
    /// idempotent. A change to any additional input must advance this epoch.
    fn loop_transfer_epoch(&self) -> Option<u64> {
        None
    }

    fn same_loop_input(&self, _first: &Self::Domain, _last: &Self::Domain) -> bool {
        false
    }

    fn join_loop_state(
        &mut self,
        _body: HirBlockId,
        state: &mut Self::Domain,
        back_edge: &Self::Domain,
    ) -> bool {
        etas_utils::JoinSemiLattice::join_assign(state, back_edge)
    }

    fn loop_fixpoint_incomplete(&mut self, _body: HirBlockId, state: Self::Domain) -> Self::Domain {
        self.incomplete_facts(state)
    }

    /// Returns a checked upper bound for a `for` statement when this analysis
    /// can model every iteration and its exits explicitly.
    fn bounded_for_iterations(&self, _stmt: HirStmtId) -> Option<usize> {
        None
    }

    fn after_bounded_for(&mut self, stmt: HirStmtId, state: Self::Domain) -> Self::Domain {
        self.after_stmt(stmt, state)
    }

    fn bounded_for_break(&mut self, _stmt: HirStmtId, state: Self::Domain) -> Self::Domain {
        state
    }

    fn unhandled_semantics(
        &mut self,
        _reason: UnhandledReason,
        state: Self::Domain,
    ) -> Self::Domain {
        self.incomplete_facts(state)
    }

    fn before_stmt(&mut self, _stmt: HirStmtId, state: Self::Domain) -> Self::Domain {
        state
    }

    fn enter_block(&mut self, _block: HirBlockId, state: Self::Domain) -> Self::Domain {
        state
    }

    fn record_shorthand(
        &mut self,
        _symbol: SymbolId,
        _span: Span,
        state: Self::Domain,
    ) -> Self::Domain {
        state
    }

    fn begin_loop(&mut self, _body: etas_hir::HirBlockId, state: Self::Domain) -> Self::Domain {
        state
    }

    fn end_loop(&mut self, _body: etas_hir::HirBlockId, state: Self::Domain) -> Self::Domain {
        state
    }

    fn end_loop_control(
        &mut self,
        body: HirBlockId,
        control: Control<Self::Domain>,
    ) -> Control<Self::Domain> {
        control.map_states(|state| self.end_loop(body, state))
    }

    fn after_stmt(&mut self, _stmt: HirStmtId, state: Self::Domain) -> Self::Domain {
        state
    }

    fn before_expr(&mut self, _expr: HirExprId, state: Self::Domain) -> Self::Domain {
        state
    }

    fn begin_limit_bounds(&mut self, _expr: HirExprId, state: Self::Domain) -> Self::Domain {
        state
    }

    fn finish_limit_bounds(
        &mut self,
        _expr: HirExprId,
        _entry: Self::Domain,
        control: Control<Self::Domain>,
    ) -> Control<Self::Domain> {
        control
    }

    fn after_expr(&mut self, _expr: HirExprId, state: Self::Domain) -> Self::Domain {
        state
    }

    /// Bind an arm's pattern after its scrutinee completes and before its body.
    fn begin_match_arm(
        &mut self,
        _expr: HirExprId,
        _scrutinee: HirExprId,
        _pattern: HirPatId,
        state: Self::Domain,
    ) -> Self::Domain {
        state
    }

    /// Bind the element pattern after evaluating the iterable and before analyzing its body.
    fn begin_for_body(
        &mut self,
        _stmt: HirStmtId,
        _iterable: HirExprId,
        _pattern: HirPatId,
        state: Self::Domain,
    ) -> Self::Domain {
        state
    }

    fn after_expr_control(
        &mut self,
        expr: HirExprId,
        control: Control<Self::Domain>,
    ) -> Control<Self::Domain> {
        control.map_states(|state| self.after_expr(expr, state))
    }

    /// Runs only when the return operand completes normally. Nested returns
    /// have already left that channel and must not be relabeled by an outer one.
    fn return_value(
        &mut self,
        _stmt: HirStmtId,
        _value: Option<HirExprId>,
        state: Self::Domain,
    ) -> Self::Domain {
        state
    }

    fn begin_handler_arm(&mut self, _arm: HirHandlerArmId, state: Self::Domain) -> Self::Domain {
        state
    }

    fn perform(
        &mut self,
        expr: HirExprId,
        action: &ResolvedActionRef,
        generic_args: &[HirGenericArg],
        args: &[HirArg],
        span: Span,
        state: Self::Domain,
    ) -> AnalysisStep<Self::Domain>;

    /// Invocation bindings run after supplied expressions and before the body.
    fn bind_call_arguments(&mut self, _call: HirExprId, state: Self::Domain) -> Self::Domain {
        state
    }

    fn direct_call(
        &mut self,
        call: HirExprId,
        callee: HirExprId,
        span: Span,
        state: Self::Domain,
    ) -> AnalysisStep<Self::Domain>;

    fn method_call(
        &mut self,
        expr: HirExprId,
        span: Span,
        state: Self::Domain,
    ) -> AnalysisStep<Self::Domain>;

    fn spec_method_call(
        &mut self,
        _expr: HirExprId,
        _span: Span,
        state: Self::Domain,
    ) -> AnalysisStep<Self::Domain> {
        AnalysisStep::unhandled(state, "spec_method_call")
    }

    fn stage_compose(
        &mut self,
        expr: HirExprId,
        span: Span,
        state: Self::Domain,
    ) -> AnalysisStep<Self::Domain>;

    /// An invocation unit can analyze already captured stage values rather
    /// than evaluating the expressions that originally constructed them.
    fn stage_targets_are_captured(&self, _expr: HirExprId, _state: &Self::Domain) -> bool {
        false
    }

    fn pipeline(
        &mut self,
        expr: HirExprId,
        span: Span,
        state: Self::Domain,
    ) -> AnalysisStep<Self::Domain>;

    fn try_expr(
        &mut self,
        expr: HirExprId,
        span: Span,
        state: Self::Domain,
    ) -> AnalysisStep<Self::Domain>;

    fn begin_try_operand(&mut self, _expr: HirExprId, state: Self::Domain) -> Self::Domain {
        state
    }

    fn begin_handle_body(&mut self, _expr: HirExprId, state: Self::Domain) -> Self::Domain {
        state
    }

    fn try_expr_control(
        &mut self,
        expr: HirExprId,
        span: Span,
        _entry: Self::Domain,
        control: Control<Self::Domain>,
    ) -> Control<Self::Domain> {
        control.with_normal_processed(|state| match self.try_expr(expr, span, state) {
            AnalysisStep::Handled(state) => Control::normal(state),
            AnalysisStep::Unhandled { state, reason } => {
                Control::normal(self.unhandled_semantics(reason, state))
            }
        })
    }

    fn handle_expr(
        &mut self,
        expr: HirExprId,
        span: Span,
        state: Self::Domain,
    ) -> AnalysisStep<Self::Domain>;

    fn handle_expr_control(
        &mut self,
        expr: HirExprId,
        span: Span,
        _entry: Self::Domain,
        parts: HandleParts<Self::Domain>,
    ) -> Control<Self::Domain> {
        let state = parts.into_joined_control().into_joined_domain();
        match self.handle_expr(expr, span, state) {
            AnalysisStep::Handled(state) => Control::normal(state),
            AnalysisStep::Unhandled { state, reason } => {
                Control::normal(self.unhandled_semantics(reason, state))
            }
        }
    }

    fn lambda_boundary(
        &mut self,
        expr: HirExprId,
        span: Span,
        state: Self::Domain,
    ) -> AnalysisStep<Self::Domain>;

    fn handler_boundary(
        &mut self,
        expr: HirExprId,
        span: Span,
        state: Self::Domain,
    ) -> AnalysisStep<Self::Domain>;
}
