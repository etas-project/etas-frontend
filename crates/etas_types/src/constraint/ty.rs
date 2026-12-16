use crate::{CallableGenericParam, ConstraintOrigin, EffectRowRef, TypeId};

#[derive(
    Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub enum CallableGenericArg {
    Type(TypeId),
    EffectRow(EffectRowRef),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NumericLiteralKind {
    Integer,
    Float,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AssignabilityReason {
    Annotation,
    Constructor,
    Return,
    Argument,
    Branch,
    Pattern,
    HandlerPattern,
    HandlerResume,
    Finish,
    Assignment,
    Other,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HandlerActionCandidate {
    pub signature: crate::EffectActionSignature,
    pub parameters: Vec<(String, TypeId, TypeId)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TypeConstraint {
    ControlResult {
        output: TypeId,
        candidates: Vec<TypeId>,
        never: TypeId,
        origin: ConstraintOrigin,
    },
    HandlerOverloadInstantiation {
        candidates: Vec<HandlerActionCandidate>,
        requests: Vec<etas_hir::HirExprId>,
        params: Vec<TypeId>,
        output: TypeId,
        deferred: Option<(etas_hir::HirHandlerArmId, etas_hir::HirExprId)>,
        origin: ConstraintOrigin,
    },
    DiscardValue {
        value: TypeId,
        output: TypeId,
        unit: TypeId,
        origin: ConstraintOrigin,
    },
    HandlerInstantiation {
        parameters: Vec<(String, TypeId, TypeId)>,
        requests: Vec<etas_hir::HirExprId>,
        deferred: Option<(etas_hir::HirHandlerArmId, etas_hir::HirExprId)>,
        origin: ConstraintOrigin,
    },
    Constructible {
        target: TypeId,
        origin: ConstraintOrigin,
    },
    ReturnType {
        output: TypeId,
        candidates: Vec<(TypeId, ConstraintOrigin)>,
        empty: TypeId,
        origin: ConstraintOrigin,
    },
    AgentInference {
        expr: etas_hir::HirExprId,
        owner: etas_hir::HirItemId,
        prompt: etas_hir::HirExprId,
        prompt_type: TypeId,
        model: Option<etas_hir::HirExprId>,
        timeout: Option<etas_hir::HirExprId>,
        expected_prompt: TypeId,
        output: TypeId,
        schema: TypeId,
        action_symbol: etas_hir::SymbolId,
        origin: ConstraintOrigin,
    },
    Reflection {
        expr: etas_hir::HirExprId,
        access_module: Option<etas_hir::HirModuleId>,
        binding: super::reflection::ReflectionBinding,
        callable_descriptor: Option<TypeId>,
        members: Vec<String>,
        output: TypeId,
        origin: ConstraintOrigin,
    },
    /// The primitive family required by this operator.
    /// Solved after substitutions, with the complete body generic bounds.
    NumericFamilyOperation {
        family: crate::numeric_family::Family,
        operand: TypeId,
        origin: ConstraintOrigin,
    },
    NumericLiteral {
        expr: Option<etas_hir::HirExprId>,
        text: String,
        kind: NumericLiteralKind,
        ty: TypeId,
        origin: ConstraintOrigin,
    },
    Equal {
        lhs: TypeId,
        rhs: TypeId,
        origin: ConstraintOrigin,
    },
    ExistentialPack {
        expr: etas_hir::HirExprId,
        from: TypeId,
        to: TypeId,
        origin: ConstraintOrigin,
    },
    Assignable {
        from: TypeId,
        to: TypeId,
        origin: ConstraintOrigin,
        reason: AssignabilityReason,
    },
    Callable {
        argument_slots: Option<Vec<u32>>,
        call: Option<etas_hir::HirExprId>,
        callee: TypeId,
        generic_params: Vec<CallableGenericParam>,
        generic_args: Vec<CallableGenericArg>,
        /// Checked action selectors bind a subset of signature parameters.
        selector_bindings: Vec<(String, TypeId)>,
        arg_exprs: Vec<Option<etas_hir::HirExprId>>,
        args: Vec<TypeId>,
        output: TypeId,
        origin: ConstraintOrigin,
    },
    CallableReference {
        expr: etas_hir::HirExprId,
        signature: TypeId,
        generic_params: Vec<CallableGenericParam>,
        expected: Option<TypeId>,
        lexical_effect_params: Vec<String>,
        origin: ConstraintOrigin,
    },
    OverloadedCall {
        expr: etas_hir::HirExprId,
        callee: TypeId,
        candidates: Vec<CallableCandidate>,
        probes: Vec<TypeId>,
        generic_args: Vec<CallableGenericArg>,
        arg_exprs: Vec<Option<etas_hir::HirExprId>>,
        args: Vec<TypeId>,
        output: TypeId,
        origin: ConstraintOrigin,
    },
    MethodCall {
        expr: etas_hir::HirExprId,
        binding: Option<crate::facts::BoundMethodReceiver>,
        method: String,
        selection: crate::method::MethodSelection,
        argument_names: Vec<Option<String>>,
        probes: Vec<TypeId>,
        access_module: Option<etas_hir::HirModuleId>,
        candidates: Vec<CallableCandidate>,
        generic_args: Vec<CallableGenericArg>,
        arg_exprs: Vec<Option<etas_hir::HirExprId>>,
        args: Vec<TypeId>,
        output: TypeId,
        origin: ConstraintOrigin,
    },
    FieldAccess {
        base: TypeId,
        field: String,
        output: TypeId,
        origin: ConstraintOrigin,
    },
    IndexAccess {
        expr: etas_hir::HirExprId,
        base: TypeId,
        index: TypeId,
        output: TypeId,
        index_error: Option<TypeId>,
        origin: ConstraintOrigin,
    },
    SliceAccess {
        expr: etas_hir::HirExprId,
        base: TypeId,
        start: TypeId,
        end: TypeId,
        output: TypeId,
        index_error: Option<TypeId>,
        origin: ConstraintOrigin,
    },
    Iterable {
        iter: TypeId,
        item: TypeId,
        // A fresh (key, value) shape for entry iterables; solved, not guessed by collect.
        entry_pair: TypeId,
        byte_item: TypeId,
        origin: ConstraintOrigin,
    },
    Unary {
        op: etas_hir::HirUnaryOp,
        operand: TypeId,
        output: TypeId,
        origin: ConstraintOrigin,
    },
    TryOperand {
        source: etas_hir::HirExprId,
        operand: TypeId,
        output: TypeId,
        error: TypeId,
        origin: ConstraintOrigin,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallableCandidate {
    pub ty: TypeId,
    pub signature: crate::CallableSignature,
    pub operation: CallableCandidateOperation,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum CallableCandidateOperation {
    #[default]
    Call,
    SourceFlow {
        symbol: etas_hir::SymbolId,
        arguments: crate::ArgumentBinding,
    },
    LibraryFlow {
        symbol: etas_std::StdSymbolId,
        overload: usize,
        callable: etas_code::CallableId,
        arguments: crate::ArgumentBinding,
    },
    Method {
        index: u32,
        owner_params: Vec<CallableGenericParam>,
        owner_bindings: Vec<(TypeId, TypeId)>,
        evidence: crate::method::MethodEvidence,
    },
    EffectAction {
        symbol: etas_hir::SymbolId,
        target: etas_std::StdSymbolId,
        overload: usize,
    },
    AgentMethod {
        symbol: etas_hir::SymbolId,
        callable: TypeId,
    },
    CheckedIndex {
        error: Option<TypeId>,
    },
    StdIntrinsic {
        qualified_path: Vec<String>,
        intrinsic: u32,
        overload: usize,
        has_receiver: bool,
    },
}
