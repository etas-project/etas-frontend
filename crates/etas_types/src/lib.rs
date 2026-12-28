pub mod api;
mod call_interface;
pub mod numeric;
pub use call_interface::{
    ArgumentBinding, DefaultArgument, ParameterDefaultRef, ParameterInterface,
};
pub mod active_agent;
pub mod constraint;
pub mod data_admission;
pub mod data_equality;
pub mod diagnostic;
pub mod facts;
pub mod lower;
pub mod method;
pub mod numeric_family;
pub mod pipeline;
pub mod sandbox_profile;
pub mod solver;
pub mod source_execution;
pub mod source_iteration;
pub mod storage_layout;
pub mod task_scope;
pub mod ty;
pub mod value_projection;
pub mod value_representation;

pub use api::{
    AnnotationValidationMode, BodyInstantiationError, BodyTypeOutput, CheckBodyRequest,
    CheckProjectRequest, CheckSignaturesRequest, ExternalActionArgKindInput,
    ExternalActionBindingInput, ExternalActionGenericParamInput, ExternalActionSignatureInput,
    ExternalAgentSignatureInput, ExternalCallableGenericParamInput,
    ExternalCallableGenericParamKindInput, ExternalCallableSpecSatisfactionInput,
    ExternalEffectArgInput, ExternalEffectRefInput, ExternalEffectRowInput,
    ExternalFlowSignatureInput, ExternalMethodInput, ExternalNamedSignatureInput,
    ExternalPackageKey, ExternalPublicMetadataInput, ExternalRecordFieldInput,
    ExternalSignatureInput, ExternalSpecBoundInput, ExternalSpecImplInput, ExternalSpecKindInput,
    ExternalSpecMethodInput, ExternalSpecSignatureInput, ExternalSymbolBindingInput,
    ExternalToolSignatureInput, ExternalTraceSpecConformanceInput,
    ExternalTraceSpecConformanceTargetInput, ExternalTypeInput, ExternalTypeSpecSatisfactionInput,
    InstantiatedBodyOutput, ReflectionSignatureInput, SignatureBaseExtensionError,
    SignatureEnvironment, SignaturePipelineInput, SourceSignatureInput, SourceSymbolBindingInput,
    StdSignatureInput, StdSymbolBindingInput, TypeOutput, check_body, check_project,
    check_signatures,
};
pub use constraint::{
    AssignabilityReason, CallableCandidate, CallableCandidateOperation, CallableGenericArg,
    ConstraintOrigin, NumericLiteralKind, SpecObligation, TypeConstraint, ValidationRequest,
};
pub use facts::{
    ActionRequestSignature, AgentEntrySignature, AgentSignature, CallableGenericParam,
    CallableGenericParamKind, CallableSignature, CallableSpecSatisfactionFact,
    CheckedAgentInferenceFact, CheckedHandlerActionFact, CheckedIndexKind, CheckedReflectionFact,
    CheckedReflectionTarget, CheckedSliceKind, CheckedSpecBound, CheckedSpecRef,
    CheckedStdSpecImplFact, ContinuationBindingFact, DeferredEffectRowObligation,
    DeferredHandlerInstantiation, DeferredHandlerOverload, EffectActionArgKind,
    EffectActionSignature, EffectRowEquation, EnumLayoutFact, EnumVariantLayoutFact,
    ExternalCallableSpecSatisfactionFact, ExternalSpecIdentity, ExternalTraceSpecConformanceFact,
    ExternalTraceSpecConformanceTarget, FieldProjectionFact, FlowSignature,
    GenericInstantiationFact, HandlerTypeBinding, ItemSignature, KnownStdTypes, ResourceHandleFact,
    SpecFacts, SpecImplFact, SpecImplMethodFact, SpecKind, SpecMethodFact, SpecMethodIdentity,
    SpecSignature, SpecSuperBoundFact, SymbolTypeFact, TaskOwnerFact, ToolSignature,
    TopLevelLetSignature, TraceSpecConformanceFact, TraceSpecConformanceTarget, TryExprTypeFact,
    TypeFacts, TypeParamBoundFact, TypeSpecSatisfactionFact,
};
pub use pipeline::finalize::{
    EffectRowMaterializationError, HandlerInstantiationProof, HandlerRequestProof,
    ResolvedEffectRowInstantiation, ResolvedTryCapture, complete_handler_instantiations,
    materialize_effect_row_instantiations, materialize_lambda_effect_rows,
    materialize_try_captures,
};
pub use pipeline::signature::validate::annotations::validate_annotations as validate_item_annotations;
pub use solver::{
    Assignable, CheckedIntegerLiteral, ExternalDescriptorIdentities, ExternalDescriptorMatcher,
    ExternalMethodSelection, SolverFailure, SolverReport, Substitution, TypeRelation, TypeSolver,
    TypeUnifier, UnifyError, checked_descriptor_type_matches,
    checked_descriptor_type_matches_with_bindings, checked_integer_literal,
    select_external_methods,
};
pub use ty::{
    AgentContextRef, ContinuationType, EffectArgRef, EffectRef, EffectRowRef, EnumTypeRef,
    FieldType, FlowType, HandlerProducedEffects, HandlerType, MemoryPlaceType, NamedTypeRef,
    NominalTypeRef, PrimitiveType, RecordType, RefinementId, ResourceHandleType, RevisionTypeMap,
    TaskType, TrustWrapper, Type, TypeConstructorId, TypeId, TypeInterner, TypeScheme, TypeStore,
    TypeSubstitutionBudget, TypeSubstitutionEngine, TypeSubstitutionError, TypeVarId,
    applied_representation, applied_representation_in_store, nominal_representation_parts,
    record_fields_with_applied_params, substitute_effect_row_params, substitute_named_params,
    substitute_named_params_in_store, substitute_type_params, type_contains_named_param,
    type_contains_source_parameter,
};

pub fn check_program(hir: &etas_hir::HirProgram) -> TypeOutput {
    check_project(CheckProjectRequest { hir })
}

pub fn check_top_level_items(hir: &etas_hir::HirProgram, output: TypeOutput) -> TypeOutput {
    pipeline::check_top_level_items(
        hir,
        output,
        std::sync::Arc::new(etas_std::standard_registry()),
    )
}

pub fn build_signature_facts(hir: &etas_hir::HirProgram) -> TypeOutput {
    check_signatures(CheckSignaturesRequest { hir })
}

pub fn run_signature_pipeline(input: SignaturePipelineInput<'_>) -> TypeOutput {
    pipeline::run_signature_pipeline(input)
}

pub use pipeline::body::instantiation::{
    check_instantiated_body_delta, check_instantiated_body_delta_controlled,
    check_instantiated_body_delta_revision, check_instantiated_body_delta_revision_controlled,
};
pub use pipeline::{
    check_body_delta, check_body_delta_controlled, check_body_delta_revision,
    check_body_delta_revision_controlled, finalize::BodyCommit, finalize::finalize_body_deltas,
    finalize::finalize_body_deltas_with_application, infer_callable_outputs,
    infer_callable_outputs_controlled,
};

pub use facts::dependencies::type_dependencies;

pub use facts::dependencies::semantic_type_references;

pub use pipeline::signature::imports::prepared::{
    PreparedExternalSignatures, prepare as prepare_external_signatures,
};
