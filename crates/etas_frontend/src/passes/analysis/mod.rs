mod collection_literals;
pub(crate) mod concurrency;
mod cpu_parallel;
mod definition_sources;
mod effect_check;
mod external_metadata_validation;
mod field_visibility;
mod generic_effect_rows;
mod handler_instantiation;
pub use handler_instantiation::ValidateHandlerInstantiationsPass;
mod infer_callable_outputs;
mod invocation_types;
pub(crate) mod lexical_capture;
pub use definition_sources::RetainDefinitionSourcesPass;
pub use generic_effect_rows::MaterializeGenericEffectRowsPass;
pub use invocation_types::{PrepareDirectInvocationTypesPass, PrepareInvocationTypesPass};
mod annotations;
mod loop_progress;
mod top_level_let;
pub use annotations::ValidateItemAnnotationsPass;
pub use concurrency::AnalyzeConcurrencyPass;
pub use cpu_parallel::{
    AnalyzeCpuParallelEligibilityPass, CpuCallableOrigin, CpuCaptureContract, CpuFreezeContract,
    CpuParallelEligibilityFact, CpuParallelEligibilityFacts, CpuParallelRejection,
    compiled_freezable_types,
};
mod method_origins;
mod session_lease;
mod standard_library;
mod type_check;
mod type_check_body;
mod type_check_bridge;
mod type_check_common;
mod type_check_finalize;
mod type_environment;
pub use infer_callable_outputs::InferCallableOutputsPass;
pub use method_origins::BindMethodOriginsPass;
pub use standard_library::CheckStandardLibraryImplementationsPass;
pub(crate) use standard_library::CheckedStandardLibraryImplementations;
mod type_reuse;
pub use type_environment::PrepareBodyTypeEnvironmentPass;

pub use effect_check::{PrepareEffectRegistryPass, RunEffectPipelinePass};
pub use external_metadata_validation::ValidateExternalEnvironmentPass;
pub use loop_progress::AnalyzeLoopProgressPass;
pub use top_level_let::ValidateTopLevelLetPass;
pub use type_check::BuildSignatureFactsPass;
pub use type_check_body::{CheckLibraryBodiesPass, TypeCheckBodyPass};
pub use type_check_finalize::FinalizeTypeFactsPass;
pub use type_reuse::ReuseTypeBodyFactsPass;
