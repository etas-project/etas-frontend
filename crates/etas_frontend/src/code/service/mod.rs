pub(crate) mod candidate;
mod compiler;
mod definitions;
pub use definitions::NativeCompilerError;
mod report;
mod syntax;

pub use crate::code::pipeline::{
    CandidateAnalysisError, CandidateBodyAnalysis, CandidateDependencySource,
};
pub(crate) use candidate::CandidateEmission;
pub use candidate::{
    CandidatePublisher, CandidateResolutionError, CheckedCandidate, CheckedCandidateResolver,
};
pub use compiler::CandidateCompileError;
pub use report::CheckReportError;
pub use syntax::{
    NativeBodyLease, NativeCodeSyntaxOperations, NativeSyntaxLimits, NativeSyntaxTokenObservation,
};
pub(crate) use syntax::{NativeSyntaxImage, validate_retained_source};
