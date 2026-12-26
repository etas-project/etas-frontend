use std::sync::Arc;

use etas_hir::{HirItemId, HirProgram, SymbolId};

#[derive(Clone, Copy)]
pub struct CheckProjectRequest<'a> {
    pub hir: &'a HirProgram,
}

#[derive(Clone, Copy)]
pub struct CheckSignaturesRequest<'a> {
    pub hir: &'a HirProgram,
}

#[derive(Clone, Copy)]
pub struct CheckBodyRequest<'a> {
    pub hir: &'a HirProgram,
    pub item: HirItemId,
}

pub struct SignaturePipelineInput<'a> {
    pub program: &'a HirProgram,
    pub view: Option<etas_hir::HirTreeView<'a>>,
    pub std_registry: Arc<etas_std::StdRegistry>,
    pub source: SourceSignatureInput,
    pub std: StdSignatureInput,
    pub external: ExternalSignatureInput,
    pub prepared_external: Option<std::sync::Arc<crate::PreparedExternalSignatures>>,
    /// Only set when the checked SDK is the sole external package and owns
    /// both the registry and the imported signatures.
    pub installed_prelude: bool,
    pub reflection: ReflectionSignatureInput,
    pub annotation_validation: AnnotationValidationMode,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum AnnotationValidationMode {
    #[default]
    Immediate,
    AfterTopLevelClassification,
}

impl<'a> SignaturePipelineInput<'a> {
    pub fn new(program: &'a HirProgram) -> Self {
        Self {
            program,
            view: None,
            std_registry: Arc::new(etas_std::standard_registry()),
            source: SourceSignatureInput::default(),
            std: StdSignatureInput::default(),
            external: ExternalSignatureInput::default(),
            prepared_external: None,
            installed_prelude: false,
            reflection: ReflectionSignatureInput::default(),
            annotation_validation: AnnotationValidationMode::Immediate,
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct ReflectionSignatureInput {
    pub declarations: Vec<(Vec<String>, etas_code::DefinitionKey)>,
    pub effect_targets: Vec<(String, etas_code::descriptor::EffectTargetInfo)>,
    pub methods: Vec<(Vec<String>, etas_code::CallableId)>,
    pub aliases: Vec<(Vec<String>, Vec<String>, ExternalTypeInput)>,
}

#[derive(Clone, Debug, Default)]
pub struct SourceSignatureInput {
    pub symbol_bindings: Vec<SourceSymbolBindingInput>,
}

#[derive(Clone, Debug)]
pub struct SourceSymbolBindingInput {
    pub symbol: SymbolId,
    pub target: SymbolId,
}

#[derive(Clone, Debug, Default)]
pub struct StdSignatureInput {
    pub symbol_bindings: Vec<StdSymbolBindingInput>,
    pub role_bindings: Vec<StdSymbolBindingInput>,
}

#[derive(Clone, Debug)]
pub struct StdSymbolBindingInput {
    pub symbol: SymbolId,
    pub qualified_path: Vec<String>,
}

#[derive(
    Clone,
    Copy,
    Debug,
    PartialEq,
    Eq,
    PartialOrd,
    Ord,
    Hash,
    serde::Serialize,
    serde::Deserialize,
    etas_core::RetainedSize,
)]
pub struct ExternalPackageKey(pub u32);

#[derive(Clone, Debug, Default)]
pub struct ExternalSignatureInput {
    /// Package slot of the validated std interface for this check.
    pub standard_package: Option<ExternalPackageKey>,
    pub package_anchors: Vec<(ExternalPackageKey, etas_core::Span)>,
    pub metadata: Vec<ExternalPublicMetadataInput>,
    pub symbol_bindings: Vec<ExternalSymbolBindingInput>,
    pub source_spec_bindings: Vec<ExternalSymbolBindingInput>,
    pub action_bindings: Vec<ExternalActionBindingInput>,
    pub definition_bindings: Vec<(SymbolId, etas_code::DefinitionKey)>,
    pub agent_reflections: Vec<(
        SymbolId,
        crate::facts::reflection::ExternalAgentReflectionFact,
    )>,
}

#[derive(Clone, Debug)]
pub struct ExternalSymbolBindingInput {
    pub symbol: SymbolId,
    pub package: ExternalPackageKey,
    pub path: Vec<String>,
    pub span: etas_core::Span,
}

#[derive(Clone, Debug)]
pub struct ExternalActionBindingInput {
    pub symbol: SymbolId,
    pub package: ExternalPackageKey,
    pub path: Vec<String>,
    pub span: etas_core::Span,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize, etas_core::RetainedSize)]
pub struct ExternalPublicMetadataInput {
    pub constructor_contracts: Vec<etas_package_metadata::ConstructorContract>,
    /// Declaration calling interfaces reconstructed from validated descriptors.
    pub parameter_interfaces:
        std::collections::BTreeMap<Vec<String>, Vec<crate::ParameterInterface>>,
    pub method_parameter_interfaces:
        std::collections::BTreeMap<etas_code::MethodId, Vec<crate::ParameterInterface>>,
    pub scoped_callbacks: Vec<etas_package_metadata::ScopedCallbackContract>,
    pub package: ExternalPackageKey,
    pub behavior_types: Vec<ExternalTypeInput>,
    pub types: Vec<ExternalNamedSignatureInput>,
    pub values: Vec<ExternalNamedSignatureInput>,
    pub enums: Vec<ExternalNamedSignatureInput>,
    pub flows: Vec<ExternalFlowSignatureInput>,
    pub agents: Vec<ExternalAgentSignatureInput>,
    pub tools: Vec<ExternalToolSignatureInput>,
    pub effects: Vec<ExternalNamedSignatureInput>,
    pub trace_specs: Vec<ExternalNamedSignatureInput>,
    pub spec_signatures: Vec<ExternalSpecSignatureInput>,
    pub spec_impls: Vec<ExternalSpecImplInput>,
    pub methods: Vec<ExternalMethodInput>,
    pub type_spec_satisfactions: Vec<ExternalTypeSpecSatisfactionInput>,
    pub callable_spec_satisfactions: Vec<ExternalCallableSpecSatisfactionInput>,
    pub trace_spec_conformances: Vec<ExternalTraceSpecConformanceInput>,
    pub actions: Vec<ExternalActionSignatureInput>,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize, etas_core::RetainedSize)]
pub struct ExternalNamedSignatureInput {
    pub path: Vec<String>,
    pub generic_params: Vec<ExternalCallableGenericParamInput>,
    pub ty: Option<ExternalTypeInput>,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize, etas_core::RetainedSize)]
pub struct ExternalFlowSignatureInput {
    pub definition: Option<etas_code::DefinitionKey>,
    pub parameter_interface: Vec<crate::ParameterInterface>,
    pub path: Vec<String>,
    pub generic_params: Vec<ExternalCallableGenericParamInput>,
    pub param_names: Vec<String>,
    pub params: Vec<ExternalTypeInput>,
    pub output: ExternalTypeInput,
    pub effects: Option<ExternalEffectRowInput>,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize, etas_core::RetainedSize)]
pub struct ExternalAgentSignatureInput {
    pub path: Vec<String>,
    pub generic_params: Vec<ExternalCallableGenericParamInput>,
    pub input: Vec<ExternalTypeInput>,
    pub output: Option<ExternalTypeInput>,
    pub effects: Option<ExternalEffectRowInput>,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize, etas_core::RetainedSize)]
pub struct ExternalToolSignatureInput {
    pub path: Vec<String>,
    pub generic_params: Vec<ExternalCallableGenericParamInput>,
    pub input: Vec<ExternalTypeInput>,
    pub output: ExternalTypeInput,
    pub effects: Option<ExternalEffectRowInput>,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize, etas_core::RetainedSize)]
pub struct ExternalActionSignatureInput {
    pub parameter_interface: Vec<crate::ParameterInterface>,
    pub path: Vec<String>,
    pub generic_params: Vec<ExternalActionGenericParamInput>,
    pub params: Vec<ExternalTypeInput>,
    pub effect_args: Vec<ExternalActionArgKindInput>,
    pub selector_param_names: Vec<String>,
    pub selector_defaults: Vec<Option<ExternalEffectArgInput>>,
    pub output: ExternalTypeInput,
    pub returns_never: bool,
    pub default_handler_effects: Option<ExternalEffectRowInput>,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize, etas_core::RetainedSize)]
pub struct ExternalCallableGenericParamInput {
    #[serde(default)]
    pub requires_copy: Option<bool>,
    pub name: String,
    pub kind: ExternalCallableGenericParamKindInput,
    pub bounds: Vec<ExternalSpecBoundInput>,
}

#[derive(
    Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub enum ExternalCallableGenericParamKindInput {
    Type,
    Effect,
}

pub type ExternalActionGenericParamInput = ExternalCallableGenericParamInput;

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize, etas_core::RetainedSize)]
pub struct ExternalSpecSignatureInput {
    pub path: Vec<String>,
    pub kind: ExternalSpecKindInput,
    pub param_names: Vec<String>,
    pub generic_params: Vec<ExternalCallableGenericParamInput>,
    pub callable: Option<ExternalFlowSignatureInput>,
    pub methods: Vec<ExternalSpecMethodInput>,
    pub super_specs: Vec<ExternalSpecBoundInput>,
}

#[derive(
    Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub enum ExternalSpecKindInput {
    Type,
    Callable,
    Trace,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize, etas_core::RetainedSize)]
pub struct ExternalSpecMethodInput {
    pub name: String,
    pub path: Vec<String>,
    pub signature: Option<ExternalFlowSignatureInput>,
    pub receiver_param: Option<u32>,
    pub updating_receiver: bool,
}

#[derive(
    Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub struct ExternalSpecBoundInput {
    pub spec: Vec<String>,
    pub args: Vec<ExternalTypeInput>,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize, etas_core::RetainedSize)]
pub struct ExternalSpecImplInput {
    pub owner: Option<etas_code::ImplementationKey>,
    pub generic_params: Vec<ExternalCallableGenericParamInput>,
    pub self_type: ExternalTypeInput,
    pub spec: Vec<String>,
    pub args: Vec<ExternalTypeInput>,
    pub methods: Vec<etas_code::MethodId>,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize, etas_core::RetainedSize)]
pub struct ExternalMethodInput {
    pub identity: etas_code::MethodId,
    #[serde(default)]
    pub internal: bool,
    pub self_type: ExternalTypeInput,
    pub receiver: crate::method::MethodReceiver,
    pub owner_params: Vec<ExternalCallableGenericParamInput>,
    pub generic_params: Vec<ExternalCallableGenericParamInput>,
    pub parameter_names: Vec<Option<String>>,
    pub params: Vec<ExternalTypeInput>,
    pub output: ExternalTypeInput,
    pub effects: ExternalEffectRowInput,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize, etas_core::RetainedSize)]
pub struct ExternalTypeSpecSatisfactionInput {
    pub self_type: ExternalTypeInput,
    pub spec: Vec<String>,
    pub args: Vec<ExternalTypeInput>,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize, etas_core::RetainedSize)]
pub struct ExternalCallableSpecSatisfactionInput {
    pub item: etas_package_metadata::CallableContractTarget,
    pub spec: Vec<String>,
    pub args: Vec<ExternalTypeInput>,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize, etas_core::RetainedSize)]
pub struct ExternalTraceSpecConformanceInput {
    pub item: etas_package_metadata::CallableContractTarget,
    pub target: ExternalTraceSpecConformanceTargetInput,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize, etas_core::RetainedSize)]
pub enum ExternalTraceSpecConformanceTargetInput {
    Inline,
    Named {
        spec: Vec<String>,
        definition: etas_code::DefinitionKey,
        args: Vec<ExternalTypeInput>,
    },
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize, etas_core::RetainedSize)]
pub enum ExternalActionArgKindInput {
    Type,
    MemoryPlace,
    StaticResourcePath { ty: String },
    StringPattern,
}

#[derive(
    Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub struct ExternalEffectRowInput {
    pub effects: Vec<ExternalEffectRefInput>,
    pub tail: Option<String>,
}

#[derive(
    Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub struct ExternalEffectRefInput {
    pub path: Vec<String>,
    pub args: Vec<ExternalEffectArgInput>,
}

#[derive(
    Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub enum ExternalEffectArgInput {
    Type(ExternalTypeInput),
    Path(Vec<String>),
    String(String),
    Int(String),
    Wildcard,
}

#[derive(
    Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub struct ExternalRecordFieldInput {
    pub name: String,
    pub ty: ExternalTypeInput,
}

#[derive(
    Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub enum ExternalTypeInput {
    AgentContext(etas_code::MethodId),
    Existential {
        bounds: Vec<ExternalSpecBoundInput>,
    },
    Primitive(String),
    Var(String),
    Parameter {
        owner: etas_code::descriptor::GenericOwner,
        position: u32,
    },
    Named(Vec<String>),
    Enum {
        path: Vec<String>,
        variants: Vec<ExternalRecordFieldInput>,
    },
    Applied {
        path: Vec<String>,
        args: Vec<ExternalTypeInput>,
    },
    Alias {
        path: Vec<String>,
        target: Box<ExternalTypeInput>,
    },
    Nominal {
        path: Vec<String>,
        representation: Option<Box<ExternalTypeInput>>,
    },
    Array(Box<ExternalTypeInput>),
    List(Box<ExternalTypeInput>),
    Map {
        key: Box<ExternalTypeInput>,
        value: Box<ExternalTypeInput>,
    },
    Set(Box<ExternalTypeInput>),
    Range(Box<ExternalTypeInput>),
    Slice(Box<ExternalTypeInput>),
    Option(Box<ExternalTypeInput>),
    Result {
        ok: Box<ExternalTypeInput>,
        err: Box<ExternalTypeInput>,
    },
    Record {
        fields: Vec<ExternalRecordFieldInput>,
    },
    Tuple(Vec<ExternalTypeInput>),
    Function {
        input: Vec<ExternalTypeInput>,
        output: Box<ExternalTypeInput>,
        effects: Option<ExternalEffectRowInput>,
    },
    Task {
        output: Box<ExternalTypeInput>,
        effects: ExternalEffectRowInput,
    },
    Handler {
        handled: ExternalEffectRowInput,
        produced: Option<ExternalEffectRowInput>,
        result: Option<Box<ExternalTypeInput>>,
    },
    Trust {
        wrapper: String,
        inner: Box<ExternalTypeInput>,
    },
    Prompt,
    PromptPart,
    Message(Box<ExternalTypeInput>),
    MemorySelection(Box<ExternalTypeInput>),
    Store {
        key: Box<ExternalTypeInput>,
        value: Box<ExternalTypeInput>,
    },
    MemoryRegion(Box<ExternalTypeInput>),
    ResourceHandle {
        name: String,
        args: Vec<ExternalTypeInput>,
    },
}
