use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

use etas_core::{Diagnostic, Span};
use etas_hir::{HirBlockId, HirExprId, HirHandlerArmId, HirItemId, HirStmtId, ScopeId, SymbolId};

use crate::{
    EffectRow, EffectSummary, EffectUnit, InterpreterSupportFacts, RequirementFacts,
    ResidualCheckSet,
};

use crate::infer::domain::revision_codec::shared;

fn write_node_effects<S: serde::Serializer, K: serde::Serialize + Ord>(
    value: &HashMap<K, Arc<EffectSummary>>,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    if !shared::active() {
        return etas_utils::serde_ordered::map(value, serializer);
    }
    use serde::ser::SerializeMap;
    struct Row<'a>(&'a Arc<EffectSummary>);
    impl serde::Serialize for Row<'_> {
        fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
            shared::serialize(self.0, serializer)
        }
    }
    let mut entries = value.iter().collect::<Vec<_>>();
    entries.sort_unstable_by(|a, b| a.0.cmp(b.0));
    let mut output = serializer.serialize_map(Some(entries.len()))?;
    for (id, summary) in entries {
        output.serialize_entry(id, &Row(summary))?;
    }
    output.end()
}

// Serde encodes Arc by value. Reuse the pure snapshot during decoding too,
// so loading an SDK does not allocate a separate summary for every literal.
fn read_node_effects<'de, K, D>(d: D) -> Result<HashMap<K, Arc<EffectSummary>>, D::Error>
where
    D: serde::Deserializer<'de>,
    K: serde::Deserialize<'de> + Eq + std::hash::Hash,
{
    struct Nodes<K>(std::marker::PhantomData<K>);
    impl<'de, K: serde::Deserialize<'de> + Eq + std::hash::Hash> serde::de::Visitor<'de> for Nodes<K> {
        type Value = HashMap<K, Arc<EffectSummary>>;

        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("effect summaries keyed by HIR node")
        }

        fn visit_map<A: serde::de::MapAccess<'de>>(
            self,
            mut map: A,
        ) -> Result<Self::Value, A::Error> {
            let mut nodes = HashMap::new();
            if shared::active() {
                let _stage = etas_utils::compiler_memory::stage("effects.cache.restore_nodes");
                #[derive(serde::Deserialize)]
                struct Row(#[serde(with = "shared")] Arc<EffectSummary>);
                nodes.reserve(map.size_hint().unwrap_or_default().min(65536));
                while let Some((key, Row(value))) = map.next_entry::<K, Row>()? {
                    nodes.insert(key, value);
                }
                return Ok(nodes);
            }
            let pure = EffectSummary::shared_default();
            while let Some((key, value)) = map.next_entry::<K, EffectSummary>()? {
                let summary = if &value == pure.as_ref() {
                    Arc::clone(pure)
                } else {
                    Arc::new(value)
                };
                nodes.insert(key, summary);
            }
            Ok(nodes)
        }
    }
    d.deserialize_map(Nodes(std::marker::PhantomData))
}

#[derive(Clone, Debug, Default, serde::Serialize, serde::Deserialize, etas_core::RetainedSize)]
pub struct EffectOutput {
    pub facts: EffectFacts,
    pub diagnostics: Vec<Diagnostic>,
}

#[derive(Clone, Debug, Default, serde::Serialize, serde::Deserialize, etas_core::RetainedSize)]
pub struct EffectAnalysisOutput {
    pub summaries: BTreeMap<EffectUnit, EffectSummary>,
    pub inputs: EffectMaterializationInputs,
    pub diagnostics: Vec<Diagnostic>,
    pub convergence: Vec<EffectComponentConvergence>,
}

#[derive(
    Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub struct EffectComponentConvergence {
    pub units: Vec<EffectUnit>,
    pub status: EffectConvergenceStatus,
    pub iterations: usize,
    pub changes: usize,
}

#[derive(
    Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub enum EffectConvergenceStatus {
    Converged,
    IterationLimitReached,
}

#[derive(Clone, Debug, Default, serde::Serialize, serde::Deserialize, etas_core::RetainedSize)]
pub struct EffectMaterializationInputs {
    pub external_parameter_projections:
        BTreeMap<etas_code::CodeFingerprint, super::ExternalParameterProjection>,
    pub parameter_projections:
        BTreeMap<etas_code::CodeFingerprint, super::NativeParameterProjection>,
    #[serde(default)]
    pub external_descriptor_graphs: BTreeMap<
        etas_code::CodeFingerprint,
        std::sync::Arc<etas_code::descriptor::DescriptorGraphInput>,
    >,
    pub method_evidence:
        BTreeMap<etas_code::CodeFingerprint, std::sync::Arc<super::MetadataSpecMethodDefinition>>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub handled_body_requests: HashMap<HirExprId, crate::RequestInstantiationSummary>,
    pub frozen_callable_graphs:
        BTreeMap<etas_code::CodeFingerprint, crate::FrozenCallableGraphIdentity>,
    pub callable_references:
        BTreeMap<crate::CallableReturnReference, super::CallableReferenceAnalysis>,
    pub metadata_callables:
        BTreeMap<crate::MetadataCallableSource, super::MetadataCallableAnalysis>,
    pub metadata_callable_graphs:
        BTreeMap<etas_code::CodeFingerprint, std::sync::Arc<super::MetadataCallableGraphFact>>,
    pub captured_callables: BTreeMap<super::CapturedCallableId, super::CapturedCallableAnalysis>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub native_call_targets: HashMap<HirExprId, BTreeSet<EffectUnit>>,
    /// A checked member contract fixes behavior; implementation dispatch is
    /// still supplied by the typed generic application, independently of trace.
    #[serde(default)]
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub contract_method_calls: HashMap<HirExprId, ()>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub source_call_arguments: HashMap<HirExprId, super::OriginBindings>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub dynamic_call_sources: HashMap<HirExprId, crate::facts::Origins>,
    /// The cursor's stored next callable, distinct from the expression which
    /// constructs the cursor. Its captured environment belongs to that value.
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub iteration_call_sources: HashMap<HirExprId, crate::facts::Origins>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub metadata_call_targets: HashMap<HirExprId, crate::SharedSet<crate::MetadataCallableSource>>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub generic_effect_rows: HashMap<HirExprId, Vec<(String, EffectRow)>>,
    pub callable_environments: BTreeMap<super::CallableEnvironmentId, super::CallableEnvironment>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub handler_action_effects: HashMap<HirHandlerArmId, crate::Effect>,
    #[serde(
        serialize_with = "write_node_effects",
        deserialize_with = "read_node_effects"
    )]
    pub expr_effects: HashMap<HirExprId, Arc<EffectSummary>>,
    #[serde(
        serialize_with = "write_node_effects",
        deserialize_with = "read_node_effects"
    )]
    pub stmt_effects: HashMap<HirStmtId, Arc<EffectSummary>>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub unit_effects: HashMap<EffectUnit, EffectSummary>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub handler_values: HashMap<HirExprId, HandlerValueFact>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub handle_applications: HashMap<HirExprId, HandleApplicationFact>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub performed_actions: HashMap<HirExprId, PerformedActionFact>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub try_captures: HashMap<HirExprId, TryCaptureFact>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub latent_effects: HashMap<HirExprId, LatentEffectFact>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub std_callable_values: HashMap<HirExprId, StdCallableEffectFact>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub std_action_calls: HashMap<HirExprId, StdActionCallFact>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub latent_realizations: HashMap<HirExprId, Vec<HirExprId>>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub deferred_first_class_calls: HashMap<EffectUnit, Vec<HirExprId>>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub inferred_parameter_effects: HashMap<SymbolId, EffectSummary>,
    pub unresolved_parameter_calls: BTreeMap<EffectUnit, BTreeSet<HirExprId>>,
}

#[derive(Clone, Debug, Default, serde::Serialize, serde::Deserialize, etas_core::RetainedSize)]
pub struct EffectFacts {
    /// Checked external identities are shared by all item-owned fact views.
    pub external_parameter_projections:
        std::sync::Arc<BTreeMap<etas_code::CodeFingerprint, super::ExternalParameterProjection>>,
    pub parameter_projections:
        BTreeMap<etas_code::CodeFingerprint, super::NativeParameterProjection>,
    pub suspension: BTreeMap<EffectUnit, crate::suspension::SuspensionSummary>,
    #[serde(default)]
    pub external_descriptor_graphs: BTreeMap<
        etas_code::CodeFingerprint,
        std::sync::Arc<etas_code::descriptor::DescriptorGraphInput>,
    >,
    pub method_evidence:
        BTreeMap<etas_code::CodeFingerprint, std::sync::Arc<super::MetadataSpecMethodDefinition>>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub handled_body_requests: HashMap<HirExprId, crate::RequestInstantiationSummary>,
    pub frozen_callable_graphs:
        BTreeMap<etas_code::CodeFingerprint, crate::FrozenCallableGraphIdentity>,
    pub callable_references:
        BTreeMap<crate::CallableReturnReference, super::CallableReferenceAnalysis>,
    pub metadata_callables:
        BTreeMap<crate::MetadataCallableSource, super::MetadataCallableAnalysis>,
    pub metadata_callable_graphs:
        BTreeMap<etas_code::CodeFingerprint, std::sync::Arc<super::MetadataCallableGraphFact>>,
    pub captured_callables: BTreeMap<super::CapturedCallableId, super::CapturedCallableAnalysis>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub native_call_targets: HashMap<HirExprId, BTreeSet<EffectUnit>>,
    /// A checked member contract fixes behavior; implementation dispatch is
    /// still supplied by the typed generic application, independently of trace.
    #[serde(default)]
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub contract_method_calls: HashMap<HirExprId, ()>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub source_call_arguments: HashMap<HirExprId, super::OriginBindings>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub dynamic_call_sources: HashMap<HirExprId, crate::facts::Origins>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub iteration_call_sources: HashMap<HirExprId, crate::facts::Origins>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub metadata_call_targets: HashMap<HirExprId, crate::SharedSet<crate::MetadataCallableSource>>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub generic_effect_rows: HashMap<HirExprId, Vec<(String, EffectRow)>>,
    pub callable_environments: BTreeMap<super::CallableEnvironmentId, super::CallableEnvironment>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub inferred_parameter_effects: HashMap<SymbolId, EffectSummary>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub handler_action_effects: HashMap<HirHandlerArmId, crate::Effect>,
    #[serde(
        serialize_with = "write_node_effects",
        deserialize_with = "read_node_effects"
    )]
    pub expr_effects: HashMap<HirExprId, Arc<EffectSummary>>,
    #[serde(
        serialize_with = "write_node_effects",
        deserialize_with = "read_node_effects"
    )]
    pub stmt_effects: HashMap<HirStmtId, Arc<EffectSummary>>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub item_effects: HashMap<HirItemId, EffectSummary>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub unit_effects: HashMap<EffectUnit, EffectSummary>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub symbol_effects: HashMap<SymbolId, EffectSummary>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub handler_values: HashMap<HirExprId, HandlerValueFact>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub handle_applications: HashMap<HirExprId, HandleApplicationFact>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub performed_actions: HashMap<HirExprId, PerformedActionFact>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub try_captures: HashMap<HirExprId, TryCaptureFact>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub latent_effects: HashMap<HirExprId, LatentEffectFact>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub std_callable_values: HashMap<HirExprId, StdCallableEffectFact>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub std_action_calls: HashMap<HirExprId, StdActionCallFact>,
    #[serde(default)]
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub task_calls: HashMap<HirExprId, TaskCallFact>,
    #[serde(default)]
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub continuation_transfers: HashMap<HirExprId, ContinuationTransferFact>,
    pub public_contracts: Vec<PublicEffectContract>,
    pub trace_specs: TraceSpecFacts,
    pub requirements: RequirementFacts,
    pub interpreter_support: InterpreterSupportFacts,
}

impl EffectFacts {
    /// Final execution and native-definition consumers use solved behavior.
    /// Solver input equations and the symbol-indexed copies stay with analysis.
    pub fn for_execution(&self) -> Self {
        self.project_execution(None)
    }

    /// Archive only expression facts consulted during linkage. Item and
    /// statement summaries are already represented by the prepared entry.
    pub fn for_execution_archive(&self, keep: impl Fn(&HirExprId, &EffectSummary) -> bool) -> Self {
        self.project_execution(Some(&keep))
    }

    fn project_execution(
        &self,
        archive: Option<&dyn Fn(&HirExprId, &EffectSummary) -> bool>,
    ) -> Self {
        Self {
            external_parameter_projections: self.external_parameter_projections.clone(),
            parameter_projections: self.parameter_projections.clone(),
            suspension: self.suspension.clone(),
            external_descriptor_graphs: self.external_descriptor_graphs.clone(),
            method_evidence: self.method_evidence.clone(),
            handled_body_requests: self.handled_body_requests.clone(),
            frozen_callable_graphs: self.frozen_callable_graphs.clone(),
            callable_references: self.callable_references.clone(),
            metadata_callables: self.metadata_callables.clone(),
            metadata_callable_graphs: self.metadata_callable_graphs.clone(),
            captured_callables: self.captured_callables.clone(),
            native_call_targets: self.native_call_targets.clone(),
            contract_method_calls: self.contract_method_calls.clone(),
            source_call_arguments: Default::default(),
            dynamic_call_sources: self.dynamic_call_sources.clone(),
            iteration_call_sources: self.iteration_call_sources.clone(),
            metadata_call_targets: self.metadata_call_targets.clone(),
            generic_effect_rows: self.generic_effect_rows.clone(),
            callable_environments: self
                .callable_environments
                .iter()
                .map(|(id, environment)| {
                    (
                        *id,
                        super::CallableEnvironment {
                            owner: environment.owner,
                            invocation_origin: environment.invocation_origin,
                            invocation_inputs: Default::default(),
                            parameters: environment.parameters.clone(),
                            generics: environment.generics.clone(),
                        },
                    )
                })
                .collect(),
            inferred_parameter_effects: self.inferred_parameter_effects.clone(),
            handler_action_effects: self.handler_action_effects.clone(),
            expr_effects: match archive {
                Some(keep) => self
                    .expr_effects
                    .iter()
                    .filter(|(id, summary)| keep(id, summary))
                    .map(|(id, summary)| (*id, Arc::clone(summary)))
                    .collect(),
                None => self.expr_effects.clone(),
            },
            stmt_effects: if archive.is_some() {
                HashMap::new()
            } else {
                self.stmt_effects.clone()
            },
            item_effects: if archive.is_some() {
                HashMap::new()
            } else {
                self.item_effects.clone()
            },
            unit_effects: self
                .unit_effects
                .iter()
                .filter(|(unit, summary)| {
                    !matches!(unit, EffectUnit::Item(item)
                        if self.item_effects.get(item) == Some(*summary))
                })
                .map(|(unit, summary)| (*unit, summary.clone()))
                .collect(),
            symbol_effects: Default::default(),
            handler_values: self.handler_values.clone(),
            handle_applications: self.handle_applications.clone(),
            performed_actions: self.performed_actions.clone(),
            try_captures: self.try_captures.clone(),
            latent_effects: self.latent_effects.clone(),
            std_callable_values: self.std_callable_values.clone(),
            std_action_calls: self.std_action_calls.clone(),
            task_calls: self.task_calls.clone(),
            continuation_transfers: self.continuation_transfers.clone(),
            public_contracts: self.public_contracts.clone(),
            trace_specs: self.trace_specs.clone(),
            requirements: self.requirements.clone(),
            interpreter_support: self.interpreter_support.clone(),
        }
    }

    /// Execution archives store an identical item summary once.
    pub fn unit_summary(&self, unit: &EffectUnit) -> Option<&EffectSummary> {
        self.unit_effects.get(unit).or_else(|| match unit {
            EffectUnit::Item(item) => self.item_effects.get(item),
            _ => None,
        })
    }

    /// Resolve only a scope in a graph carried by the checked effect output.
    pub fn external_handler_scope(
        &self,
        reference: crate::ParameterHandlerScopeRef,
    ) -> Option<(
        &etas_code::descriptor::DescriptorGraphInput,
        &etas_code::descriptor::ParameterHandlerScopeInfo,
    )> {
        use etas_code::descriptor::{CallableOutcomeInfo, TraceInfo};
        let crate::ParameterHandlerScopeRef::External {
            graph,
            parameter_call,
            call_index,
            scope,
        } = reference
        else {
            return None;
        };
        let graph = self.external_descriptor_graphs.get(&graph)?;
        let trace = graph.traces.get(parameter_call as usize)?;
        let call = match trace {
            TraceInfo::ParameterCall(call)
            | TraceInfo::Outcome(CallableOutcomeInfo::ParameterNonReturn(call))
            | TraceInfo::Outcome(CallableOutcomeInfo::ParameterNonReturnTemplate(call))
                if call_index == 0 =>
            {
                call
            }
            TraceInfo::Widened {
                parameter_calls, ..
            } => parameter_calls.get(call_index as usize)?,
            _ => return None,
        };
        Some((graph.as_ref(), call.handlers.as_ref()?.get(scope as usize)?))
    }
}

#[cfg(test)]
mod external_scope_tests {
    use super::*;
    use etas_code::descriptor::{
        DescriptorGraphInput, EffectRowInfo, EffectRowInfoRef, ParameterCallInfo,
        ParameterHandlerScopeInfo, ParameterInfo, PrimitiveInfo, SignatureInfo, TraceInfo,
        TypeInfo, TypeInfoRef,
    };
    use etas_code::{CallableId, CodeFingerprint, DefinitionKey, DefinitionKind, PackageKey};

    #[test]
    fn widened_scope_lookup_distinguishes_parameter_calls_and_graphs() {
        let key = CodeFingerprint::from_bytes([3; 32]);
        let callable = CallableId::declaration(
            DefinitionKey::new(
                PackageKey::from_canonical_fingerprint(key),
                vec!["lib".into()],
                vec!["f".into()],
                DefinitionKind::Flow,
            )
            .unwrap(),
        )
        .unwrap();
        let call = |handlers| ParameterCallInfo {
            projection: Vec::new(),
            callable: callable.clone(),
            signature: TypeInfoRef(1),
            position: 0,
            arguments: None,
            handlers,
        };
        let graph = DescriptorGraphInput {
            types: vec![
                TypeInfo::Primitive(PrimitiveInfo::Unit),
                TypeInfo::Function(SignatureInfo {
                    generics: vec![],
                    parameters: vec![ParameterInfo {
                        name: Some("callback".into()),
                        ty: TypeInfoRef(2),
                        default: None,
                    }],
                    output: TypeInfoRef(0),
                    declared_output: None,
                    effects: None,
                }),
                TypeInfo::Function(SignatureInfo {
                    generics: vec![],
                    parameters: vec![],
                    output: TypeInfoRef(0),
                    declared_output: None,
                    effects: None,
                }),
            ],
            rows: vec![EffectRowInfo {
                effects: vec![],
                tail: None,
            }],
            binders: vec![],
            traces: vec![TraceInfo::Widened {
                actions: EffectRowInfoRef(0),
                parameter_calls: vec![
                    call(None),
                    call(Some(vec![ParameterHandlerScopeInfo::Handle {
                        arms: vec![],
                    }])),
                ],
            }],
        };
        graph.validate(Default::default()).unwrap();
        let mut facts = EffectFacts::default();
        facts
            .external_descriptor_graphs
            .insert(key, std::sync::Arc::new(graph));
        let reference = |graph, call_index, scope| crate::ParameterHandlerScopeRef::External {
            graph,
            parameter_call: 0,
            call_index,
            scope,
        };
        assert!(facts.external_handler_scope(reference(key, 1, 0)).is_some());
        assert!(facts.external_handler_scope(reference(key, 0, 0)).is_none());
        assert!(facts.external_handler_scope(reference(key, 1, 1)).is_none());
        assert!(
            facts
                .external_handler_scope(reference(CodeFingerprint::from_bytes([4; 32]), 1, 0))
                .is_none()
        );
    }
}

#[derive(
    Clone,
    Debug,
    Default,
    PartialEq,
    Eq,
    serde::Serialize,
    serde::Deserialize,
    etas_core::RetainedSize,
)]
pub struct TraceSpecFacts {
    /// Source sites validated during this effect analysis. Consumers must
    /// revalidate them against the retained source snapshot before use.
    #[serde(
        serialize_with = "serialize_clause_sites",
        deserialize_with = "deserialize_clause_sites"
    )]
    pub source_clause_sites: BTreeMap<
        etas_code::residual::identity::ClauseId,
        etas_code::residual::identity::SourceClauseSite,
    >,
    /// Declaration-level OR alternatives; each inner vector is one conjunction.
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub declaration_alternatives:
        HashMap<HirItemId, crate::trace_spec::TraceSpecClauseAlternatives>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub items: HashMap<HirItemId, Vec<TraceSpecClauseFact>>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub symbols: HashMap<SymbolId, Vec<TraceSpecClauseFact>>,
    #[serde(serialize_with = "etas_utils::serde_ordered::map")]
    pub conformances: HashMap<HirItemId, Vec<TraceSpecConformanceModelFact>>,
}

fn serialize_clause_sites<S>(
    sites: &BTreeMap<
        etas_code::residual::identity::ClauseId,
        etas_code::residual::identity::SourceClauseSite,
    >,
    serializer: S,
) -> Result<S::Ok, S::Error>
where
    S: serde::Serializer,
{
    use serde::ser::{Error, SerializeSeq};
    if sites.len() > etas_package_metadata::MAX_METADATA_GRAPH_NODES {
        return Err(S::Error::custom("trace clause site limit exceeded"));
    }
    let mut sequence = serializer.serialize_seq(Some(sites.len()))?;
    for (id, site) in sites {
        if *id != site.id() {
            return Err(S::Error::custom(
                "trace clause site key does not match its identity",
            ));
        }
        sequence.serialize_element(site)?;
    }
    sequence.end()
}

fn deserialize_clause_sites<'de, D>(
    deserializer: D,
) -> Result<
    BTreeMap<
        etas_code::residual::identity::ClauseId,
        etas_code::residual::identity::SourceClauseSite,
    >,
    D::Error,
>
where
    D: serde::Deserializer<'de>,
{
    struct Sites;
    impl<'de> serde::de::Visitor<'de> for Sites {
        type Value = BTreeMap<
            etas_code::residual::identity::ClauseId,
            etas_code::residual::identity::SourceClauseSite,
        >;

        fn expecting(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            formatter.write_str("a bounded sequence of unique trace clause sites")
        }

        fn visit_seq<A>(self, mut sequence: A) -> Result<Self::Value, A::Error>
        where
            A: serde::de::SeqAccess<'de>,
        {
            use serde::de::Error;
            let limit = etas_package_metadata::MAX_METADATA_GRAPH_NODES;
            if sequence.size_hint().is_some_and(|size| size > limit) {
                return Err(A::Error::custom("trace clause site limit exceeded"));
            }
            let mut sites = BTreeMap::new();
            while let Some(site) =
                sequence.next_element::<etas_code::residual::identity::SourceClauseSite>()?
            {
                if sites.len() >= limit {
                    return Err(A::Error::custom("trace clause site limit exceeded"));
                }
                if sites.insert(site.id(), site).is_some() {
                    return Err(A::Error::custom("duplicate trace clause site identity"));
                }
            }
            Ok(sites)
        }
    }
    deserializer.deserialize_seq(Sites)
}

/// A checked conformance's alternatives, before the legacy display projection
/// flattens them. The span joins this model to its checked type conformance.
#[derive(
    Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub struct TraceSpecConformanceModelFact {
    #[serde(deserialize_with = "etas_hir::deserialize_revision_span")]
    pub span: Span,
    /// Present only when the declaration and all static source bindings have
    /// stable identities. This is not a verified residual plan.
    #[serde(default)]
    pub source_spec_instance: Option<etas_code::residual::identity::SourceSpecInstance>,
    pub alternatives: crate::trace_spec::TraceSpecClauseAlternatives,
}

#[derive(
    Clone,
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
pub enum TraceSpecClauseFact {
    PendingTypedTraceSpecModel,
    TraceSpecReference {
        name: String,
    },
    Allow {
        pattern: EffectRow,
        label: String,
    },
    Deny {
        pattern: EffectRow,
        label: String,
    },
    RequireBefore {
        guard: EffectRow,
        guard_label: String,
        target: EffectRow,
        target_label: String,
    },
    RequireAfter {
        target: EffectRow,
        target_label: String,
        obligation: EffectRow,
        obligation_label: String,
    },
    Limit {
        count: usize,
    },
}

impl TraceSpecClauseFact {
    pub fn label(&self) -> String {
        match self {
            Self::PendingTypedTraceSpecModel => "pending typed trace spec model".to_owned(),
            Self::TraceSpecReference { name } => format!("trace spec {name}"),
            Self::Allow { label, .. } => format!("+{label}"),
            Self::Deny { label, .. } => format!("-{label}"),
            Self::RequireBefore {
                guard_label,
                target_label,
                ..
            } => format!("{guard_label} >> {target_label}"),
            Self::RequireAfter {
                target_label,
                obligation_label,
                ..
            } => format!("{obligation_label} << {target_label}"),
            Self::Limit { count } => format!("limit count {count}"),
        }
    }
}

#[derive(
    Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub struct PerformedActionFact {
    pub expr: HirExprId,
    pub invocation: crate::Effect,
    pub effect_segments: Vec<String>,
    pub action: String,
    pub action_symbol: Option<SymbolId>,
    pub args: Vec<HirExprId>,
    #[serde(deserialize_with = "etas_hir::deserialize_revision_span")]
    pub span: Span,
    pub summary: EffectSummary,
}

#[derive(
    Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub struct StdCallableEffectFact {
    pub value: HirExprId,
    pub symbol: SymbolId,
    pub intrinsic: u32,
    pub flow_type: etas_types::TypeId,
    pub summary: EffectSummary,
}

#[derive(
    Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub struct StdActionCallFact {
    pub intrinsic: u32,
    pub parameters: Vec<etas_types::TypeId>,
    pub output: etas_types::TypeId,
    pub invocation: crate::Effect,
}

#[derive(
    Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub enum TaskCallKind {
    Run,
    Start,
    Await,
    Requeue,
    Park,
    Join,
    TryJoin,
    Collect,
    Race,
    MapConcurrent,
}

#[derive(
    Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub struct TaskCallFact {
    pub kind: TaskCallKind,
    pub call: HirExprId,
    pub owner_scope: ScopeId,
    pub job: Option<HirExprId>,
    pub output: etas_types::TypeId,
    pub effects: EffectRow,
    pub behavior: EffectSummary,
}

#[derive(
    Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub struct ContinuationTransferFact {
    pub call: HirExprId,
    pub binder: SymbolId,
    pub target: TransferTarget,
}

#[derive(
    Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub enum TransferTarget {
    Requeue,
    Park { task: HirExprId },
}

#[derive(
    Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub struct LatentEffectFact {
    pub value: HirExprId,
    pub body: LatentEffectBodyRef,
    pub flow_type: etas_types::TypeId,
    pub inferred: EffectRow,
    pub declared_bound: Option<EffectRow>,
    pub summary: EffectSummary,
    pub realized_at: Vec<HirExprId>,
}

#[derive(
    Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub enum LatentEffectBodyRef {
    Expr(HirExprId),
    Block(HirBlockId),
}

#[derive(
    Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub struct PublicEffectContract {
    pub item: HirItemId,
    pub exported_name: QualifiedName,
    pub value: PublicEffectValue,
    pub declared: Option<EffectRow>,
    pub inferred: EffectRow,
    pub public_row: EffectRow,
    pub requested_actions: EffectRow,
    pub residual_checks: ResidualCheckSet,
    pub source: PublicEffectContractSource,
    pub latent_flows: Vec<LatentEffectContract>,
    pub requirements: RequirementFactsForContract,
    pub high_impact_ack: Option<EffectAcknowledgement>,
}

#[derive(
    Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub struct QualifiedName {
    pub segments: Vec<String>,
}

#[derive(
    Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub enum PublicEffectValue {
    ItemSignature(etas_types::ItemSignature),
    ValueType(etas_types::TypeId),
}

#[derive(
    Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub enum PublicEffectContractSource {
    ExplicitSourceAnnotation,
    GeneratedCheckedMetadata,
    DependencyMetadata,
}

#[derive(
    Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub struct LatentEffectContract {
    pub value: HirExprId,
    pub body: LatentEffectBodyRef,
    pub flow_type: etas_types::TypeId,
    pub declared_bound: Option<EffectRow>,
    pub inferred: EffectRow,
}

#[derive(
    Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub struct RequirementFactsForContract {
    pub requirements: crate::RequirementSet,
}

#[derive(
    Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub struct EffectAcknowledgement {
    pub effects: EffectRow,
}

#[derive(
    Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub struct HandlerValueFact {
    pub handled: EffectRow,
    pub produced: EffectRow,
    pub result: Option<etas_types::TypeId>,
    pub arms: Vec<HandlerArmFact>,
}

#[derive(
    Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub struct HandlerArmFact {
    pub unit: EffectUnit,
    pub action: HandlerActionFact,
    pub resumable: bool,
    pub resumes: ResumeSummary,
    pub completion: HandlerCompletionSummary,
    pub arm_effects: EffectRow,
}

#[derive(
    Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub struct HandlerActionFact {
    pub effect_segments: Vec<String>,
    pub action: String,
    pub action_symbol: Option<SymbolId>,
    pub effect_type_args: Vec<etas_types::TypeId>,
    #[serde(deserialize_with = "etas_hir::deserialize_revision_span")]
    pub span: Span,
}

#[derive(
    Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub enum ResumeSummary {
    None,
    Once,
    Multiple,
}

#[derive(
    Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub struct HandlerCompletionSummary {
    pub resumes: ResumeSummary,
    pub finishes: FinishSummary,
    pub terminates_never: bool,
}

#[derive(
    Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub enum FinishSummary {
    None,
    Once,
    Multiple,
}

#[derive(
    Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub struct HandleApplicationFact {
    pub handler: HandlerValueRef,
    pub handled: EffectRow,
    pub produced: EffectRow,
    pub remaining: EffectRow,
    /// Applied arm traces at their request positions, or an explicit widened
    /// approximation. None means the handler's latent trace is unavailable.
    pub action_trace: Option<crate::ActionTraceDomain>,
}

#[derive(
    Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub enum HandlerValueRef {
    Expr { expr: HirExprId },
}

#[derive(
    Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub struct TryCaptureFact {
    pub operand: HirExprId,
    pub captured_error: etas_types::TypeId,
    pub result_type: etas_types::TypeId,
    pub conversions: Vec<ErrorConversionFact>,
}

#[derive(
    Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub struct ErrorConversionFact {
    pub source_error: etas_types::TypeId,
    pub target_error: etas_types::TypeId,
}

#[cfg(test)]
mod execution_archive_tests {
    use super::*;

    #[test]
    fn execution_archive_preserves_canonical_unit_contracts_after_roundtrip() {
        let item = HirItemId(7);
        let mut summary = EffectSummary::local();
        summary.require_runtime(crate::RuntimeRequirementReason::TaskScheduler);
        let facts = EffectFacts {
            item_effects: [(item, summary.clone())].into(),
            unit_effects: [(EffectUnit::Item(item), summary.clone())].into(),
            ..Default::default()
        };
        let bytes =
            bincode::serde::encode_to_vec(facts.for_execution(), bincode::config::standard())
                .unwrap();
        let (restored, used): (EffectFacts, _) =
            bincode::serde::decode_from_slice(&bytes, bincode::config::standard()).unwrap();
        assert_eq!(used, bytes.len());
        assert_eq!(
            restored.unit_summary(&EffectUnit::Item(item)),
            Some(&summary)
        );
        assert_eq!(restored.item_effects.get(&item), Some(&summary));
        assert_eq!(
            facts.unit_effects.get(&EffectUnit::Item(item)),
            Some(&summary)
        );
    }
}

/// A descriptor graph is already owned by the authenticated import. Bind the
/// current revision's graph once, both for inference and for restored facts.
pub(crate) fn bind_descriptor_graphs(
    graphs: &mut BTreeMap<
        etas_code::CodeFingerprint,
        Arc<etas_code::descriptor::DescriptorGraphInput>,
    >,
    summaries: &[crate::AnchoredExternalMetadata<crate::ExternalEffectSummaryMetadata>],
    control: Option<&dyn etas_utils::PipelineExecutionControl>,
) -> Result<(), crate::EffectPipelineError> {
    for metadata in summaries {
        if let Some(control) = control {
            control
                .checkpoint()
                .map_err(crate::EffectPipelineError::Interrupted)?;
        }
        let Some(contract) = &metadata.callable_contract else {
            continue;
        };
        let graph = graphs
            .entry(contract.descriptor_fingerprint)
            .or_insert_with(|| contract.graph.clone());
        if !Arc::ptr_eq(graph, &contract.graph) && graph != &contract.graph {
            return Err(crate::EffectPipelineError::InvalidCallableFacts {
                reason: "external descriptor fingerprint identifies different graphs".into(),
            });
        }
    }
    Ok(())
}
