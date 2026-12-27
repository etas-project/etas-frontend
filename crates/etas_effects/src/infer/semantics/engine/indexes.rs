use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet, HashMap},
    sync::{Arc, OnceLock},
};

use etas_code::{
    CallableId, CodeFingerprint, MethodId,
    descriptor::{DescriptorGraph, DescriptorGraphInput, ParameterDefaultInfo, TraceInfoRef},
};
use etas_hir::HirExprId;
use etas_package_metadata::{CallableValueGraph, CallableValueParameter};
use etas_utils::{PipelineExecutionControl, PipelineInterruption};

use super::super::metadata_callable::MethodTemplate;
use super::EffectSemantics;
use crate::{
    AnchoredExternalMetadata, CallableReturnReference, EffectRow, EffectUnit,
    ExternalCallableContract, ExternalEffectSummaryMetadata, ExternalParameterDefaultMetadata,
    infer::{analysis::EffectAnalysisInput, semantics::state::LatentSource},
};

type Summary = AnchoredExternalMetadata<ExternalEffectSummaryMetadata>;
type DefaultArgument = AnchoredExternalMetadata<ExternalParameterDefaultMetadata>;

/// All keys and metadata belong to the checked revision. No call-site span,
/// substituted type, runtime environment or inferred effect enters this table.
#[derive(Default)]
pub(crate) struct ExternalIndexes<'a> {
    pub(crate) implementation_graphs: BTreeMap<CodeFingerprint, Option<usize>>,
    pub(crate) implementation_identities: BTreeMap<&'a MethodId, Option<usize>>,
    pub(crate) metadata_callables: BTreeMap<CodeFingerprint, Option<usize>>,
    pub(crate) default_graphs: BTreeMap<CodeFingerprint, &'a DefaultArgument>,
    pub(crate) defaults: BTreeMap<&'a ParameterDefaultInfo, &'a DefaultArgument>,
    pub(crate) callables: BTreeMap<&'a CallableId, Option<&'a Summary>>,
    pub(crate) paths: BTreeMap<&'a [String], &'a Summary>,
    descriptors: BTreeMap<CodeFingerprint, Descriptor<'a>>,
    methods: Vec<MethodGraph<'a>>,
}

struct MethodGraph<'a> {
    source: &'a CallableValueGraph,
    projections: OnceLock<Vec<CallableValueParameter>>,
    template: OnceLock<Box<MethodTemplate>>,
}

struct Descriptor<'a> {
    source: &'a Arc<DescriptorGraphInput>,
    graph: OnceLock<Option<DescriptorGraph>>,
    coverage: BTreeMap<(TraceInfoRef, TraceInfoRef), OnceLock<bool>>,
}

impl<'a> ExternalIndexes<'a> {
    pub(super) fn new(
        input: &EffectAnalysisInput<'a>,
        control: Option<&dyn PipelineExecutionControl>,
    ) -> Result<Self, PipelineInterruption> {
        let mut index = Self {
            methods: Vec::with_capacity(input.external_implementations.len()),
            ..Self::default()
        };
        for default in input.external_defaults {
            index
                .default_graphs
                .entry(default.graph_key)
                .or_insert(default);
            index.defaults.entry(&default.reference).or_insert(default);
        }
        for (position, method) in input.external_implementations.iter().enumerate() {
            if let Some(control) = control {
                control.checkpoint()?;
            }
            index
                .implementation_identities
                .entry(&method.identity)
                .and_modify(|entry| *entry = None)
                .or_insert(Some(position));
            index
                .implementation_graphs
                .entry(method.graph_key)
                .and_modify(|entry| *entry = None)
                .or_insert(Some(position));
            index.methods.push(MethodGraph {
                source: &method.graph,
                projections: OnceLock::new(),
                template: OnceLock::new(),
            });
            if let Some(contract) = &method.callable_contract {
                index.register_descriptor(contract);
            }
        }
        for (position, metadata) in input.external_summaries.iter().enumerate() {
            if let Some(control) = control {
                control.checkpoint()?;
            }
            if let Some(key) = metadata.callable_graph_key {
                index
                    .metadata_callables
                    .entry(key)
                    .and_modify(|entry| *entry = None)
                    .or_insert(Some(position));
            }
            if super::external_summary_matches_path(metadata, &metadata.item) {
                index.paths.entry(&metadata.item).or_insert(metadata);
            }
            let Some(contract) = &metadata.callable_contract else {
                continue;
            };
            index.register_descriptor(contract);
            // Aliases may differ only in import spelling. Preserve the first
            // anchor and the old ambiguity rule, but compare once per revision.
            index
                .callables
                .entry(&contract.header.id)
                .and_modify(|entry| {
                    if let Some(first) = *entry {
                        let mut alias = metadata.metadata.clone();
                        alias.item.clone_from(&first.item);
                        if alias != first.metadata {
                            *entry = None;
                        }
                    }
                })
                .or_insert(Some(metadata));
        }
        Ok(index)
    }

    fn register_descriptor(&mut self, contract: &'a ExternalCallableContract) {
        let descriptor = self
            .descriptors
            .entry(contract.descriptor_fingerprint)
            .or_insert_with(|| Descriptor {
                source: &contract.graph,
                graph: OnceLock::new(),
                coverage: BTreeMap::new(),
            });
        if let (Some(trace), Some(outcomes)) = (
            contract.header.analysis.trace,
            contract.header.analysis.outcomes,
        ) {
            descriptor.coverage.entry((trace, outcomes)).or_default();
        }
    }

    fn method(&self, key: CodeFingerprint, graph: &CallableValueGraph) -> Option<&MethodGraph<'a>> {
        let index = self.implementation_graphs.get(&key).copied().flatten()?;
        self.methods
            .get(index)
            .filter(|method| std::ptr::eq(method.source, graph))
    }

    pub(crate) fn method_template(
        &self,
        key: CodeFingerprint,
        graph: &CallableValueGraph,
    ) -> Option<&OnceLock<Box<MethodTemplate>>> {
        self.method(key, graph).map(|method| &method.template)
    }

    /// Every capture and application reads the same projection references.
    /// Discover them once by traversing the whole published method graph.
    pub(crate) fn projected_parameters(
        &self,
        key: CodeFingerprint,
        graph: &CallableValueGraph,
    ) -> Cow<'_, [CallableValueParameter]> {
        let collect = || {
            graph
                .parameter_references()
                .into_iter()
                .filter(|parameter| parameter.projection.is_some())
                .collect::<Vec<_>>()
        };
        match self.method(key, graph) {
            Some(method) => Cow::Borrowed(method.projections.get_or_init(collect)),
            _ => Cow::Owned(collect()),
        }
    }

    pub(super) fn descriptor_graphs_validated(&self) -> usize {
        self.descriptors
            .values()
            .filter(|slot| slot.graph.get().is_some())
            .count()
    }

    pub(crate) fn checked_descriptor(
        &self,
        contract: &ExternalCallableContract,
    ) -> (Option<DescriptorGraph>, Option<&OnceLock<bool>>) {
        let validate =
            || DescriptorGraph::new(contract.graph.as_ref().clone(), Default::default()).ok();
        let Some(entry) = self
            .descriptors
            .get(&contract.descriptor_fingerprint)
            .filter(|entry| entry.source == &contract.graph)
        else {
            // Never lend another descriptor's proof to a conflicting graph.
            // Fact materialization still reports conflicting fingerprints.
            return (validate(), None);
        };
        let roots = contract
            .header
            .analysis
            .trace
            .zip(contract.header.analysis.outcomes);
        (
            entry.graph.get_or_init(validate).clone(),
            roots.and_then(|key| entry.coverage.get(&key)),
        )
    }
}

#[derive(Default)]
pub(crate) struct CallableIndexes {
    pub(crate) active_agent_methods: OnceLock<BTreeSet<etas_hir::HirItemId>>,
    pub(crate) capture_sites: OnceLock<super::super::capture_environment::CaptureSites>,
    pub(crate) references: BTreeMap<CallableReturnReference, LatentSource>,
    pub(crate) standard: HashMap<HirExprId, crate::StdCallableEffectFact>,
    pub(crate) native_targets: HashMap<HirExprId, BTreeSet<EffectUnit>>,
    pub(crate) actions: HashMap<HirExprId, crate::facts::StdActionCallFact>,
    pub(crate) rows: HashMap<HirExprId, Vec<(String, EffectRow)>>,
    pub(crate) diagnostics: Vec<etas_core::Diagnostic>,
}

impl EffectSemantics<'_> {
    pub(crate) fn std_callable_value(
        &self,
        expr: &HirExprId,
    ) -> Option<&crate::StdCallableEffectFact> {
        self.inputs
            .std_callable_values
            .get(expr)
            .or_else(|| self.callables.standard.get(expr))
    }
}
