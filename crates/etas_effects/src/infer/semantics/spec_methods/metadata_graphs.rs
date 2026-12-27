use super::super::engine::EffectSemantics;
use crate::{
    ExternalActionTraceMetadata, ExternalCallableRequestTarget,
    ExternalRequestInstantiationMetadata, ExternalSpecMethodCallableArgument,
};
use etas_code::CodeFingerprint;
use etas_package_metadata::{CallableValueScope, GenericParamKind};
use etas_types::CallableGenericParamKind;
use std::{
    collections::BTreeMap,
    sync::{Arc, Mutex, OnceLock, Weak},
};

pub(crate) struct MethodCallbackGraph {
    method: Arc<crate::ExternalSpecMethodInvocation>,
    position: usize,
    pub generics: Vec<(String, CallableGenericParamKind)>,
    pub span: etas_core::Span,
}

impl MethodCallbackGraph {
    pub(crate) fn argument(&self) -> Option<&ExternalSpecMethodCallableArgument> {
        self.method.callable_arguments.get(self.position)
    }
}

type PendingMethod = (
    Arc<crate::ExternalSpecMethodInvocation>,
    Vec<(String, CallableGenericParamKind)>,
    etas_core::Span,
);

fn enqueue(
    pending: &mut Vec<PendingMethod>,
    targets: Vec<&ExternalCallableRequestTarget>,
    generics: &[(String, CallableGenericParamKind)],
    span: etas_core::Span,
) {
    pending.extend(targets.into_iter().filter_map(|target| match target {
        ExternalCallableRequestTarget::SpecMethod(method) => {
            Some((method.clone(), generics.to_vec(), span))
        }
        ExternalCallableRequestTarget::Parameter(_)
        | ExternalCallableRequestTarget::ParameterProjection { .. }
        | ExternalCallableRequestTarget::AgentTools(_) => None,
    }));
}

pub(super) fn graph_key(
    method: CodeFingerprint,
    position: u32,
    generics: &[(String, CallableGenericParamKind)],
) -> CodeFingerprint {
    let context = serde_json::to_vec(generics).expect("checked generic interface serializes");
    CodeFingerprint::of_parts(
        "etas.effects.method-callback.v2",
        [
            method.as_bytes().as_slice(),
            position.to_le_bytes().as_slice(),
            context.as_slice(),
        ],
    )
}

pub(super) fn targets<'a>(
    trace: &'a ExternalActionTraceMetadata,
    requests: Option<&'a ExternalRequestInstantiationMetadata>,
) -> Vec<&'a ExternalCallableRequestTarget> {
    let mut targets = requests
        .into_iter()
        .flat_map(|requests| &requests.parameters)
        .map(|parameter| &parameter.parameter)
        .collect::<Vec<_>>();
    let mut pending = vec![trace];
    while let Some(trace) = pending.pop() {
        match trace {
            ExternalActionTraceMetadata::ParameterCall { parameter } => targets.push(parameter),
            ExternalActionTraceMetadata::Widened {
                parameter_calls, ..
            } => targets.extend(parameter_calls),
            ExternalActionTraceMetadata::Seq(parts)
            | ExternalActionTraceMetadata::Choice(parts) => pending.extend(parts),
            ExternalActionTraceMetadata::Repeat(part)
            | ExternalActionTraceMetadata::DefaultHandler { body: part, .. }
            | ExternalActionTraceMetadata::Recursive {
                body: Some(part), ..
            } => pending.push(part),
            ExternalActionTraceMetadata::Empty
            | ExternalActionTraceMetadata::Event { .. }
            | ExternalActionTraceMetadata::Recursive { body: None, .. }
            | ExternalActionTraceMetadata::UnknownOrder(_) => {}
        }
    }
    targets
}

pub(crate) type MethodCallbackGraphs = BTreeMap<CodeFingerprint, Option<MethodCallbackGraph>>;
type Evidence = BTreeMap<CodeFingerprint, Arc<crate::facts::MetadataSpecMethodDefinition>>;

struct CallbackRoots {
    summaries: Vec<PendingMethod>,
    defaults_and_methods: Vec<PendingMethod>,
}

/// Static SDK roots are independent of solver discoveries. A newly inferred
/// method can contribute additional roots between sweeps, so a complete
/// callback index is shared only while the evidence snapshot is identical.
#[derive(Default)]
pub(crate) struct CallbackIndex {
    roots: OnceLock<CallbackRoots>,
    current: Mutex<Option<(Weak<Evidence>, Arc<MethodCallbackGraphs>)>>,
}

impl CallbackIndex {
    pub(crate) fn get(&self, semantics: &EffectSemantics<'_>) -> Arc<MethodCallbackGraphs> {
        let roots = self.roots.get_or_init(|| semantics.callback_roots());
        let evidence = semantics.method_evidence.borrow();
        let mut current = self.current.lock().expect("callback index");
        if let Some((previous, graphs)) = current.as_ref()
            && previous.ptr_eq(&Arc::downgrade(&evidence))
        {
            return graphs.clone();
        }
        let graphs = Arc::new(roots.resolve(&evidence));
        *current = Some((Arc::downgrade(&evidence), graphs.clone()));
        graphs
    }
}

impl EffectSemantics<'_> {
    fn callback_roots(&self) -> CallbackRoots {
        let mut pending = Vec::new();
        for metadata in self.external_summaries {
            enqueue(
                &mut pending,
                targets(&metadata.action_trace, metadata.handler_requests.as_ref()),
                &metadata.generic_params,
                metadata.span,
            );
            if let Some(graph) = &metadata.returned_callables {
                for (position, node) in graph.values.iter().enumerate() {
                    if let Some(checked) = metadata.callable_values.get(position) {
                        let generics = node_generic_kinds(graph, node, &metadata.generic_params);
                        if let Some(generics) = generics {
                            enqueue(
                                &mut pending,
                                targets(&checked.action_trace, checked.handler_requests.as_ref()),
                                &generics,
                                metadata.span,
                            );
                        }
                    }
                }
            }
        }
        let summaries = std::mem::take(&mut pending);
        for default in self.external_defaults {
            let Some(graph) = default.graph.as_ref() else {
                continue;
            };
            for (position, node) in graph.values.iter().enumerate() {
                if let Some(checked) = default.values.get(position)
                    && let Some(generics) = node_generic_kinds(graph, node, &default.generics)
                {
                    enqueue(
                        &mut pending,
                        targets(&checked.action_trace, checked.handler_requests.as_ref()),
                        &generics,
                        default.span,
                    );
                }
            }
        }
        for method in self.external_implementations {
            for (position, checked) in method.values.iter().enumerate() {
                let source = crate::MetadataCallableSource {
                    graph: method.graph_key,
                    value: position as u32,
                    environment: None,
                    analysis: crate::CallableAnalysisKind::CheckedRevision,
                };
                if let Some(generics) = self.metadata_evidence_generics(source) {
                    enqueue(
                        &mut pending,
                        targets(&checked.action_trace, checked.handler_requests.as_ref()),
                        &generics,
                        method.span,
                    );
                }
            }
        }
        CallbackRoots {
            summaries,
            defaults_and_methods: pending,
        }
    }
}

impl CallbackRoots {
    fn resolve(&self, evidence: &Evidence) -> MethodCallbackGraphs {
        // Preserve traversal order, including the anchor chosen for aliases.
        let mut pending = self.summaries.clone();
        pending.extend(evidence.values().map(|definition| {
            (
                definition.invocation.clone(),
                definition.generics.clone(),
                definition.span,
            )
        }));
        pending.extend(self.defaults_and_methods.iter().cloned());
        let mut index = MethodCallbackGraphs::new();
        let mut visited =
            BTreeMap::<CodeFingerprint, Vec<Vec<(String, CallableGenericParamKind)>>>::new();
        while let Some((method, generics, span)) = pending.pop() {
            let contexts = visited.entry(method.identity).or_default();
            if contexts.contains(&generics) {
                continue;
            }
            contexts.push(generics.clone());
            for (position, argument) in method.callable_arguments.iter().enumerate() {
                let key = graph_key(method.identity, argument.position, &generics);
                let entry = MethodCallbackGraph {
                    method: method.clone(),
                    position,
                    generics: generics.clone(),
                    span,
                };
                if let Some(existing) = index.get_mut(&key) {
                    if existing.as_ref().is_some_and(|existing| {
                        existing.argument() != entry.argument()
                            || existing.generics != entry.generics
                    }) {
                        *existing = None;
                    }
                } else {
                    index.insert(key, Some(entry));
                }
                for (position, node) in argument.sources.values.iter().enumerate() {
                    if let Some(checked) = argument.values.get(position)
                        && let Some(generics) =
                            node_generic_kinds(&argument.sources, node, &generics)
                    {
                        enqueue(
                            &mut pending,
                            targets(&checked.action_trace, checked.handler_requests.as_ref()),
                            &generics,
                            span,
                        );
                    }
                }
            }
        }
        index
    }
}

impl EffectSemantics<'_> {
    pub(crate) fn metadata_evidence_generics(
        &self,
        source: crate::MetadataCallableSource,
    ) -> Option<Vec<(String, CallableGenericParamKind)>> {
        self.dependencies
            .read(crate::infer::analysis::dependencies::InputFact::MethodEvidence);
        let (graph, node, _) = self.metadata_callable(source)?;
        let implementation = self
            .external
            .implementation_graphs
            .get(&source.graph)
            .and_then(|index| index.and_then(|index| self.external_implementations.get(index)));
        let default = self.external.default_graphs.get(&source.graph).copied();
        let root = if let Some(method) = implementation {
            method
                .owner_params
                .iter()
                .map(|parameter| (parameter.name.clone(), parameter.kind))
                .collect()
        } else if let Some(proof) = self.frozen_graphs.get(&source.graph) {
            self.native_generic_params(proof.identity.owner)?
                .iter()
                .map(|parameter| (parameter.name.clone(), parameter.kind))
                .collect()
        } else if let Some(entry) = self
            .method_callback_graphs
            .get(&source.graph)
            .and_then(Option::as_ref)
        {
            entry.generics.clone()
        } else if let Some(default) = default {
            default.generics.clone()
        } else {
            self.external_summaries
                .get(
                    self.external
                        .metadata_callables
                        .get(&source.graph)
                        .copied()
                        .flatten()?,
                )?
                .generic_params
                .clone()
        };
        let mut generics = node_generic_kinds(graph, node, &root)?;
        let owner_params = implementation
            .map(|method| method.owner_params.as_slice())
            .or_else(|| default.map(|default| default.owner_params.as_slice()));
        if let Some(owner_params) = owner_params {
            for parameter in owner_params.iter().rev() {
                if !generics.iter().any(|(name, _)| name == &parameter.name) {
                    generics.insert(0, (parameter.name.clone(), parameter.kind));
                }
            }
        }
        Some(generics)
    }
}

fn node_generic_kinds(
    graph: &etas_package_metadata::CallableValueGraph,
    node: &etas_package_metadata::CallableValueNode,
    root: &[(String, CallableGenericParamKind)],
) -> Option<Vec<(String, CallableGenericParamKind)>> {
    node.generic_bindings
        .iter()
        .map(|binding| {
            let kind = match binding.scope {
                CallableValueScope::Root => root.get(binding.position as usize)?.1,
                CallableValueScope::Value(index) => match graph
                    .values
                    .get(index as usize)?
                    .generic_params
                    .get(binding.position as usize)?
                    .kind
                {
                    GenericParamKind::Type => CallableGenericParamKind::Type,
                    GenericParamKind::Effect => CallableGenericParamKind::Effect,
                },
            };
            Some((binding.label.clone(), kind))
        })
        .collect()
}
