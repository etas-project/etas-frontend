use std::{
    collections::{BTreeMap, HashMap, HashSet},
    sync::Arc,
};

use etas_core::{Diagnostic, EffectDiagnosticCode, Span};
use etas_types::{EffectArgRef, TypeOutput};

use super::anchors::ExternalImportAnchorIndex;
use crate::{
    ProjectEnvironmentInput, ProjectExternalActionArgKindInput,
    ProjectExternalActionTraceEventSourceInput, ProjectExternalActionTraceInput,
    ProjectExternalCallableGenericParamKindInput, ProjectExternalEffectArgInput,
    ProjectExternalEffectRefInput, ProjectExternalEffectRowInput,
    ProjectExternalPublicMetadataInput, ProjectExternalTraceSpecClauseKindInput,
};

use etas_effects::AnchoredExternalMetadata;

pub(super) struct Inputs {
    pub diagnostics: Vec<Diagnostic>,
    pub summaries: Vec<AnchoredExternalMetadata<etas_effects::ExternalEffectSummaryMetadata>>,
    pub implementations:
        Vec<AnchoredExternalMetadata<etas_effects::ExternalSpecImplementationMetadata>>,
    pub defaults: Vec<AnchoredExternalMetadata<etas_effects::ExternalParameterDefaultMetadata>>,
    pub traces: Vec<AnchoredExternalMetadata<etas_effects::ExternalTraceSpecSummaryMetadata>>,
    pub artifacts: Vec<etas_effects::ExternalArtifactAnchor>,
    pub tools: Vec<etas_effects::ToolProviderBindingMetadata>,
}

mod defaults;
mod descriptor_paths;
pub(super) use defaults::external_parameter_defaults;

fn method_graph_key(method: &etas_package_metadata::PublishedMethod) -> etas_code::CodeFingerprint {
    let graph = etas_package_metadata::published_method_input_fingerprint(method);
    etas_code::CodeFingerprint::of_parts(
        "etas.effects.external-implementation.v1",
        [
            method.identity.fingerprint().as_bytes().as_slice(),
            graph.as_bytes().as_slice(),
        ],
    )
}

pub(super) fn external_implementations(
    environment: &ProjectEnvironmentInput,
    types: &TypeOutput,
    contracts: &mut ExternalContractIndex<'_>,
    anchors: &ExternalImportAnchorIndex,
    diagnostics: &mut Vec<Diagnostic>,
) -> Result<
    Vec<etas_effects::AnchoredExternalMetadata<etas_effects::ExternalSpecImplementationMetadata>>,
    String,
> {
    let mut result: Vec<
        etas_effects::AnchoredExternalMetadata<etas_effects::ExternalSpecImplementationMetadata>,
    > = Vec::new();
    let mut signatures = HashMap::with_capacity(types.facts.external_methods.len());
    for fact in &types.facts.external_methods {
        let signature = signatures.entry(&fact.identity).or_insert(Some(fact));
        if signature.is_some_and(|prior| prior.signature != fact.signature) {
            *signature = None;
        }
    }
    let mut published = HashMap::new();
    for package in &environment.external_public_metadata {
        let Some(span) = anchors.package_span(package.package) else {
            continue;
        };
        for method in &package.methods {
            let checked =
                (|| -> Result<Option<etas_effects::ExternalSpecImplementationMetadata>, String> {
                    let signature = signatures.get(&method.identity)
                        .ok_or("external implementation graph has no checked method signature")?
                        .ok_or("external implementation graph has conflicting checked method signatures")?;
                    if let Some(&existing) = published.get(&method.identity) {
                        if existing != &method.callable {
                            return Err("external implementation method identity has conflicting behavior graphs".into());
                        }
                        return Ok(None);
                    }
                    let callable = etas_code::CallableId::method(method.identity.clone());
                    let graph_key = contracts
                        .installed
                        .as_ref()
                        .and_then(|installed| installed.method_graph_key(&callable))
                        .unwrap_or_else(|| method_graph_key(method));
                    Ok(Some(etas_effects::ExternalSpecImplementationMetadata {
                        identity: method.identity.clone(),
                        owner_params: signature.owner_params.clone(),
                        graph_key,
                        graph: std::sync::Arc::new(method.callable.clone()),
                        values: crate::project::lower_callable_graph(&method.callable, types)?,
                        objects: crate::project::lower_callable_objects(&method.callable, types)?,
                        requirements: crate::project::lower_method_requirements(
                            &method.requirements,
                            types,
                        )?,
                        callable_contract: contracts.get_callable(&callable)?,
                    }))
                })();
            match checked {
                Ok(Some(metadata)) => {
                    published.insert(&method.identity, &method.callable);
                    result.push(etas_effects::AnchoredExternalMetadata {
                        package: package.package.0,
                        span,
                        metadata,
                    });
                }
                Ok(None) => {}
                Err(reason) => push_external_metadata_diagnostic(diagnostics, span, reason),
            }
        }
    }
    Ok(result)
}

pub(super) fn external_effect_metadata(
    environment: &ProjectEnvironmentInput,
    types: &TypeOutput,
    anchors: &ExternalImportAnchorIndex,
    diagnostics: &mut Vec<Diagnostic>,
) -> Result<etas_effects::DependencyEffectMetadata, String> {
    let mut metadata = environment.external_effect_metadata.clone();
    for public_metadata in &environment.external_public_metadata {
        metadata
            .tags
            .extend(public_metadata.effects.iter().map(|effect| {
                etas_effects::DependencyEffectTag {
                    path: effect.path.clone(),
                    runtime_requirement: None,
                }
            }));
        for action in &public_metadata.actions {
            match external_dependency_action(action, types) {
                Ok(action) => {
                    if let Some(existing) = metadata
                        .actions
                        .iter()
                        .find(|existing| existing.path == action.path)
                    {
                        if existing != &action {
                            return Err(format!(
                                "conflicting external metadata for action `{}`",
                                action.path.join(".")
                            ));
                        }
                        continue;
                    }
                    metadata.actions.push(action);
                }
                Err(message) => match anchors.item_span(public_metadata.package, &action.path) {
                    Some(span) => push_external_metadata_diagnostic(diagnostics, span, message),
                    None => {
                        return Err(format!(
                            "invalid external metadata for action `{}` has no resolved import anchor: {message}",
                            action.path.join(".")
                        ));
                    }
                },
            }
        }
    }
    Ok(metadata)
}

fn external_dependency_action(
    action: &crate::ProjectExternalActionSignatureInput,
    types: &TypeOutput,
) -> Result<etas_effects::DependencyEffectAction, String> {
    if action.selector_param_names.len() != action.effect_args.len() {
        return Err(format!(
            "invalid external package metadata: action `{}` selector_param_names length {} does not match effect_args length {}",
            action.path.join("."),
            action.selector_param_names.len(),
            action.effect_args.len()
        ));
    }
    if action.selector_defaults.len() != action.effect_args.len() {
        return Err(format!(
            "invalid external package metadata: action `{}` selector_defaults length {} does not match effect_args length {}",
            action.path.join("."),
            action.selector_defaults.len(),
            action.effect_args.len()
        ));
    }
    for (index, (kind, default)) in action
        .effect_args
        .iter()
        .zip(&action.selector_defaults)
        .enumerate()
    {
        let Some(default) = default else {
            continue;
        };
        if !external_selector_default_matches_kind(default, kind) {
            return Err(format!(
                "invalid external package metadata: action `{}` selector default at index {index} does not match selector kind",
                action.path.join(".")
            ));
        }
    }
    let selector_defaults = action
        .selector_defaults
        .iter()
        .map(|default| match default {
            Some(arg) => external_effect_arg(arg, types).map(Some),
            None => Ok(None),
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(etas_effects::DependencyEffectAction {
        selects_by_owner: action.selects_by_owner,
        path: action.path.clone(),
        effect_args: action
            .effect_args
            .iter()
            .map(external_action_arg_kind)
            .collect(),
        selector_param_names: action.selector_param_names.clone(),
        selector_defaults,
        returns_never: action.returns_never,
        has_default_handler: action.default_handler_effects.is_some(),
        runtime_requirement: None,
    })
}

fn external_selector_default_matches_kind(
    default: &ProjectExternalEffectArgInput,
    kind: &ProjectExternalActionArgKindInput,
) -> bool {
    if matches!(default, ProjectExternalEffectArgInput::Wildcard) {
        return true;
    }
    match kind {
        ProjectExternalActionArgKindInput::Type => {
            matches!(default, ProjectExternalEffectArgInput::Type(_))
        }
        ProjectExternalActionArgKindInput::MemoryPlace
        | ProjectExternalActionArgKindInput::StaticResourcePath { .. } => {
            matches!(default, ProjectExternalEffectArgInput::Path(_))
        }
        ProjectExternalActionArgKindInput::StringPattern => matches!(
            default,
            ProjectExternalEffectArgInput::String(_)
                | ProjectExternalEffectArgInput::Int(_)
                | ProjectExternalEffectArgInput::Path(_)
        ),
    }
}

fn external_action_arg_kind(
    kind: &ProjectExternalActionArgKindInput,
) -> etas_effects::EffectActionArgKind {
    match kind {
        ProjectExternalActionArgKindInput::Type => etas_effects::EffectActionArgKind::Type,
        ProjectExternalActionArgKindInput::MemoryPlace => {
            etas_effects::EffectActionArgKind::MemoryPlace
        }
        ProjectExternalActionArgKindInput::StaticResourcePath { ty } => {
            etas_effects::EffectActionArgKind::StaticResourcePath { ty: ty.clone() }
        }
        ProjectExternalActionArgKindInput::StringPattern => {
            etas_effects::EffectActionArgKind::StringPattern
        }
    }
}

fn external_effect_arg(
    arg: &ProjectExternalEffectArgInput,
    types: &TypeOutput,
) -> Result<EffectArgRef, String> {
    etas_types::lower::external::lower_external_effect_arg_from_output(
        types,
        &super::super::type_check_bridge::convert_external_effect_arg(arg),
    )
    .map_err(|error| error.message)
}

fn push_external_metadata_diagnostic(
    diagnostics: &mut Vec<Diagnostic>,
    span: Span,
    message: String,
) {
    diagnostics.push(Diagnostic::effect_check(
        EffectDiagnosticCode::IncompleteEffectFacts,
        span,
        message,
    ));
}

pub(super) fn tool_provider_bindings(
    environment: &ProjectEnvironmentInput,
) -> Vec<etas_effects::ToolProviderBindingMetadata> {
    environment
        .tool_bindings
        .iter()
        .map(|binding| etas_effects::ToolProviderBindingMetadata {
            tool: binding
                .tool
                .split('.')
                .filter(|segment| !segment.is_empty())
                .map(str::to_owned)
                .collect(),
            provider: binding.provider.clone(),
            effect_row: binding.effect_row.clone(),
            action_row: binding.action_row.clone(),
        })
        .collect()
}

pub(super) fn external_effect_summaries(
    environment: &ProjectEnvironmentInput,
    types: &TypeOutput,
    contracts: &mut ExternalContractIndex<'_>,
    anchors: &ExternalImportAnchorIndex,
    diagnostics: &mut Vec<Diagnostic>,
) -> Result<
    Vec<etas_effects::AnchoredExternalMetadata<etas_effects::ExternalEffectSummaryMetadata>>,
    String,
> {
    let mut summaries = Vec::new();
    let mut seen = HashSet::<(Option<String>, &[String])>::new();
    for metadata in &environment.external_public_metadata {
        if anchors.package_span(metadata.package).is_none() {
            continue;
        }
        let package = environment
            .external_packages
            .iter()
            .find(|package| package.id == metadata.package);
        let package_identity = package.map(|package| {
            format!(
                "{}@{}#{}",
                package.name, package.version, package.import_root
            )
        });
        let import_root = package.map(|package| package.import_root.clone());
        let signatures = external_signatures(metadata);
        for summary in &metadata.effect_summaries {
            let Some(summary_span) = anchors.item_span(metadata.package, &summary.item) else {
                continue;
            };
            seen.insert((package_identity.clone(), &summary.item));
            let contract = match &summary.definition {
                Some(definition) => etas_code::CallableId::declaration(definition.clone())
                    .map_err(|error| error.to_string())
                    .and_then(|identity| contracts.get_callable(&identity)),
                None => contracts.get(metadata.package, &summary.item),
            };
            match contract.and_then(|contract| {
                external_effect_summary_metadata(
                    summary,
                    package_identity.clone(),
                    import_root.clone(),
                    signatures
                        .get(&(summary.definition.as_ref(), summary.item.as_slice()))
                        .copied()
                        .unwrap_or_default(),
                    types,
                    contract,
                )
            }) {
                Ok(summary) => summaries.push(etas_effects::AnchoredExternalMetadata {
                    package: metadata.package.0,
                    span: summary_span,
                    metadata: summary,
                }),
                Err(message) => {
                    push_external_metadata_diagnostic(diagnostics, summary_span, message)
                }
            }
        }

        for item in metadata
            .flows
            .iter()
            .map(|signature| &signature.path)
            .chain(
                metadata
                    .agents
                    .iter()
                    .filter(|agent| agent.output.is_some())
                    .map(|signature| &signature.path),
            )
            .chain(metadata.tools.iter().map(|signature| &signature.path))
            .chain(metadata.values.iter().filter_map(|value| {
                matches!(
                    value.ty.as_ref(),
                    Some(crate::ProjectExternalTypeInput::Function { .. })
                )
                .then_some(&value.path)
            }))
        {
            let Some(item_span) = anchors.item_span(metadata.package, item) else {
                continue;
            };
            if !seen.insert((package_identity.clone(), item)) {
                continue;
            }
            diagnostics.push(Diagnostic::effect_check(
                EffectDiagnosticCode::IncompleteEffectFacts,
                item_span,
                format!(
                    "external callable `{}` does not provide a solved effect summary",
                    item.join(".")
                ),
            ));
        }
    }
    Ok(summaries)
}

type ContractCandidate<'a> = (
    usize,
    &'a etas_code::descriptor::DefinitionDescriptorSet,
    &'a etas_code::descriptor::CallableHeaderInfo,
);

impl crate::StandardLibraryInterface {
    /// Compile the SDK-only import index before splitting callable behaviors.
    /// Resolve all action aliases and check duplicate headers in the producer.
    pub fn prepare_effect_contracts(
        &self,
        registry: &etas_std::StdRegistry,
    ) -> Result<crate::StandardLibraryContracts, String> {
        let mut environment = ProjectEnvironmentInput::default();
        self.append_environment(&mut environment);
        let index = ExternalContractIndex::new(&environment, registry, None, false)?;
        let mut slots = BTreeMap::new();
        if let Some(headers) = &self.descriptors.headers {
            for (slot, header) in headers.callables.iter().enumerate() {
                if let Some(previous) = slots.insert(&header.id, slot)
                    && &headers.callables[previous] != header
                {
                    return Err("conflicting installed callable contracts".into());
                }
            }
        }
        let mut method_graph_keys = self
            .metadata
            .methods
            .iter()
            .filter_map(|method| {
                let callable = etas_code::CallableId::method(method.identity.clone());
                let slot = slots.get(&callable)?;
                Some((*slot, method_graph_key(method)))
            })
            .collect::<Vec<_>>();
        method_graph_keys.sort_unstable_by_key(|&(slot, _)| slot);
        Ok(crate::StandardLibraryContracts {
            method_graph_keys,
            headers: slots.into_values().collect(),
            definition_paths: index.definition_paths,
            graph: Default::default(),
        })
    }
}

struct InstalledContracts<'a> {
    index: &'a crate::StandardLibraryContracts,
    descriptors: &'a etas_code::descriptor::DefinitionDescriptorSet,
    fingerprint: etas_code::CodeFingerprint,
}

impl InstalledContracts<'_> {
    fn header_slot(&self, identity: &etas_code::CallableId) -> Option<usize> {
        let headers = &self.descriptors.headers.as_ref()?.callables;
        let position = self
            .index
            .headers
            .binary_search_by(|&i| headers[i].id.cmp(identity))
            .ok()?;
        Some(self.index.headers[position])
    }

    fn method_graph_key(
        &self,
        identity: &etas_code::CallableId,
    ) -> Option<etas_code::CodeFingerprint> {
        let slot = self.header_slot(identity)?;
        let records = &self.index.method_graph_keys;
        let i = records.binary_search_by_key(&slot, |&(i, _)| i).ok()?;
        Some(records[i].1)
    }
}

#[derive(Default)]
pub(super) struct ExternalContractIndex<'a> {
    installed: Option<InstalledContracts<'a>>,
    paths: HashMap<crate::ExternalPackageId, HashMap<Vec<String>, &'a etas_code::DefinitionKey>>,
    candidates: HashMap<&'a etas_code::CallableId, Vec<ContractCandidate<'a>>>,
    graphs: HashMap<usize, Arc<etas_code::descriptor::DescriptorGraphInput>>,
    fingerprints: HashMap<usize, etas_code::CodeFingerprint>,
    definition_paths: Arc<BTreeMap<etas_code::DefinitionKey, Vec<Vec<String>>>>,
}

impl<'a> ExternalContractIndex<'a> {
    pub(super) fn new(
        environment: &'a ProjectEnvironmentInput,
        std_registry: &etas_std::StdRegistry,
        library: Option<&'a crate::StandardLibraryInterface>,
        installed_only: bool,
    ) -> Result<Self, String> {
        // Only the single, authenticated package has the installer's complete
        // alias set. Other origins and path-only inputs use the normal merge.
        if installed_only
            && let Some(library) = library
            && let Some(fingerprint) = library.installed_fingerprint(&library.descriptors)
            && let Some(index) = library.installed_contracts(std_registry)
            && environment.external_public_metadata.iter().all(|metadata| {
                metadata
                    .effect_summaries
                    .iter()
                    .all(|s| s.definition.is_some())
            })
        {
            return Ok(Self {
                installed: Some(InstalledContracts {
                    index,
                    descriptors: &library.descriptors,
                    fingerprint,
                }),
                ..Self::default()
            });
        }
        let mut fingerprints = HashMap::new();
        let mut paths = HashMap::new();
        let mut candidates = HashMap::<_, Vec<_>>::new();
        let mut definition_paths = BTreeMap::<etas_code::DefinitionKey, Vec<Vec<String>>>::new();
        // Only descriptor action resolution consumes definition_paths. Build
        // all aliases of those identities, including re-exports. Named lookups
        // are separate and only needed for summaries lacking a definition.
        let referenced = descriptor_paths::referenced(environment);
        let package = crate::code::identity::standard_package_key(std_registry)
            .map_err(|error| error.to_string())?;
        for symbol in std_registry.symbols() {
            if let Some(key) = std_registry.declaration_key(symbol.id)
                && !referenced.contains(key)
            {
                continue;
            }
            if let Some(identity) =
                crate::code::identity::standard_definition_key(std_registry, package, symbol)
                    .map_err(|error| error.to_string())?
                && referenced.contains(&identity)
            {
                definition_paths
                    .entry(identity)
                    .or_default()
                    .push(symbol.qualified_path.clone());
            }
        }
        let named = environment
            .external_public_metadata
            .iter()
            .filter(|metadata| {
                metadata
                    .effect_summaries
                    .iter()
                    .any(|s| s.definition.is_none())
            })
            .map(|metadata| metadata.package)
            .collect::<HashSet<_>>();
        for origin in &environment.external_definition_origins {
            let mut by_path = HashMap::new();
            let needs_paths = named.contains(&origin.package);
            for binding in &origin.origins.declarations {
                let include = referenced.contains(&binding.definition);
                if needs_paths {
                    let path = binding.path();
                    if include {
                        definition_paths
                            .entry(binding.definition.clone())
                            .or_default()
                            .push(path.clone());
                    }
                    by_path.insert(path, &binding.definition);
                } else if include {
                    definition_paths
                        .entry(binding.definition.clone())
                        .or_default()
                        .push(binding.path());
                }
            }
            paths.insert(origin.package, by_path);
            if let Some(set) = origin.descriptors.as_deref()
                && let Some(headers) = &set.headers
            {
                let index = std::ptr::from_ref(set) as usize;
                if let Some(digest) = library.and_then(|lib| lib.installed_fingerprint(set)) {
                    fingerprints.insert(index, digest);
                }
                for header in &headers.callables {
                    candidates
                        .entry(&header.id)
                        .or_default()
                        .push((index, set, header));
                }
            }
        }
        Ok(Self {
            installed: None,
            paths,
            candidates,
            graphs: HashMap::new(),
            fingerprints,
            definition_paths: Arc::new(definition_paths),
        })
    }

    fn get(
        &mut self,
        package: crate::ExternalPackageId,
        path: &[String],
    ) -> Result<Option<etas_effects::ExternalCallableContract>, String> {
        let Some(identity) = self.paths.get(&package).and_then(|paths| paths.get(path)) else {
            return Ok(None);
        };
        if !identity.kind().is_callable() {
            return Ok(None);
        }
        let identity = etas_code::CallableId::declaration((*identity).clone())
            .map_err(|error| error.to_string())?;
        self.get_callable(&identity)
    }

    fn get_callable(
        &mut self,
        identity: &etas_code::CallableId,
    ) -> Result<Option<etas_effects::ExternalCallableContract>, String> {
        if let Some(installed) = &self.installed {
            let Some(slot) = installed.header_slot(identity) else {
                return Ok(None);
            };
            let descriptors = installed.descriptors;
            let header = &descriptors
                .headers
                .as_ref()
                .expect("installed callable")
                .callables[slot];
            return Ok(Some(etas_effects::ExternalCallableContract {
                definition_paths: installed.index.definition_paths.clone(),
                descriptor_fingerprint: installed.fingerprint,
                header: Arc::new(header.clone()),
                graph: installed
                    .index
                    .graph
                    .get_or_init(|| Arc::new(descriptors.graph.clone()))
                    .clone(),
            }));
        }
        let Some(candidates) = self.candidates.get(identity) else {
            return Ok(None);
        };
        let Some((index, set, header)) = candidates.first().copied() else {
            return Ok(None);
        };
        if candidates.iter().any(|(_, other_set, other_header)| {
            (!std::ptr::eq(*other_set, set) && *other_set != set)
                || (!std::ptr::eq(*other_header, header) && *other_header != header)
        }) {
            return Err(
                "conflicting external callable contracts for one declaration identity".into(),
            );
        }
        Ok(Some(etas_effects::ExternalCallableContract {
            definition_paths: self.definition_paths.clone(),
            descriptor_fingerprint: *self
                .fingerprints
                .entry(index)
                .or_insert_with(|| etas_package_metadata::definition_descriptors_fingerprint(set)),
            header: Arc::new(header.clone()),
            graph: self
                .graphs
                .entry(index)
                .or_insert_with(|| Arc::new(set.graph.clone()))
                .clone(),
        }))
    }
}

fn external_effect_summary_metadata(
    summary: &crate::ProjectExternalEffectSummaryInput,
    package: Option<String>,
    import_root: Option<String>,
    signature_fields: ExternalSignatureFields<'_>,
    types: &TypeOutput,
    callable_contract: Option<etas_effects::ExternalCallableContract>,
) -> Result<etas_effects::ExternalEffectSummaryMetadata, String> {
    if let Some(contract) = &callable_contract {
        let Some(etas_code::descriptor::TypeInfo::Function(signature)) = contract
            .graph
            .types
            .get(contract.header.signature.0 as usize)
        else {
            return Err("external callable contract has no checked function signature".into());
        };
        let params = signature_fields.param_names.len();
        if signature.parameters.len() != params {
            return Err(
                "external callable contract and effect summary have different parameter arity"
                    .into(),
            );
        }
    }
    let latent_flows = summary
        .latent_flows
        .iter()
        .map(|latent| {
            Ok(etas_effects::ExternalLatentFlowSummaryMetadata {
                declared_bound: external_effect_row(&latent.declared_bound, types)?,
                inferred_effects: external_effect_row(&latent.inferred_effects, types)?,
            })
        })
        .collect::<Result<Vec<_>, String>>()?;
    let graph = summary
        .callable_body
        .as_ref()
        .or(summary.returned_callables.as_ref());
    let body_root = summary
        .callable_body
        .as_ref()
        .map(|graph| match graph.sources.as_slice() {
            [etas_package_metadata::CallableValueSource::Value(root)] => Ok(*root),
            _ => Err("external callable body does not own its root".to_owned()),
        })
        .transpose()?;
    let generics = split_external_generic_params(signature_fields.generic_params);
    Ok(etas_effects::ExternalEffectSummaryMetadata {
        body_root,
        callable_contract,
        behavior: summary.behavior.clone(),
        handler_requests: summary.handler_requests.as_ref().map(|template| {
            Ok::<_, String>(etas_effects::ExternalRequestInstantiationMetadata {
                actions: template.actions.iter().map(|instance| Ok(etas_effects::ExternalActionRequestMetadata {
                    injection_name: instance.injection_name.clone(),
                    action: lower_external_effect_metadata(&instance.action, types)?,
                    signature: instance.signature.as_ref().map(|signature| {
                        let lower = |ty| etas_types::lower::external::external_type_id_from_output(types, &super::super::type_check_bridge::convert_external_type(ty)).map_err(|error| error.message);
                        Ok::<_, String>(etas_types::ActionRequestSignature {
                            params: signature.params.iter().map(lower).collect::<Result<_, _>>()?,
                            output: lower(&signature.output)?,
                        })
                    }).transpose()?,
                    type_bindings: instance.type_bindings.as_ref().map(|bindings| bindings.iter().map(|(name, ty)| {
                        Ok((name.clone(), etas_types::lower::external::external_type_id_from_output(types, &super::super::type_check_bridge::convert_external_type(ty)).map_err(|error| error.message)?))
                    }).collect::<Result<_, String>>()).transpose()?,
                })).collect::<Result<_, String>>()?,
                parameters: template.parameters.iter().map(|parameter| Ok(etas_effects::ExternalParameterRequestMetadata {
                    parameter: crate::project::lower_callable_request_target(&parameter.parameter, types)?,
                    excluded: parameter.excluded.iter().map(|effect| lower_external_effect_metadata(effect, types)).collect::<Result<_, _>>()?,
                })).collect::<Result<_, String>>()?,
            })
        }).transpose()?,
        callable_graph_key: graph
            .map(|graph| {
                let graph_key = etas_package_metadata::callable_value_graph_fingerprint(graph)
                    .map_err(|error| error.to_string())?;
                let package = package.as_deref().ok_or_else(|| {
                    "returned callable metadata has no checked package identity".to_owned()
                })?;
                Ok::<_, String>(etas_code::CodeFingerprint::of_parts(
                    "etas.effects.external-callable.v1",
                    std::iter::once(package.as_bytes())
                        .chain(summary.item.iter().map(|segment| segment.as_bytes()))
                        .chain(std::iter::once(graph_key.as_bytes().as_slice())),
                ))
            })
            .transpose()?,
        returned_callables: graph.cloned(),
        object_values: graph
            .map(|graph| crate::project::lower_callable_objects(graph, types))
            .transpose()?.unwrap_or_default(),
        callable_values: graph
            .map(|graph| crate::project::lower_callable_graph(graph, types))
            .transpose()?
            .unwrap_or_default(),
        default_handler_effects: summary
            .default_handler_effects
            .as_ref()
            .map(|effects| {
                Ok::<_, String>(etas_effects::ExternalDefaultHandlerEffectsMetadata {
                    behavior: effects.behavior.as_ref().map(|value| crate::project::lower_default_behavior(value, types)).transpose()?,
                    direct_effects: external_effect_row(&effects.direct_effects, types)?,
                    default_actions: external_effect_row(&effects.default_actions, types)?,
                    handlers: effects
                        .handlers
                        .iter()
                        .map(|handler| {
                            Ok(etas_effects::ExternalDefaultHandlerContributionMetadata {
                                action: lower_external_effect_metadata(&handler.action, types)?,
                                produced: external_effect_row(&handler.produced, types)?,
                            })
                        })
                        .collect::<Result<Vec<_>, String>>()?,
                })
            })
            .transpose()?,
        package,
        import_root,
        item: summary.item.clone(),
        param_names: signature_fields.param_names.to_vec(),
        generic_params: generics.ordered,
        type_param_names: generics.type_params,
        effect_param_names: generics.effect_params,
        public_effects: external_effect_row(&summary.public_effects, types)?,
        requested_actions: external_effect_row(&summary.requested_actions, types)?,
        handled_requested_actions: external_effect_row(&summary.handled_requested_actions, types)?,
        latent_flows,
        action_trace: external_action_trace(&summary.action_trace, types)?,
    })
}

fn external_action_trace(
    trace: &ProjectExternalActionTraceInput,
    types: &TypeOutput,
) -> Result<etas_effects::ExternalActionTraceMetadata, String> {
    Ok(match trace {
        ProjectExternalActionTraceInput::DefaultHandler { guards, body } => {
            etas_effects::ExternalActionTraceMetadata::DefaultHandler {
                guards: guards
                    .iter()
                    .map(|guard| lower_external_effect_metadata(guard, types))
                    .collect::<Result<_, _>>()?,
                body: Box::new(external_action_trace(body, types)?),
            }
        }
        ProjectExternalActionTraceInput::Empty => etas_effects::ExternalActionTraceMetadata::Empty,
        ProjectExternalActionTraceInput::Event { action, source } => {
            etas_effects::ExternalActionTraceMetadata::Event {
                action: lower_external_effect_metadata(action, types)?,
                source: match source {
                    ProjectExternalActionTraceEventSourceInput::Perform => {
                        etas_effects::ActionEventSource::Perform
                    }
                    ProjectExternalActionTraceEventSourceInput::StdIntrinsic => {
                        etas_effects::ActionEventSource::StdIntrinsic
                    }
                    ProjectExternalActionTraceEventSourceInput::AgentCall => {
                        etas_effects::ActionEventSource::AgentCall
                    }
                    ProjectExternalActionTraceEventSourceInput::ExternalMetadata => {
                        etas_effects::ActionEventSource::ExternalMetadata
                    }
                    ProjectExternalActionTraceEventSourceInput::Transfer => {
                        etas_effects::ActionEventSource::Transfer
                    }
                    ProjectExternalActionTraceEventSourceInput::Unknown => {
                        etas_effects::ActionEventSource::Unknown
                    }
                },
            }
        }
        ProjectExternalActionTraceInput::ParameterCall { parameter } => {
            etas_effects::ExternalActionTraceMetadata::ParameterCall {
                parameter: crate::project::lower_callable_request_target(parameter, types)?,
            }
        }
        ProjectExternalActionTraceInput::Seq(children) => {
            etas_effects::ExternalActionTraceMetadata::Seq(
                children
                    .iter()
                    .map(|child| external_action_trace(child, types))
                    .collect::<Result<Vec<_>, _>>()?,
            )
        }
        ProjectExternalActionTraceInput::Choice(children) => {
            etas_effects::ExternalActionTraceMetadata::Choice(
                children
                    .iter()
                    .map(|child| external_action_trace(child, types))
                    .collect::<Result<Vec<_>, _>>()?,
            )
        }
        ProjectExternalActionTraceInput::Recursive { id, body } => {
            etas_effects::ExternalActionTraceMetadata::Recursive {
                id: *id,
                body: body
                    .as_ref()
                    .map(|body| external_action_trace(body, types).map(Box::new))
                    .transpose()?,
            }
        }
        ProjectExternalActionTraceInput::Repeat(child) => {
            etas_effects::ExternalActionTraceMetadata::Repeat(Box::new(external_action_trace(
                child, types,
            )?))
        }
        ProjectExternalActionTraceInput::UnknownOrder(actions) => {
            etas_effects::ExternalActionTraceMetadata::UnknownOrder(
                actions
                    .iter()
                    .map(|action| lower_external_effect_metadata(action, types))
                    .collect::<Result<Vec<_>, _>>()?,
            )
        }
        ProjectExternalActionTraceInput::Widened {
            actions,
            parameter_calls,
        } => etas_effects::ExternalActionTraceMetadata::Widened {
            actions: actions
                .iter()
                .map(|action| lower_external_effect_metadata(action, types))
                .collect::<Result<Vec<_>, _>>()?,
            parameter_calls: parameter_calls
                .iter()
                .map(|target| crate::project::lower_callable_request_target(target, types))
                .collect::<Result<_, _>>()?,
        },
    })
}

fn lower_external_effect_metadata(
    effect: &ProjectExternalEffectRefInput,
    types: &TypeOutput,
) -> Result<etas_effects::ExternalEffectMetadata, String> {
    Ok(etas_effects::ExternalEffectMetadata {
        path: effect.path.clone(),
        args: external_effect_args(&effect.args, types)?,
    })
}

pub(super) fn external_trace_spec_summaries(
    environment: &ProjectEnvironmentInput,
    types: &TypeOutput,
    anchors: &ExternalImportAnchorIndex,
    diagnostics: &mut Vec<Diagnostic>,
) -> Vec<etas_effects::AnchoredExternalMetadata<etas_effects::ExternalTraceSpecSummaryMetadata>> {
    let mut summaries = Vec::new();
    for metadata in &environment.external_public_metadata {
        if anchors.package_span(metadata.package).is_none() {
            continue;
        }
        for summary in &metadata.trace_spec_summaries {
            let Some(summary_span) = anchors.item_span(metadata.package, &summary.trace_spec)
            else {
                continue;
            };
            match external_trace_spec_summary_metadata(summary, types) {
                Ok(summary) => summaries.push(etas_effects::AnchoredExternalMetadata {
                    package: metadata.package.0,
                    span: summary_span,
                    metadata: summary,
                }),
                Err(message) => {
                    push_external_metadata_diagnostic(diagnostics, summary_span, message)
                }
            }
        }
    }
    summaries
}

fn external_trace_spec_summary_metadata(
    summary: &crate::ProjectExternalTraceSpecSummaryInput,
    types: &TypeOutput,
) -> Result<etas_effects::ExternalTraceSpecSummaryMetadata, String> {
    let alternatives = summary
        .alternatives
        .iter()
        .map(|clauses| {
            clauses
                .iter()
                .map(|clause| {
                    if !clause.selector_bounds.is_empty() {
                        return Err(
                            "trace selector bounds require checked replay support".to_owned()
                        );
                    }
                    Ok(etas_effects::ExternalTraceSpecClauseMetadata {
                        kind: external_trace_spec_clause_kind(clause.kind),
                        pattern: clause
                            .pattern
                            .as_ref()
                            .map(|row| external_trace_spec_row(row, types))
                            .transpose()?,
                        guard: clause
                            .guard
                            .as_ref()
                            .map(|row| external_trace_spec_row(row, types))
                            .transpose()?,
                        target: clause
                            .target
                            .as_ref()
                            .map(|row| external_trace_spec_row(row, types))
                            .transpose()?,
                        obligation: clause
                            .obligation
                            .as_ref()
                            .map(|row| external_trace_spec_row(row, types))
                            .transpose()?,
                    })
                })
                .collect::<Result<Vec<_>, String>>()
        })
        .collect::<Result<Vec<_>, String>>()?;
    Ok(etas_effects::ExternalTraceSpecSummaryMetadata {
        trace_spec: summary.trace_spec.clone(),
        definition: summary.definition.clone(),
        alternatives,
    })
}

fn external_trace_spec_clause_kind(
    kind: ProjectExternalTraceSpecClauseKindInput,
) -> etas_effects::ExternalTraceSpecClauseKind {
    match kind {
        ProjectExternalTraceSpecClauseKindInput::Allow => {
            etas_effects::ExternalTraceSpecClauseKind::Allow
        }
        ProjectExternalTraceSpecClauseKindInput::Deny => {
            etas_effects::ExternalTraceSpecClauseKind::Deny
        }
        ProjectExternalTraceSpecClauseKindInput::RequireBefore => {
            etas_effects::ExternalTraceSpecClauseKind::RequireBefore
        }
        ProjectExternalTraceSpecClauseKindInput::RequireAfter => {
            etas_effects::ExternalTraceSpecClauseKind::RequireAfter
        }
    }
}

fn external_trace_spec_row(
    row: &ProjectExternalEffectRowInput,
    types: &TypeOutput,
) -> Result<etas_effects::ExternalTraceSpecEffectRowMetadata, String> {
    Ok(etas_effects::ExternalTraceSpecEffectRowMetadata {
        effects: row
            .effects
            .iter()
            .map(|effect| {
                Ok(etas_effects::ExternalTraceSpecEffectMetadata {
                    path: effect.path.clone(),
                    args: external_effect_args(&effect.args, types)?,
                })
            })
            .collect::<Result<Vec<_>, String>>()?,
    })
}

fn external_effect_row(
    row: &ProjectExternalEffectRowInput,
    types: &TypeOutput,
) -> Result<etas_effects::ExternalEffectRowMetadata, String> {
    Ok(etas_effects::ExternalEffectRowMetadata {
        effects: row
            .effects
            .iter()
            .map(|effect| {
                Ok(etas_effects::ExternalEffectMetadata {
                    path: effect.path.clone(),
                    args: external_effect_args(&effect.args, types)?,
                })
            })
            .collect::<Result<Vec<_>, String>>()?,
        tail: row.tail.clone(),
    })
}

fn external_effect_args(
    args: &[ProjectExternalEffectArgInput],
    types: &TypeOutput,
) -> Result<Vec<EffectArgRef>, String> {
    args.iter()
        .map(|arg| external_effect_arg(arg, types))
        .collect()
}

type ExternalCallableKey<'a> = (Option<&'a etas_code::DefinitionKey>, &'a [String]);

#[derive(Clone, Copy, Default)]
struct ExternalSignatureFields<'a> {
    param_names: &'a [String],
    generic_params: &'a [crate::ProjectExternalCallableGenericParamInput],
}

fn external_signatures(
    metadata: &ProjectExternalPublicMetadataInput,
) -> HashMap<ExternalCallableKey<'_>, ExternalSignatureFields<'_>> {
    let mut signatures = HashMap::new();
    for signature in &metadata.flows {
        signatures.insert(
            (signature.definition.as_ref(), signature.path.as_slice()),
            ExternalSignatureFields {
                param_names: &signature.param_names,
                generic_params: &signature.generic_params,
            },
        );
    }
    for signature in &metadata.agents {
        signatures.insert(
            (None, signature.path.as_slice()),
            ExternalSignatureFields {
                param_names: &signature.param_names,
                generic_params: &signature.generic_params,
            },
        );
    }
    for signature in &metadata.tools {
        signatures.insert(
            (None, signature.path.as_slice()),
            ExternalSignatureFields {
                param_names: &signature.param_names,
                generic_params: &signature.generic_params,
            },
        );
    }
    signatures
}

#[derive(Clone, Debug, Default)]
struct ExternalGenericParams {
    ordered: Vec<(String, etas_types::CallableGenericParamKind)>,
    type_params: Vec<String>,
    effect_params: Vec<String>,
}

fn split_external_generic_params(
    params: &[crate::ProjectExternalCallableGenericParamInput],
) -> ExternalGenericParams {
    let mut result = ExternalGenericParams::default();
    for param in params {
        match param.kind {
            ProjectExternalCallableGenericParamKindInput::Type => {
                result.ordered.push((
                    param.name.clone(),
                    etas_types::CallableGenericParamKind::Type,
                ));
                result.type_params.push(param.name.clone());
            }
            ProjectExternalCallableGenericParamKindInput::Effect => {
                result.ordered.push((
                    param.name.clone(),
                    etas_types::CallableGenericParamKind::Effect,
                ));
                result.effect_params.push(param.name.clone());
            }
        }
    }
    result
}
