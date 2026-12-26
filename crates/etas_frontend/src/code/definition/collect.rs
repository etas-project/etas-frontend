use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    sync::Arc,
};

use etas_code::descriptor::{
    AgentHeaderInfo, CallableHeaderInfo, DefinitionDescriptorSet, DefinitionHeaders,
    DefinitionTypeBinding, DescriptorLimits, GenericOwner,
};
use etas_hir::{HirItem, HirItemId};
use etas_types::{CallableSignature, ItemSignature};

use super::store::{CatalogAgent, CatalogCallable, DefinitionCatalog, NativeCallableSlot};
use crate::{
    CheckedProgram,
    code::{
        descriptor::{AttachedSpecIndex, DefinitionDescriptorProjector, ProjectionError},
        identity::{DefinitionIdentityIndex, DefinitionOrigins},
    },
};

pub(super) fn build(
    checked: CheckedProgram,
    origins: &DefinitionOrigins,
    limits: DescriptorLimits,
    execution: bool,
) -> Result<DefinitionCatalog, ProjectionError> {
    let origins = origins.canonicalized_for_checked(&checked)?;
    let identities = DefinitionIdentityIndex::build_with_limits(&checked, &origins, limits)?;
    build_selected(checked, &origins, identities, limits, None, execution)
        .map(|(catalog, _)| catalog)
}

pub(super) fn build_exported(
    checked: CheckedProgram,
    origins: &DefinitionOrigins,
    identities: DefinitionIdentityIndex,
    limits: DescriptorLimits,
    selection: &BTreeSet<HirItemId>,
) -> Result<DefinitionDescriptorSet, ProjectionError> {
    let origins = origins.canonicalized_for_checked(&checked)?;
    let source = checked.clone();
    let (catalog, declarations) = build_selected(
        checked,
        &origins,
        identities,
        limits,
        Some(selection),
        false,
    )?;
    let agents = catalog
        .agents
        .values()
        .map(|agent| agent.header.clone())
        .collect::<Vec<_>>();
    let flows = catalog
        .callables
        .values()
        .filter(|callable| {
            callable.header.id.as_declaration().is_some_and(|identity| {
                matches!(
                    identity.kind(),
                    etas_code::DefinitionKind::Flow | etas_code::DefinitionKind::Tool
                )
            })
        })
        .map(|callable| callable.header.clone())
        .collect::<Vec<_>>();
    let (snapshots, bodies) = super::snapshots::export(source, &origins, limits, &agents, &flows)?;
    let set = DefinitionDescriptorSet {
        graph: catalog.graph.data().clone(),
        declarations,
        headers: Some(DefinitionHeaders {
            bodies: Some(bodies),
            snapshots: Some(snapshots),
            callables: catalog
                .callables
                .values()
                .map(|callable| callable.header.clone())
                .collect(),
            agents,
        }),
    };
    set.validate(limits)?;
    Ok(set)
}

fn build_selected(
    checked: CheckedProgram,
    origins: &DefinitionOrigins,
    identities: DefinitionIdentityIndex,
    limits: DescriptorLimits,
    selection: Option<&BTreeSet<HirItemId>>,
    execution: bool,
) -> Result<(DefinitionCatalog, Vec<DefinitionTypeBinding>), ProjectionError> {
    checked
        .reflection_targets
        .validate_owner(&checked.types)
        .map_err(ProjectionError::Invalid)?;
    let pending = super::headers::callable_declarations(checked.as_ref().into(), &identities)?;
    let mut projector = DefinitionDescriptorProjector::new(&checked, &identities, limits);
    let mut declarations = BTreeMap::new();
    if let Some(selection) = selection {
        let mut types = BTreeMap::new();
        for item in selection {
            let symbol = match checked.items.get(*item) {
                Some(HirItem::Type(decl)) => decl.symbol,
                Some(HirItem::TypeAlias(decl)) => decl.symbol,
                Some(HirItem::Enum(decl)) => decl.symbol,
                _ => continue,
            };
            let identity = identities
                .symbol(symbol)
                .ok_or(ProjectionError::MissingDeclaration(symbol))?
                .clone();
            types.insert(identity, symbol);
        }
        for (identity, symbol) in types {
            declarations.insert(identity, projector.project_type_declaration(symbol)?);
        }
    }
    let mut callables = BTreeMap::new();
    let mut implementations = BTreeSet::new();
    let mut callable_bindings = HashMap::new();
    for (id, symbol, item) in pending {
        if execution
            && matches!(
                checked.items.get(item),
                Some(HirItem::Flow(etas_hir::HirFlowDecl {
                    body: etas_hir::HirFlowBody::Decl { .. },
                    ..
                })) | Some(HirItem::Tool(etas_hir::HirToolDecl {
                    body: etas_hir::HirToolBody::Decl { .. },
                    ..
                }))
            )
        {
            continue;
        }
        if !selected_callable(&checked, Some(&identities), symbol, item, selection)? {
            continue;
        }
        if selection.is_some()
            && let Some(method) = id.as_method()
        {
            let subject = method.implementation().subject();
            if !declarations.contains_key(subject) {
                let root = projector.project_type_identity(subject)?;
                declarations.insert(subject.clone(), root);
            }
        }
        let signature = callable_signature(checked.as_ref().into(), item)
            .ok_or(ProjectionError::MissingCallable(symbol))?;
        let (names, declared) = callable_source_header(checked.as_ref().into(), item)?;
        let owner = if let Some(method) = id.as_method() {
            implementations.insert(method.implementation().clone());
            GenericOwner::Method(method.clone())
        } else {
            GenericOwner::Declaration(
                id.as_declaration()
                    .ok_or(ProjectionError::MissingCallable(symbol))?
                    .clone(),
            )
        };
        let projected = projector
            .project_signature(owner, signature, &names, declared)
            .map_err(|source| projector.projection_error(&id, "signature", source))?;
        let analysis = projector.project_analysis(&id, item, projected)?;
        if selection.is_some()
            && let Some(identity) = id.as_declaration()
        {
            declarations.insert(identity.clone(), projected.ty);
        }
        let data = checked
            .symbols
            .get(symbol)
            .ok_or(ProjectionError::MissingSymbol(symbol))?;
        let record = CatalogCallable {
            header: CallableHeaderInfo {
                id: id.clone(),
                signature: projected.ty,
                analysis,
            },
            native: Arc::new(NativeCallableSlot {
                canonical: id.clone(),
                item,
                private_to: (data.visibility == etas_hir::Visibility::Private)
                    .then_some(data.defining_module),
            }),
        };
        if callables.insert(id.clone(), record).is_some() {
            return Err(ProjectionError::Invalid(
                "multiple callable bodies have the same stable declaration identity".into(),
            ));
        }
        callable_bindings.insert(symbol, id);
    }
    let mut agents = BTreeMap::new();
    let mut agent_bindings = HashMap::new();
    let annotation_bindings =
        super::annotations::AnnotationBindings::new(&checked, &identities, origins)?;
    let spec_index = AttachedSpecIndex::new(&checked.types);
    let method_spec_index =
        etas_types::facts::method_specs::AgentMethodSpecIndex::new(&checked.types);
    let method_signatures = checked
        .types
        .agent_methods
        .values()
        .filter_map(|method| callable_bindings.get(&method.symbol).map(|id| (id, method)))
        .collect::<BTreeMap<_, _>>();
    let mut pending_agents = BTreeMap::new();
    for (item, decl) in checked.items.iter() {
        let HirItem::Agent(decl) = decl else { continue };
        if execution && matches!(decl.body, etas_hir::HirAgentBody::Decl { .. }) {
            continue;
        }
        if selection.is_some_and(|selection| !selection.contains(&item)) {
            continue;
        }
        let identity = identities
            .symbol(decl.symbol)
            .ok_or(ProjectionError::MissingDeclaration(decl.symbol))?
            .clone();
        if pending_agents.insert(identity, (item, decl)).is_some() {
            return Err(ProjectionError::Invalid(
                "multiple agents have the same stable nominal identity".into(),
            ));
        }
    }
    for (identity, (item, decl)) in pending_agents {
        let Some(ItemSignature::Agent(signature)) = checked.types.item_signatures.get(&item) else {
            return Err(ProjectionError::MissingCallable(decl.symbol));
        };
        let default_method = match &signature.default_entry {
            Some(entry) => {
                let method = entry
                    .method
                    .ok_or(ProjectionError::MissingCallable(decl.symbol))?;
                if checked
                    .types
                    .agent_methods
                    .get(&method)
                    .is_none_or(|method| {
                        method.agent != item
                            || method.component != signature.component
                            || method.name != "run"
                            || method.callable != entry.callable
                            || method.callable_type != entry.callable_type
                    })
                {
                    return Err(ProjectionError::Invalid(
                        "default entry disagrees with its canonical agent method facts".into(),
                    ));
                }
                Some(method)
            }
            None => None,
        };
        let default_entry = default_method
            .map(|symbol| {
                callable_bindings
                    .get(&symbol)
                    .cloned()
                    .ok_or(ProjectionError::MissingCallable(symbol))
            })
            .transpose()?;
        let mut additional = checked
            .types
            .agent_methods
            .values()
            .filter(|method| method.agent == item && Some(method.symbol) != default_method)
            .filter(|method| !execution || callable_bindings.contains_key(&method.symbol))
            // Public spec witnesses are selected through their spec surface,
            // even when the implementation flow has private lexical visibility.
            .filter(|method| selection.is_none() || callable_bindings.contains_key(&method.symbol))
            .map(|method| {
                callable_bindings
                    .get(&method.symbol)
                    .cloned()
                    .ok_or(ProjectionError::MissingCallable(method.symbol))
            })
            .collect::<Result<Vec<_>, _>>()?;
        additional.sort();
        let data = checked
            .symbols
            .get(decl.symbol)
            .ok_or(ProjectionError::MissingSymbol(decl.symbol))?;
        let specs = projector.attached_specs(
            &spec_index,
            item,
            signature.component,
            &identity,
            default_entry.as_ref(),
        )?;
        let mut method_info = Vec::new();
        for id in default_entry.iter().chain(&additional) {
            let method = method_signatures.get(id).ok_or_else(|| {
                ProjectionError::MissingIdentity("agent method selection signature".into())
            })?;
            let mut specs = Vec::new();
            for binding in method_spec_index.bindings(method.symbol) {
                if checked
                    .types
                    .spec_signatures
                    .get(&binding.spec)
                    .is_none_or(|signature| signature.kind != binding.kind)
                {
                    return Err(ProjectionError::Invalid(
                        "method conformance has missing or inconsistent spec kind".into(),
                    ));
                }
                let definition = identities
                    .symbol(binding.spec)
                    .ok_or(ProjectionError::MissingDeclaration(binding.spec))?
                    .clone();
                let owner = GenericOwner::Method(
                    id.as_method()
                        .ok_or_else(|| {
                            ProjectionError::Invalid(
                                "agent method has no implementation identity".into(),
                            )
                        })?
                        .clone(),
                );
                let arguments = projector.project_scoped_types(&owner, binding.args)?;
                specs.push(etas_code::descriptor::SpecInfo {
                    definition,
                    arguments,
                });
            }
            specs.sort_by(|a, b| (&a.definition, &a.arguments).cmp(&(&b.definition, &b.arguments)));
            specs.dedup();
            method_info.push(etas_code::descriptor::AgentMethodInfo {
                callable: id.clone(),
                inherent: method.inherent,
                is_public: method.private_to.is_none(),
                specs,
            });
        }
        let header = AgentHeaderInfo {
            method_info: Some(method_info),
            identity: identity.clone(),
            component: projector.project_type_declaration(decl.symbol)?,
            default_entry,
            methods: additional,
            tools: super::tools::declared_tools(&checked, &identities, item)?,
            annotations: annotation_bindings.project(item, limits)?,
            specs,
        };
        if selection.is_some() {
            declarations.insert(identity.clone(), header.component);
        }
        if agents
            .insert(
                identity.clone(),
                CatalogAgent {
                    header,
                    private_to: (data.visibility == etas_hir::Visibility::Private)
                        .then_some(data.defining_module),
                    component: signature.component,
                },
            )
            .is_some()
        {
            return Err(ProjectionError::Invalid(
                "multiple agents have the same stable nominal identity".into(),
            ));
        }
        agent_bindings.insert(decl.symbol, identity);
    }
    // Source std callables have a native body in another checked program.
    // Keep their local signature types under the callable's canonical scope so
    // cross-program generic bindings use declaration identity.
    let required_methods = checked.referenced_standard_methods();
    let mut required_callables = checked
        .types
        .library_flow_calls
        .values()
        .map(|call| call.callable.clone())
        .collect::<BTreeSet<_>>();
    for symbol in checked.referenced_standard_symbols() {
        if let Some(binding) = checked.std_registry.body_binding(symbol) {
            required_callables.insert(binding.callable.clone());
        }
    }
    for (callable, signature) in &checked.types.library_callable_signatures {
        if execution && !required_callables.contains(callable) {
            continue;
        }
        let owner = match callable.as_method() {
            Some(method) => GenericOwner::Method(method.clone()),
            None => GenericOwner::Declaration(
                callable
                    .as_declaration()
                    .ok_or_else(|| {
                        ProjectionError::Invalid("std callable has no canonical declaration".into())
                    })?
                    .clone(),
            ),
        };
        projector.project_signature(owner, signature, &vec![None; signature.params.len()], None)?;
    }
    // Imported method binders also need local checked type origins. Their
    // portable header alone cannot relocate session-local generic TypeIds.
    let mut methods = checked.types.external_methods.iter().collect::<Vec<_>>();
    methods.sort_by(|left, right| left.identity.cmp(&right.identity));
    for method in methods {
        if execution && !required_methods.contains(&method.identity) {
            continue;
        }
        projector.project_signature(
            GenericOwner::Method(method.identity.clone()),
            &method.signature,
            &method.parameter_names,
            None,
        )?;
    }
    for action in super::actions::native_signatures(&checked, &identities, limits)? {
        if !action.signature.generic_params.is_empty() {
            let owner = match action.overload {
                Some(signature) => GenericOwner::ActionOverload {
                    effect: action.effect,
                    name: action.name,
                    signature,
                },
                None => GenericOwner::Action {
                    effect: action.effect,
                    name: action.name,
                },
            };
            projector.project_action_signature(owner, action.signature)?;
        }
    }
    for implementation in &checked.types.spec_impls {
        let Some(owner) = implementation
            .implementation
            .and_then(|item| identities.implementation(item))
        else {
            continue;
        };
        let mut types = vec![implementation.self_type];
        if execution && !implementations.contains(owner) {
            continue;
        }
        types.extend_from_slice(&implementation.args);
        projector.project_implementation_contract(owner, &implementation.generic_params, &types)?;
    }
    // Inherent impls own the same canonical generic binders as spec impls.
    // Binding summaries can refer to them even when the method body is pure.
    let mut inherent_contracts = BTreeMap::new();
    let mut inherent_methods = checked
        .types
        .type_impl_methods
        .values()
        .filter(|method| method.inherent)
        .collect::<Vec<_>>();
    inherent_methods.sort_by_key(|method| method.symbol);
    for method in inherent_methods {
        let identity = identities
            .method(method.symbol)
            .ok_or(ProjectionError::MissingCallable(method.symbol))?;
        let owner = identity.implementation();
        if execution && !implementations.contains(owner) {
            continue;
        }
        inherent_contracts.entry(owner.clone()).or_insert(method);
    }
    for (owner, method) in inherent_contracts {
        projector.project_implementation_contract(
            &owner,
            &method.owner_params,
            &[method.self_type],
        )?;
    }
    let projection = projector.finish_native()?;
    let parameter_defaults =
        crate::code::parameter_defaults::collect_units(checked.as_ref().into(), &identities)?;
    let mut catalog = DefinitionCatalog {
        checked,
        data: Arc::new(super::store::DefinitionCatalogData {
            origins: Arc::new(origins.clone()),
            identities,
            graph: projection.graph,
            type_origins: projection.type_origins,
            callables,
            external_callables: BTreeMap::new(),
            external_agents: BTreeMap::new(),
            agents,
            callable_bindings,
            agent_bindings,
            selected_bindings: HashMap::new(),
            parameter_defaults,
        }),
    };
    if selection.is_none() {
        catalog.bind_external_callables(limits, execution)?;
        catalog.bind_external_agents(limits, execution)?;
        catalog.add_selected_views()?;
    }
    Ok((
        catalog,
        declarations
            .into_iter()
            .map(|(definition, ty)| DefinitionTypeBinding { definition, ty })
            .collect(),
    ))
}

pub(crate) fn selected_callable(
    checked: &CheckedProgram,
    identities: Option<&DefinitionIdentityIndex>,
    symbol: etas_hir::SymbolId,
    item: HirItemId,
    selection: Option<&BTreeSet<HirItemId>>,
) -> Result<bool, ProjectionError> {
    let Some(selection) = selection else {
        return Ok(true);
    };
    if let Some(method) = checked.types.type_impl_methods.get(&symbol) {
        let identities = identities.ok_or_else(|| {
            ProjectionError::MissingIdentity(
                "public method requires canonical package origins".into(),
            )
        })?;
        let id = identities
            .method(symbol)
            .ok_or(ProjectionError::MissingCallable(symbol))?;
        let exported = |definition: &etas_code::DefinitionKey| {
            selection.iter().any(|item| {
                checked
                    .items
                    .get(*item)
                    .and_then(HirItem::symbol)
                    .and_then(|symbol| identities.symbol(symbol))
                    == Some(definition)
            })
        };
        // Language scalars have compiler-owned declarations rather than a
        // source type item. Their public extension methods still export, while
        // private aliases of those scalars retain their own visibility.
        let scalar_owner = matches!(
            checked.type_store.get(method.self_type),
            Some(etas_types::Type::Primitive(_))
        ) && identities
            .method_subject(&checked.type_store, method.self_type)
            .is_ok_and(|(declaration, _)| &declaration.identity == id.implementation().subject());
        if !exported(id.implementation().subject()) && !scalar_owner {
            return Ok(false);
        }
        if method.inherent {
            if selection.contains(&item)
                && checked.hir.source_standard_types
                && ((id.name() == etas_std::SOURCE_VALUE_EQUALITY_METHOD
                    && etas_std::source_value_equality_owner(
                        id.implementation().subject().module(),
                        id.implementation().subject().declaration(),
                    ))
                    || etas_std::source_storage_method(
                        id.implementation().subject().module(),
                        id.implementation().subject().declaration(),
                        id.name(),
                    ))
            {
                return Ok(true);
            }
            return Ok(checked
                .symbols
                .get(symbol)
                .is_some_and(|symbol| symbol.visibility == etas_hir::Visibility::Public));
        }
        return Ok(checked
            .types
            .methods
            .applicable(&checked.type_store, method.self_type, &method.name)
            .into_iter()
            .map(|index| checked.types.methods.get(index))
            .any(|entry| {
                entry.public
                    && matches!(entry.target,
                etas_types::method::MethodTarget::Source { symbol: target, .. } if target == symbol)
            }));
    }
    let Some(method) = checked.types.agent_methods.get(&symbol) else {
        return Ok(selection.contains(&item));
    };
    if !selection.contains(&method.agent) {
        return Ok(false);
    }
    let Some(ItemSignature::Agent(signature)) = checked.types.item_signatures.get(&method.agent)
    else {
        return Err(ProjectionError::MissingCallable(symbol));
    };
    Ok(method.private_to.is_none()
        || signature
            .default_entry
            .as_ref()
            .is_some_and(|entry| entry.method == Some(symbol)))
}

pub(crate) fn callable_signature<'a>(
    checked: crate::code::descriptor::DescriptorInput<'a>,
    item: HirItemId,
) -> Option<&'a CallableSignature> {
    match checked.types.item_signatures.get(&item)? {
        ItemSignature::Flow(signature) | ItemSignature::Tool(signature) => Some(signature),
        ItemSignature::Agent(signature) => signature.callable(),
        ItemSignature::TopLevelLet(_) => None,
    }
}

pub(crate) fn callable_source_header(
    checked: crate::code::descriptor::DescriptorInput<'_>,
    item: HirItemId,
) -> Result<(Vec<Option<String>>, Option<etas_types::TypeId>), ProjectionError> {
    let (params, output) = match checked.items.get(item) {
        Some(HirItem::Flow(decl)) => (&decl.params, decl.return_type),
        Some(HirItem::Agent(decl)) => (&decl.params, decl.output_type),
        Some(HirItem::Tool(decl)) => (&decl.params, Some(decl.return_type)),
        _ => {
            return Err(ProjectionError::Invalid(
                "callable body has no source declaration header".into(),
            ));
        }
    };
    let names = params
        .iter()
        .map(|param| {
            let symbol = checked
                .symbols
                .get(*param)
                .ok_or(ProjectionError::MissingSymbol(*param))?;
            Ok((symbol.name != "_").then(|| symbol.name.to_string()))
        })
        .collect::<Result<Vec<_>, ProjectionError>>()?;
    let output = output
        .map(|ty| {
            checked
                .types
                .type_refs
                .get(&ty)
                .copied()
                .ok_or(ProjectionError::MissingTypeReference(ty))
        })
        .transpose()?;
    Ok((names, output))
}
