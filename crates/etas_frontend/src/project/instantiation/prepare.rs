use std::{
    collections::{BTreeSet, HashMap, HashSet, VecDeque},
    sync::{Arc, Weak},
};

use etas_hir::{HirExprId, HirItemId, HirRevision};
use etas_types::{
    CallableGenericParamKind, GenericInstantiationFact, TypeInterner, TypeOutput, TypeStore,
    TypeSubstitutionEngine,
};
use etas_utils::{PipelineExecutionControl, PipelineInterruption, PipelineInterruptionKind};

use super::{NativeGenericArgument, NativeInstantiation, NativeInstantiationPlan, signature};

pub(crate) enum InstantiationError {
    Invalid(String),
    Source {
        span: etas_core::Span,
        reason: String,
    },
    Interrupted(PipelineInterruption),
    Resource {
        owner: HirItemId,
        reason: String,
    },
}

impl InstantiationError {
    fn at_call(self, span: etas_core::Span) -> Self {
        match self {
            Self::Invalid(reason) => Self::Source { span, reason },
            error => error,
        }
    }
}

impl From<etas_types::TypeSubstitutionError> for InstantiationError {
    fn from(error: etas_types::TypeSubstitutionError) -> Self {
        match error {
            etas_types::TypeSubstitutionError::Interrupted(interruption) => {
                Self::Interrupted(interruption)
            }
            etas_types::TypeSubstitutionError::ExpansionDepth(_)
            | etas_types::TypeSubstitutionError::WorkLimit { .. }
            | etas_types::TypeSubstitutionError::RepresentationLimit(_) => {
                Self::Interrupted(PipelineInterruption {
                    kind: PipelineInterruptionKind::ResourceLimit,
                    reason: error.to_string(),
                })
            }
            _ => Self::Invalid(error.to_string()),
        }
    }
}
impl From<String> for InstantiationError {
    fn from(reason: String) -> Self {
        Self::Invalid(reason)
    }
}
impl From<&str> for InstantiationError {
    fn from(reason: &str) -> Self {
        Self::Invalid(reason.into())
    }
}

pub(crate) struct PreparedInstantiations {
    pub store: Arc<TypeStore>,
    pub plan: Arc<NativeInstantiationPlan>,
    pub method_bodies: BTreeSet<HirItemId>,
    pub foreign_methods: Vec<super::witness::ForeignMethodInstantiation>,
    pub foreign_flows: Vec<super::witness::ForeignFlowInstantiation>,
}

/// Transient Types-phase result shared between reachability and direct
/// invocation preparation. The later Effects phase has different targets and
/// Handler inputs, and must always build its own native plan.
pub(crate) struct DirectApplications {
    hir: Weak<etas_hir::HirTreeIndex>,
    facts: Weak<etas_types::TypeFacts>,
    input: Weak<TypeStore>,
    limits: etas_code::descriptor::DescriptorLimits,
    pub store: Option<Arc<TypeStore>>,
}

impl DirectApplications {
    pub fn matches(
        &self,
        hir: &HirRevision,
        types: &TypeOutput,
        limits: etas_code::descriptor::DescriptorLimits,
    ) -> bool {
        self.limits == limits
            && self.hir.ptr_eq(&Arc::downgrade(hir.shared_index()))
            && self.facts.ptr_eq(&Arc::downgrade(&types.facts))
            && self.input.ptr_eq(&Arc::downgrade(&types.store))
    }

    pub fn prepare(
        hir: &HirRevision,
        types: &TypeOutput,
        limits: etas_code::descriptor::DescriptorLimits,
        control: Option<&dyn PipelineExecutionControl>,
        roots: Option<&mut BTreeSet<HirItemId>>,
    ) -> Result<Self, InstantiationError> {
        let targets = super::direct_targets(hir, types)?;
        let mut result = Self {
            hir: Arc::downgrade(hir.shared_index()),
            facts: Arc::downgrade(&types.facts),
            input: Arc::downgrade(&types.store),
            limits,
            store: None,
        };
        // Reachability also consumes witnesses without a direct call site.
        // The following transform only installs stores for direct targets.
        if roots.is_some() || !targets.is_empty() {
            let prepared = prepare_from_targets(
                InvocationInput {
                    hir,
                    types,
                    targets: &targets,
                    limits,
                    control,
                    phase: PreparationPhase::Types,
                    handlers: None,
                },
                &[],
                None,
            )?;
            if let Some(roots) = roots {
                roots.extend(prepared.method_bodies);
            }
            result.store = (!targets.is_empty()).then_some(prepared.store);
        }
        Ok(result)
    }
}

pub(crate) struct PreparationInput<'a> {
    pub hir: &'a HirRevision,
    pub types: &'a TypeOutput,
    pub effects: &'a etas_effects::EffectFacts,
    pub limits: etas_code::descriptor::DescriptorLimits,
    pub control: Option<&'a dyn PipelineExecutionControl>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum PreparationPhase {
    Types,
    Effects,
}

pub(crate) struct InvocationInput<'a> {
    pub hir: &'a HirRevision,
    pub types: &'a TypeOutput,
    pub targets: &'a HashMap<HirExprId, BTreeSet<HirItemId>>,
    pub limits: etas_code::descriptor::DescriptorLimits,
    pub control: Option<&'a dyn PipelineExecutionControl>,
    pub phase: PreparationPhase,
    pub handlers: Option<&'a super::HandlerContexts>,
}

pub(crate) fn prepare(
    input: PreparationInput<'_>,
    seeds: &[NativeInstantiation],
    interner: Option<TypeInterner>,
) -> Result<PreparedInstantiations, InstantiationError> {
    let targets = input
        .effects
        .native_call_targets
        .iter()
        .filter_map(|(site, targets)| {
            let items = targets
                .iter()
                .filter_map(|target| match target {
                    etas_effects::EffectUnit::Item(item) => Some(*item),
                    _ => None,
                })
                .collect::<BTreeSet<_>>();
            (!items.is_empty()).then_some((*site, items))
        })
        .collect();
    let handlers = super::HandlerContexts::new(input.types, input.effects);
    prepare_from_targets(
        InvocationInput {
            hir: input.hir,
            types: input.types,
            targets: &targets,
            limits: input.limits,
            control: input.control,
            phase: PreparationPhase::Effects,
            handlers: Some(&handlers),
        },
        seeds,
        interner,
    )
}

// Stable item IDs are the arena address space, even for a projected SDK.
// Keep one flat list of unique dependencies per column and borrow an owner's
// range for every instantiation. No per-item tree or vector survives the build.
struct Dependencies<T> {
    offsets: Vec<usize>,
    sites: Vec<T>,
}

impl<T: Ord> Dependencies<T> {
    fn build(items: usize, mut rows: Vec<(HirItemId, T)>) -> Self {
        rows.sort_unstable();
        rows.dedup();
        let mut offsets = vec![0usize; items + 1];
        let sites = rows
            .into_iter()
            .map(|(owner, site)| {
                offsets[owner.0 as usize + 1] += 1;
                site
            })
            .collect();
        for i in 1..offsets.len() {
            offsets[i] += offsets[i - 1];
        }
        Self { offsets, sites }
    }
    fn at(&self, item: HirItemId) -> &[T] {
        let id = item.0 as usize;
        &self.sites[self.offsets[id]..self.offsets[id + 1]]
    }

    fn owners(&self) -> impl Iterator<Item = HirItemId> + '_ {
        self.offsets
            .windows(2)
            .enumerate()
            .filter(|(_, range)| range[0] != range[1])
            .map(|(id, _)| HirItemId(id as u32))
    }
}

pub(crate) fn prepare_from_targets(
    input: InvocationInput<'_>,
    seeds: &[NativeInstantiation],
    interner: Option<TypeInterner>,
) -> Result<PreparedInstantiations, InstantiationError> {
    let InvocationInput {
        hir,
        types,
        targets,
        limits,
        control,
        phase,
        handlers,
    } = input;
    let empty_handlers = super::HandlerContexts::default();
    let handlers = handlers.unwrap_or(&empty_handlers);
    let equality = super::value_equality::ValueEqualityApplications::new(&types.facts);
    let provider_map = (phase == PreparationPhase::Effects && hir.source_standard_types)
        .then(|| types.facts.model_step_provider_map(&types.store))
        .flatten();
    if types.facts.generic_instantiations.is_empty()
        && types.facts.checked_method_calls.is_empty()
        && types.facts.bound_method_values.is_empty()
        && types.facts.existential_packs.is_empty()
        && seeds.is_empty()
        && equality.is_empty()
        && provider_map.is_none()
    {
        return Ok(PreparedInstantiations {
            store: types.store.clone(),
            plan: Arc::default(),
            method_bodies: BTreeSet::new(),
            foreign_methods: Vec::new(),
            foreign_flows: Vec::new(),
        });
    }
    let index = hir.index();
    let mut calls = Vec::new();
    for call in types
        .facts
        .generic_instantiations
        .keys()
        .chain(types.facts.checked_method_calls.keys())
        .chain(types.facts.bound_method_values.keys())
        .chain(types.facts.existential_packs.keys())
    {
        if hir.program().is_expr_optimized_out(*call) {
            continue;
        }
        if targets.get(call).is_none_or(BTreeSet::is_empty)
            && types.facts.selected_method(*call).is_none()
            && !types.facts.existential_packs.contains_key(call)
            && super::targets::external_signature(hir, types, *call).is_none()
        {
            continue;
        }
        let owner = index
            .expr_item
            .get(call)
            .ok_or("generic invocation has no checked owner".to_owned())?;
        calls.push((*owner, *call));
    }
    if calls.is_empty() && seeds.is_empty() && equality.is_empty() && provider_map.is_none() {
        return Ok(PreparedInstantiations {
            store: types.store.clone(),
            plan: Arc::default(),
            method_bodies: BTreeSet::new(),
            foreign_methods: Vec::new(),
            foreign_flows: Vec::new(),
        });
    }
    let calls = Dependencies::build(hir.items.len(), calls);
    let mut roots =
        Vec::with_capacity(types.facts.expr_types.len() + types.facts.std_intrinsic_calls.len());
    for (expr, ty) in &types.facts.expr_types {
        if hir.program().is_expr_optimized_out(*expr) {
            continue;
        }
        let owner = index
            .expr_item
            .get(expr)
            .ok_or("checked expression type has no body owner".to_owned())?;
        roots.push((*owner, (*expr, *ty)));
    }
    for (expr, method) in &types.facts.std_intrinsic_calls {
        if hir.program().is_expr_optimized_out(*expr) {
            continue;
        }
        let owner = index
            .expr_item
            .get(expr)
            .ok_or("checked intrinsic has no body owner".to_owned())?;
        roots.push((*owner, (*expr, method.callable_type)));
    }
    let roots = Dependencies::build(hir.items.len(), roots);
    let root_owners = calls
        .owners()
        .chain(roots.owners().filter(|_| !equality.is_empty()))
        .collect::<BTreeSet<_>>();
    let mut pending = root_owners
        .iter()
        .filter(|owner| {
            signature(&types.facts, **owner)
                .is_none_or(|signature| signature.generic_params.is_empty())
                && super::owner_parameters(hir, &types.facts, **owner).is_empty()
        })
        .map(|owner| NativeInstantiation {
            owner: *owner,
            arguments: vec![],
            owner_bindings: vec![],
        })
        .collect::<VecDeque<_>>();
    pending.extend(seeds.iter().cloned());
    let mut seen = HashSet::new();
    let mut plan = NativeInstantiationPlan::default();
    let witnesses = super::witness::WitnessResolver::new(types);
    let mut method_bodies = BTreeSet::new();
    let mut foreign_methods = Vec::new();
    let mut foreign_seen = HashSet::new();
    let mut foreign_flows = Vec::new();
    let mut flows_seen = HashSet::new();
    let mut interner = interner.unwrap_or_else(|| TypeInterner::from_checked_store(&types.store));
    let mut materialized = Vec::new();
    if let Some(map) = provider_map {
        let nodes = etas_types::storage_layout::materialize_storage_shapes(
            &mut interner,
            &types.facts,
            map,
            limits.max_nodes,
        )
        .map_err(|error| InstantiationError::Invalid(error.to_string()))?;
        if let etas_types::storage_layout::StorageKind::Collection { restore, .. } = &nodes[0].kind
        {
            match &restore.target {
                etas_types::method::MethodTarget::Source { callable, .. } => {
                    method_bodies.insert(*callable);
                    pending.push_back(NativeInstantiation {
                        owner: *callable,
                        arguments: vec![],
                        owner_bindings: restore.owner_bindings.clone(),
                    });
                }
                etas_types::method::MethodTarget::External { identity } => {
                    let application = super::ForeignMethodInstantiation {
                        identity: identity.clone(),
                        arguments: vec![],
                        owner_bindings: restore.owner_bindings.clone(),
                    };
                    foreign_seen.insert(application.clone());
                    foreign_methods.push(application);
                }
                _ => return Err("model provider data requires a checked Etas Map builder".into()),
            }
        }
        materialized.extend(nodes.into_iter().map(|node| node.ty));
    }
    let mut representations =
        etas_types::ty::TypeRepresentationMaterializer::with_checked_enum_layouts(
            interner.store(),
            &types.facts.enum_layouts,
        )?;
    while let Some(instance) = pending.pop_front() {
        if let Some(control) = control {
            control
                .checkpoint()
                .map_err(InstantiationError::Interrupted)?;
        }
        if !seen.insert(instance.clone()) {
            continue;
        }
        if seen.len() > limits.max_nodes {
            return Err(InstantiationError::Resource {
                owner: instance.owner,
                reason: format!(
                    "native invocation graph exceeds {} instances",
                    limits.max_nodes
                ),
            });
        }
        // No substitution from the previous instance can still borrow a
        // type here. Keep the same slots and checked interning index.
        interner.trim_sdk_pages();
        let owner = instance.owner;
        (|| -> Result<(), InstantiationError> {
            let template = signature(&types.facts, instance.owner);
            let owners = super::owner_parameters(hir, &types.facts, instance.owner);
            let (type_bindings, row_bindings) = instance.bindings(template, owners)?;
            let parameters = instance.type_parameters(template);
            let mut substitution =
                TypeSubstitutionEngine::materializing(&mut interner, &type_bindings, None)
                    .with_type_parameters(&parameters)
                    .with_effect_arguments(&row_bindings)
                    .with_expansion_depth(limits.max_expansion_depth)
                    .with_execution_control(control);
            let mut callable_type = None;
            if let Some(signature) = template {
                let params = signature
                    .params
                    .iter()
                    .map(|ty| substitution.substitute(*ty))
                    .collect::<Result<Vec<_>, _>>()
                    .map_err(InstantiationError::from)?;
                let output = substitution
                    .substitute(signature.output)
                    .map_err(InstantiationError::from)?;
                let effects = signature
                    .effects
                    .clone()
                    .map(|row| substitution.substitute_effect_row(row))
                    .transpose()
                    .map_err(InstantiationError::from)?;
                materialized.extend(params.iter().copied());
                materialized.push(output);
                callable_type = Some(etas_types::FlowType {
                    input: params,
                    output,
                    effects,
                });
                for row in signature.effects.iter().chain(&signature.requested_actions) {
                    let row = substitution
                        .substitute_effect_row(row.clone())
                        .map_err(InstantiationError::from)?;
                    materialized.extend(
                        row.effects
                            .into_iter()
                            .flat_map(|effect| effect.args)
                            .filter_map(|arg| match arg {
                                etas_types::EffectArgRef::Type(ty) => Some(ty),
                                _ => None,
                            }),
                    );
                }
            }
            let mut request_outputs = Vec::new();
            for (site, ty) in roots.at(instance.owner) {
                let output = substitution.substitute(*ty)?;
                materialized.push(output);
                if matches!(hir.exprs.get(*site), Some(etas_hir::HirExpr::Perform { .. })) {
                    request_outputs.push(output);
                }
            }
            drop(substitution);
            // Storage derivation is demanded by a reached runtime mechanism,
            // never merely by mentioning a collection type. Prepare its exact
            // logical view types and checked Etas adapter applications here.
            if let Some(etas_hir::HirItem::Flow(flow)) = hir.items.get(instance.owner)
                && matches!(flow.body, etas_hir::HirFlowBody::Runtime { role: etas_std::StdExecutionRole::CaptureStorage | etas_std::StdExecutionRole::RestoreStorage | etas_std::StdExecutionRole::StorageSchema, .. })
            {
                let signature = template.ok_or("storage mechanism has no checked signature")?;
                let subject = TypeSubstitutionEngine::materializing(&mut interner, &type_bindings, None)
                    .with_type_parameters(&parameters).substitute(signature.generic_params[0].subject)?;
                let names = HashMap::new();
                let closed = TypeSubstitutionEngine::existing(interner.store(), &names).validate_closed_argument(subject);
                match closed {
                    Err(etas_types::TypeSubstitutionError::UnresolvedType(_) | etas_types::TypeSubstitutionError::OpenEffectRow(_)) => {},
                    result => {
                        result?;
                        let nodes = etas_types::storage_layout::materialize_storage_shapes(&mut interner, &types.facts, subject, limits.max_nodes)
                            .map_err(|error| InstantiationError::Invalid(error.to_string()))?;
                        for node in nodes {
                            materialized.push(node.ty);
                            if let etas_types::storage_layout::StorageKind::Collection { capture, restore, .. } = node.kind {
                                for call in [capture, restore] {
                                    match call.target {
                                        etas_types::method::MethodTarget::Source { callable, .. } => {
                                            method_bodies.insert(callable);
                                            pending.push_back(NativeInstantiation { owner: callable, arguments: vec![], owner_bindings: call.owner_bindings });
                                        },
                                        etas_types::method::MethodTarget::External { identity } => {
                                            let application = super::ForeignMethodInstantiation { identity, arguments: vec![], owner_bindings: call.owner_bindings };
                                            if foreign_seen.insert(application.clone()) { foreign_methods.push(application); }
                                        },
                                        _ => return Err("storage adapters require checked Etas bodies".into()),
                                    }
                                }
                            }
                        }
                    }
                }
            }
            for (site, ty) in roots.at(instance.owner) {
                for context in handlers.at(hir, *site, limits.max_nodes)? {
                    if context.types.is_empty() && context.rows.is_empty() {
                        continue;
                    }
                    let (parameters, rows) = context.apply(
                        &mut interner, &type_bindings, &parameters, &row_bindings,
                        limits.max_expansion_depth, control,
                    )?;
                    let mut substitution = TypeSubstitutionEngine::materializing(&mut interner, &type_bindings, None)
                        .with_type_parameters(&parameters)
                        .with_effect_arguments(&rows)
                        .with_expansion_depth(limits.max_expansion_depth)
                        .with_execution_control(control);
                    let output = substitution.substitute(*ty)?;
                    materialized.push(output);
                    if matches!(hir.exprs.get(*site), Some(etas_hir::HirExpr::Perform { .. })) {
                        request_outputs.push(output);
                    }
                }
            }
            for call in calls.at(instance.owner) {
                for context in handlers.at(hir, *call, limits.max_nodes)? {
                    let (parameters, rows) = context.apply(
                        &mut interner, &type_bindings, &parameters, &row_bindings,
                        limits.max_expansion_depth, control,
                    )?;
                    let mut substitution = TypeSubstitutionEngine::materializing(&mut interner, &type_bindings, None)
                        .with_type_parameters(&parameters)
                        .with_effect_arguments(&rows)
                        .with_expansion_depth(limits.max_expansion_depth)
                        .with_execution_control(control);
                    if let Some(signature) = super::targets::external_signature(hir, types, *call)
                        && let Some(fact) = types.facts.generic_instantiations.get(call)
                    {
                        let dictionary = witnesses.bound_bodies(signature, fact, &mut substitution).map_err(|error| error.at_call(hir.exprs[*call].span(&hir.blocks)))?;
                        method_bodies.extend(dictionary.bodies);
                        pending.extend(dictionary.applications);
                        if fact.deferred_effect_row_obligations.is_empty()
                            && let Some(symbol) = super::targets::external_symbol(hir, *call)
                        {
                            let application = super::witness::ForeignFlowInstantiation {
                                symbol,
                                site: *call,
                                arguments: bind_call(&mut substitution, signature, fact, &[])?,
                            };
                            if flows_seen.insert(application.clone()) {
                                foreign_flows.push(application);
                            }
                        }
                    }
                    if let Some(method) = types.facts.selected_method(*call)
                        && let etas_types::method::MethodTarget::External { identity } = &method.target
                    {
                        // Imported type-owned methods receive witness dictionaries
                        // for both impl binders and their own generic parameters.
                        // These source bodies must be checked before SDK linkage.
                        let (dictionary, owners) = witnesses.method_bound_bodies(method, &mut substitution).map_err(|error| error.at_call(hir.exprs[*call].span(&hir.blocks)))?;
                        method_bodies.extend(dictionary.bodies);
                        pending.extend(dictionary.applications);
                        if !method
                            .instantiation
                            .deferred_effect_row_obligations
                            .is_empty()
                        {
                            continue;
                        }
                        let owner_bindings = method
                            .owner_bindings
                            .iter()
                            .map(|(parameter, argument)| {
                                Ok((*parameter, substitution.substitute(*argument)?))
                            })
                            .collect::<Result<Vec<_>, etas_types::TypeSubstitutionError>>()?;
                        let application = super::witness::ForeignMethodInstantiation {
                            identity: identity.clone(),
                            arguments: bind_call(
                                &mut substitution,
                                &method.signature,
                                &method.instantiation,
                                owners,
                            )?,
                            owner_bindings,
                        };
                        if foreign_seen.insert(application.clone()) {
                            foreign_methods.push(application);
                        }
                        continue;
                    }
                    if let Some(method) = types.facts.selected_method(*call)
                        && matches!(
                            method.target,
                            etas_types::method::MethodTarget::BoundSpec { .. }
                        )
                    {
                        if let Some(application) =
                            witnesses.method_application(method, &mut substitution)
                                .map_err(|error| error.at_call(hir.exprs[*call].span(&hir.blocks)))?
                        {
                            match application {
                                super::witness::MethodApplication::Native { body, instance } => {
                                    method_bodies.insert(body);
                                    match instance {
                                        Some(instance) => pending.push_back(instance),
                                        None if phase == PreparationPhase::Types => {}
                                        None => return Err(
                                            "native invocation has unmaterialized deferred effect rows"
                                                .into(),
                                        ),
                                    }
                                }
                                super::witness::MethodApplication::Foreign(Some(instance)) => {
                                    if foreign_seen.insert(instance.clone()) {
                                        foreign_methods.push(instance);
                                    }
                                }
                                super::witness::MethodApplication::Foreign(None)
                                    if phase == PreparationPhase::Types => {}
                                super::witness::MethodApplication::Foreign(None) => {
                                    return Err(
                                        "foreign invocation has unmaterialized deferred effect rows"
                                            .into(),
                                    );
                                }
                            }
                            continue;
                        }
                    }
                    if let Some(pack) = types.facts.existential_packs.get(call) {
                        let pack = witnesses.pack_bodies(pack, &mut substitution).map_err(|error| error.at_call(hir.exprs[*call].span(&hir.blocks)))?;
                        method_bodies.extend(pack.bodies);
                        pending.extend(pack.applications);
                    }
                    let fact = match types.facts.selected_method(*call) {
                        Some(method) => &method.instantiation,
                        None => match types.facts.generic_instantiations.get(call) {
                            Some(fact) => fact,
                            None => continue,
                        },
                    };
                    if !fact.deferred_effect_row_obligations.is_empty()
                        && phase == PreparationPhase::Types
                    {
                        continue;
                    }
                    for item in targets.get(call).into_iter().flatten() {
                        let target_signature = signature(&types.facts, *item)
                            .ok_or("native generic target has no checked signature".to_owned())?;
                        let method_fact =
                            match types.facts.selected_method(*call).map(|fact| &fact.target) {
                                Some(etas_types::method::MethodTarget::BoundSpec {
                                    member, ..
                                }) => Some(witnesses.instantiation(member, target_signature, fact)?),
                                _ => None,
                            };
                        let arguments = bind_call(
                            &mut substitution,
                            target_signature,
                            method_fact.as_ref().unwrap_or(fact),
                            super::owner_parameters(hir, &types.facts, *item),
                        )?;
                        pending.push_back(NativeInstantiation {
                            owner: *item,
                            arguments,
                            owner_bindings: types
                                .facts
                                .selected_method(*call)
                                .into_iter()
                                .flat_map(|fact| &fact.owner_bindings)
                                .map(|(parameter, argument)| {
                                    Ok((*parameter, substitution.substitute(*argument)?))
                                })
                                .collect::<Result<_, etas_types::TypeSubstitutionError>>()?,
                        });
                        if types.facts.selected_method(*call).is_some() {
                            method_bodies.insert(*item);
                        }
                    }
                }
            }
            for argument in &instance.arguments {
                match argument {
                    NativeGenericArgument::Type(ty) => materialized.push(*ty),
                    NativeGenericArgument::EffectRow(row) => materialized.extend(
                        row.effects
                            .iter()
                            .flat_map(|effect| &effect.args)
                            .filter_map(|arg| match arg {
                                etas_types::EffectArgRef::Type(ty) => Some(*ty),
                                _ => None,
                            }),
                    ),
                }
            }
            if !instance.arguments.is_empty() || !instance.owner_bindings.is_empty() {
                plan.push(instance);
            }
            if let Some(callable) = callable_type {
                materialized.push(interner.intern(etas_types::Type::Function(callable)));
            }
            // A source request can bind a continuation even when its enclosing
            // Handler has no available request summary. Prepare the selected
            // source carrier from each instantiated action result, alongside
            // the payload ABI, before execution needs a read-only lookup.
            if hir.source_standard_types
                && let Some(owner) = types.facts.known_std_types.execution.continuation
            {
                request_outputs.sort_unstable();
                request_outputs.dedup();
                for output in request_outputs {
                    materialized.push(interner.intern(etas_types::Type::Applied {
                        constructor: etas_types::TypeConstructorId(owner.0),
                        args: vec![output],
                    }));
                }
            }
            let names = HashMap::new();
            let mut validation = TypeSubstitutionEngine::existing(interner.store(), &names)
                .with_expansion_depth(limits.max_expansion_depth)
                .with_execution_control(control);
            for ty in &materialized {
                validation
                    .substitute(*ty)
                    .map_err(InstantiationError::from)?;
            }
            let mut represented = Vec::new();
            representations
                .materialize_observed(
                    &mut interner,
                    std::mem::take(&mut materialized),
                    |ty| represented.push(ty),
                )
                .map_err(InstantiationError::from)?;
            for application in equality.collect(interner.store(), represented)? {
                match application {
                    super::value_equality::ValueEqualityApplication::Native(instance) => {
                        method_bodies.insert(instance.owner);
                        pending.push_back(instance);
                    }
                    super::value_equality::ValueEqualityApplication::Foreign(application) => {
                        if foreign_seen.insert(application.clone()) {
                            foreign_methods.push(application);
                        }
                    }
                }
            }
            Ok(())
        })()
        .map_err(|error| match error {
            InstantiationError::Interrupted(interruption)
                if interruption.kind == PipelineInterruptionKind::ResourceLimit =>
            {
                InstantiationError::Resource {
                    owner,
                    reason: interruption.reason,
                }
            }
            other => other,
        })?;
    }
    interner.trim_sdk_pages();
    // Preserve the checked arena and its requirement proofs if preparation
    // only interned existing layouts. Identity includes nominal and binder keys.
    let store = if types.store.len() == interner.store().len()
        && types.store.is_checked_prefix_of(interner.store())
    {
        types.store.clone()
    } else {
        Arc::new(interner.into_store())
    };
    Ok(PreparedInstantiations {
        store,
        plan: Arc::new(plan),
        method_bodies,
        foreign_methods,
        foreign_flows,
    })
}

pub(super) fn bind_call(
    substitution: &mut TypeSubstitutionEngine<'_>,
    target: &etas_types::CallableSignature,
    fact: &GenericInstantiationFact,
    owners: &[etas_types::CallableGenericParam],
) -> Result<Vec<NativeGenericArgument>, InstantiationError> {
    if !fact.deferred_effect_row_obligations.is_empty() {
        return Err("native invocation has unmaterialized deferred effect rows".into());
    }
    let types = fact
        .type_bindings
        .iter()
        .cloned()
        .collect::<HashMap<_, _>>();
    let rows = fact
        .effect_row_bindings
        .iter()
        .cloned()
        .collect::<HashMap<_, _>>();
    let parameters = super::invocation_parameters(&target.generic_params, owners);
    if parameters.clone().count() != types.len() + rows.len() {
        return Err("native invocation has an inconsistent generic argument count".into());
    }
    parameters
        .map(|param| match param.kind {
            CallableGenericParamKind::Type => {
                let ty = types
                    .get(&param.name)
                    .ok_or_else(|| format!(
                        "native invocation has no checked type binding for `{}`; checked parameters: {:?}",
                        param.name,
                        fact.type_bindings.iter().map(|(name, _)| name).collect::<Vec<_>>()
                    ))?;
                substitution
                    .substitute(*ty)
                    .map(NativeGenericArgument::Type)
                    .map_err(InstantiationError::from)
            }
            CallableGenericParamKind::Effect => {
                let row = rows
                    .get(&param.name)
                    .ok_or("native invocation has no solved effect-row binding")?;
                substitution
                    .substitute_effect_row(row.clone())
                    .map(NativeGenericArgument::EffectRow)
                    .map_err(InstantiationError::from)
            }
        })
        .collect()
}
