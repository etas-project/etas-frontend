use std::{
    cell::{Cell, RefCell},
    collections::{HashMap, HashSet},
};

mod rows;
use rows::EffectRowSubstitution;

use crate::solver::Substitution;

use super::{
    EffectArgRef, EffectRowRef, FieldType, FlowType, HandlerProducedEffects, HandlerType,
    RecordType, ResourceHandleType, Type, TypeId, TypeInterner, TypeStore,
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TypeSubstitutionError {
    InvalidApplication(TypeId),
    MissingType(TypeId),
    MissingTypeIdentity(TypeId),
    MissingEnumLayout(TypeId),
    MissingEffectIdentity(String),
    MissingSpecIdentity(crate::CheckedSpecRef),
    UnresolvedParameter(TypeId),
    OpenEffectRow(String),
    CyclicType(TypeId),
    CyclicEffectRow(String),
    UnmaterializedType(Type),
    UnresolvedType(TypeId),
    RepresentationLimit(usize),
    ExpansionDepth(usize),
    WorkLimit {
        resource: &'static str,
        limit: usize,
    },
    Interrupted(etas_utils::PipelineInterruption),
}

impl std::fmt::Display for TypeSubstitutionError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::WorkLimit { resource, limit } => {
                write!(f, "type substitution exceeds {resource} limit {limit}")
            }
            Self::Interrupted(interruption) => {
                write!(f, "type substitution interrupted: {}", interruption.reason)
            }
            Self::ExpansionDepth(limit) => {
                write!(f, "type substitution exceeds expansion depth {limit}")
            }
            Self::InvalidApplication(ty) => write!(
                f,
                "generic application has inconsistent constructor arguments at {ty:?}"
            ),
            Self::RepresentationLimit(limit) => {
                write!(f, "nominal representation expansion exceeds {limit} types")
            }
            Self::MissingType(ty) => write!(f, "type store is missing {ty:?}"),
            Self::MissingTypeIdentity(ty) => {
                write!(f, "type has no checked relocation identity: {ty:?}")
            }
            Self::MissingEnumLayout(ty) => {
                write!(f, "enum has no checked payload layout: {ty:?}")
            }
            Self::MissingEffectIdentity(name) => {
                write!(f, "effect has no checked relocation identity: {name}")
            }
            Self::MissingSpecIdentity(spec) => {
                write!(f, "spec has no checked relocation identity: {spec:?}")
            }
            Self::UnresolvedParameter(ty) => {
                write!(f, "unresolved generic value type at {ty:?}")
            }
            Self::OpenEffectRow(name) => {
                write!(
                    f,
                    "type application requires a closed effect row, found `{name}`"
                )
            }
            Self::CyclicType(ty) => write!(f, "type graph contains a cycle at {ty:?}"),
            Self::CyclicEffectRow(name) => {
                write!(f, "effect-row substitution contains a cycle at `{name}`")
            }
            Self::UnmaterializedType(ty) => {
                write!(f, "specialized type was not materialized: {ty:?}")
            }
            Self::UnresolvedType(ty) => {
                write!(
                    f,
                    "closed type application contains an unresolved type: {ty:?}"
                )
            }
        }
    }
}

impl std::error::Error for TypeSubstitutionError {}

/// A shared budget for all substitutions in one compiler operation.
pub struct TypeSubstitutionBudget<'a> {
    max_nodes: usize,
    max_edges: usize,
    nodes: Cell<usize>,
    edges: Cell<usize>,
    control: Option<&'a dyn etas_utils::PipelineExecutionControl>,
}

impl<'a> TypeSubstitutionBudget<'a> {
    pub fn new(
        max_nodes: usize,
        max_edges: usize,
        control: Option<&'a dyn etas_utils::PipelineExecutionControl>,
    ) -> Self {
        Self {
            max_nodes,
            max_edges,
            nodes: Cell::new(0),
            edges: Cell::new(0),
            control,
        }
    }

    fn checkpoint(&self) -> Result<(), TypeSubstitutionError> {
        if let Some(control) = self.control {
            control
                .checkpoint()
                .map_err(TypeSubstitutionError::Interrupted)?;
        }
        Ok(())
    }

    fn charge(
        &self,
        resource: &'static str,
        count: &Cell<usize>,
        amount: usize,
        limit: usize,
    ) -> Result<(), TypeSubstitutionError> {
        self.checkpoint()?;
        let next = count
            .get()
            .checked_add(amount)
            .ok_or(TypeSubstitutionError::WorkLimit { resource, limit })?;
        if next > limit {
            return Err(TypeSubstitutionError::WorkLimit { resource, limit });
        }
        count.set(next);
        Ok(())
    }

    pub(super) fn node(&self) -> Result<(), TypeSubstitutionError> {
        self.charge("nodes", &self.nodes, 1, self.max_nodes)
    }
    pub(super) fn edges(&self, amount: usize) -> Result<(), TypeSubstitutionError> {
        self.charge("edges", &self.edges, amount, self.max_edges)
    }

    pub fn charge_node(&self) -> Result<(), TypeSubstitutionError> {
        self.node()
    }

    pub fn charge_edges(&self, amount: usize) -> Result<(), TypeSubstitutionError> {
        self.edges(amount)
    }
}

enum SubstitutionTarget<'a> {
    Materialize(&'a mut TypeInterner),
    Existing(&'a TypeStore),
    Relocate(TypeRelocationInput<'a>),
    RelocateMaterialize(TypeRelocationMaterializationInput<'a>),
}

/// Immutable native type correspondence supplied by a checked program bridge.
/// Matching value shape or display names cannot populate declaration_types.
pub struct TypeRelocationInput<'a> {
    pub source: &'a TypeStore,
    pub target: &'a TypeStore,
    pub declaration_types: &'a HashMap<TypeId, TypeId>,
    pub target_types: &'a super::TypeLookupIndex,
    pub effect_names: &'a HashMap<String, String>,
}

pub struct TypeRelocationMaterializationInput<'a> {
    pub source: &'a TypeStore,
    pub target: &'a mut TypeInterner,
    pub declaration_types: &'a HashMap<TypeId, TypeId>,
    pub effect_names: &'a HashMap<String, String>,
}

pub fn canonical_parameters_for_application(
    store: &TypeStore,
    constructor: TypeId,
    arguments: &[TypeId],
) -> Result<HashMap<super::CanonicalTypeParameterIdentity, TypeId>, TypeSubstitutionError> {
    let Some(owner) = store.nominal_identity(constructor) else {
        return Ok(HashMap::new());
    };
    arguments
        .iter()
        .copied()
        .enumerate()
        .map(|(index, ty)| {
            let index = u32::try_from(index)
                .map_err(|_| TypeSubstitutionError::InvalidApplication(constructor))?;
            let identity = super::CanonicalTypeParameterIdentity::new(owner.clone(), index)
                .map_err(|_| TypeSubstitutionError::InvalidApplication(constructor))?;
            Ok((identity, ty))
        })
        .collect()
}

pub struct TypeSubstitutionEngine<'a> {
    target: SubstitutionTarget<'a>,
    existing_lookup: Option<&'a super::TypeLookupIndex>,
    relocation_overrides: Option<&'a HashMap<TypeId, TypeId>>,
    named: Option<&'a HashMap<String, TypeId>>,
    parameters: Option<&'a HashMap<etas_hir::SymbolId, TypeId>>,
    canonical_parameters: Option<&'a HashMap<super::CanonicalTypeParameterIdentity, TypeId>>,
    variables: Option<&'a Substitution>,
    type_parameters: Option<&'a HashMap<TypeId, TypeId>>,
    spec_identities: Option<&'a HashMap<crate::CheckedSpecRef, crate::CheckedSpecRef>>,
    effect_rows: Option<EffectRowSubstitution<'a>>,
    relocated_effect_parameters: Option<&'a HashMap<String, String>>,
    closed_named_types: Option<&'a (dyn Fn(TypeId) -> bool + Sync)>,
    type_requests: Option<&'a RefCell<Vec<Type>>>,
    active: HashSet<TypeId>,
    memo: HashMap<TypeId, TypeId>,
    memo_depths: HashMap<TypeId, usize>,
    expansion_depth: Option<usize>,
    budget: Option<&'a TypeSubstitutionBudget<'a>>,
    control: Option<&'a dyn etas_utils::PipelineExecutionControl>,
}

impl<'a> TypeSubstitutionEngine<'a> {
    pub fn input_store(&self) -> &TypeStore {
        match &self.target {
            SubstitutionTarget::Materialize(interner) => interner.store(),
            SubstitutionTarget::Existing(store) => store,
            SubstitutionTarget::Relocate(input) => input.source,
            SubstitutionTarget::RelocateMaterialize(input) => input.source,
        }
    }

    /// Whether this engine leaves identities in the existing type universe
    /// unchanged. Relocation and materialization are never identity mappings.
    pub fn is_identity_mapping(&self) -> bool {
        matches!(self.target, SubstitutionTarget::Existing(_))
            && self.named.is_none_or(HashMap::is_empty)
            && self.parameters.is_none_or(HashMap::is_empty)
            && self.type_parameters.is_none_or(HashMap::is_empty)
            && self.spec_identities.is_none_or(HashMap::is_empty)
            && self.canonical_parameters.is_none_or(HashMap::is_empty)
            && self.variables.is_none_or(Substitution::is_empty)
            && self.effect_rows.as_ref().is_none_or(|rows| match rows {
                EffectRowSubstitution::Arguments(values)
                | EffectRowSubstitution::Equations(values) => values.is_empty(),
            })
    }

    pub fn materializing(
        interner: &'a mut TypeInterner,
        named: &'a HashMap<String, TypeId>,
        variables: Option<&'a Substitution>,
    ) -> Self {
        Self {
            target: SubstitutionTarget::Materialize(interner),
            existing_lookup: None,
            relocation_overrides: None,
            named: Some(named),
            parameters: None,
            canonical_parameters: None,
            variables,
            type_parameters: None,
            spec_identities: None,
            effect_rows: None,
            relocated_effect_parameters: None,
            closed_named_types: None,
            type_requests: None,
            active: HashSet::new(),
            memo: HashMap::new(),
            memo_depths: HashMap::new(),
            expansion_depth: None,
            budget: None,
            control: None,
        }
    }

    pub fn existing(store: &'a TypeStore, named: &'a HashMap<String, TypeId>) -> Self {
        Self {
            target: SubstitutionTarget::Existing(store),
            existing_lookup: None,
            relocation_overrides: None,
            named: Some(named),
            parameters: None,
            canonical_parameters: None,
            variables: None,
            type_parameters: None,
            spec_identities: None,
            effect_rows: None,
            relocated_effect_parameters: None,
            closed_named_types: None,
            type_requests: None,
            active: HashSet::new(),
            memo: HashMap::new(),
            memo_depths: HashMap::new(),
            expansion_depth: None,
            budget: None,
            control: None,
        }
    }

    /// Read already-materialized types using an index built for this store.
    pub fn existing_indexed(
        store: &'a TypeStore,
        lookup: &'a super::TypeLookupIndex,
        named: &'a HashMap<String, TypeId>,
    ) -> Self {
        let mut engine = Self::existing(store, named);
        engine.existing_lookup = Some(lookup);
        engine
    }

    pub fn existing_with_variables(
        store: &'a TypeStore,
        named: &'a HashMap<String, TypeId>,
        variables: &'a Substitution,
    ) -> Self {
        Self {
            variables: Some(variables),
            ..Self::existing(store, named)
        }
    }

    /// Collect missing specializations while querying an immutable type graph.
    /// The compilation owner materializes the batch before publishing proofs.
    pub fn with_type_requests(mut self, requests: &'a RefCell<Vec<Type>>) -> Self {
        self.type_requests = Some(requests);
        self
    }

    pub fn with_expansion_depth(mut self, limit: usize) -> Self {
        self.expansion_depth = Some(limit);
        self.memo.clear();
        self.memo_depths.clear();
        self
    }

    pub fn with_budget(mut self, budget: &'a TypeSubstitutionBudget<'a>) -> Self {
        self.budget = Some(budget);
        self
    }

    pub fn with_type_parameters(mut self, parameters: &'a HashMap<TypeId, TypeId>) -> Self {
        self.type_parameters = Some(parameters);
        self.memo.clear();
        self.memo_depths.clear();
        self
    }

    pub fn with_spec_identities(
        mut self,
        identities: &'a HashMap<crate::CheckedSpecRef, crate::CheckedSpecRef>,
    ) -> Self {
        self.spec_identities = Some(identities);
        self.memo.clear();
        self.memo_depths.clear();
        self
    }

    pub fn with_execution_control(
        mut self,
        control: Option<&'a dyn etas_utils::PipelineExecutionControl>,
    ) -> Self {
        self.control = control;
        self
    }

    fn checkpoint(&self) -> Result<(), TypeSubstitutionError> {
        if let Some(control) = self.control {
            control
                .checkpoint()
                .map_err(TypeSubstitutionError::Interrupted)?;
        }
        if let Some(budget) = self.budget {
            budget.checkpoint()?;
        }
        Ok(())
    }

    /// Runtime value contracts require closed arguments even when no payload
    /// element is present. Native named atoms are admitted by checked identity.
    pub fn require_closed_parameters(
        mut self,
        named_types: &'a (dyn Fn(TypeId) -> bool + Sync),
    ) -> Self {
        self.closed_named_types = Some(named_types);
        self.memo.clear();
        self.memo_depths.clear();
        self
    }

    pub fn relocating(input: TypeRelocationInput<'a>) -> Self {
        Self {
            target: SubstitutionTarget::Relocate(input),
            existing_lookup: None,
            relocation_overrides: None,
            named: None,
            parameters: None,
            canonical_parameters: None,
            variables: None,
            type_parameters: None,
            spec_identities: None,
            effect_rows: None,
            relocated_effect_parameters: None,
            closed_named_types: None,
            type_requests: None,
            active: HashSet::new(),
            memo: HashMap::new(),
            memo_depths: HashMap::new(),
            expansion_depth: None,
            budget: None,
            control: None,
        }
    }

    pub fn relocating_materialized(input: TypeRelocationMaterializationInput<'a>) -> Self {
        Self {
            target: SubstitutionTarget::RelocateMaterialize(input),
            existing_lookup: None,
            relocation_overrides: None,
            named: None,
            parameters: None,
            canonical_parameters: None,
            variables: None,
            type_parameters: None,
            spec_identities: None,
            effect_rows: None,
            relocated_effect_parameters: None,
            closed_named_types: None,
            type_requests: None,
            active: HashSet::new(),
            memo: HashMap::new(),
            memo_depths: HashMap::new(),
            expansion_depth: None,
            budget: None,
            control: None,
        }
    }

    fn is_relocation(&self) -> bool {
        matches!(
            self.target,
            SubstitutionTarget::Relocate(_) | SubstitutionTarget::RelocateMaterialize(_)
        )
    }

    /// Materialize checked scope-local mappings without copying the shared
    /// declaration map.
    pub fn relocating_materialized_with_overrides(
        input: TypeRelocationMaterializationInput<'a>,
        overrides: &'a HashMap<TypeId, TypeId>,
    ) -> Self {
        let mut engine = Self::relocating_materialized(input);
        engine.relocation_overrides = Some(overrides);
        engine
    }

    /// Relocate open template rows only after their binders have been matched
    /// by canonical callable owner and parameter position.
    pub fn with_relocated_effect_parameters(
        mut self,
        parameters: &'a HashMap<String, String>,
    ) -> Self {
        self.relocated_effect_parameters = Some(parameters);
        self.memo.clear();
        self.memo_depths.clear();
        self
    }

    /// Source binders are identified by symbols, not by reusable display names.
    pub fn with_source_parameters(
        mut self,
        parameters: &'a HashMap<etas_hir::SymbolId, TypeId>,
    ) -> Self {
        self.parameters = Some(parameters);
        self.memo.clear();
        self.memo_depths.clear();
        self
    }

    pub fn with_canonical_parameters(
        mut self,
        parameters: &'a HashMap<super::CanonicalTypeParameterIdentity, TypeId>,
    ) -> Self {
        self.canonical_parameters = Some(parameters);
        self.memo.clear();
        self.memo_depths.clear();
        self
    }

    pub fn substitute(&mut self, ty: TypeId) -> Result<TypeId, TypeSubstitutionError> {
        self.checkpoint()?;
        if let Some(specialized) = self.memo.get(&ty).copied() {
            return Ok(specialized);
        }
        // A read-only caller binding already names its result in this store. Common
        // scalar and named roots need neither a cloned type nor a graph traversal.
        if let SubstitutionTarget::Existing(store) = self.target
            && self.budget.is_none()
            && self.expansion_depth.is_none()
            && self.control.is_none()
            && self.variables.is_none()
            && self.closed_named_types.is_none()
            && let Some(data) = store.get(ty)
        {
            if let Some(result) = self.existing_leaf(store, ty, data) {
                return result;
            }
            // For a one-level application the regular assembler can resolve
            // every operand directly. More deeply nested graphs retain the
            // iterative postorder walk and its cycle detection.
            let leaf = |id| {
                store
                    .get(id)
                    .is_some_and(|child| self.existing_leaf(store, id, child).is_some())
            };
            if self.replacement(ty, data).is_none_or(|id| id == ty)
                && match data {
                    Type::Array(id)
                    | Type::List(id)
                    | Type::Set(id)
                    | Type::Option(id)
                    | Type::Slice(id)
                    | Type::Schema(id)
                    | Type::Message(id)
                    | Type::Range { index: id }
                    | Type::Trust { inner: id, .. } => leaf(*id),
                    Type::Result { ok, err }
                    | Type::Map {
                        key: ok,
                        value: err,
                    }
                    | Type::Store {
                        key: ok,
                        value: err,
                    } => leaf(*ok) && leaf(*err),
                    Type::Applied { args, .. } | Type::Tuple(args) => {
                        args.iter().copied().all(leaf)
                    }
                    _ => false,
                }
            {
                return self.assemble(ty);
            }
        }
        let mut pending = vec![(ty, false)];
        let mut entered = Vec::new();
        let result = (|| {
            while let Some((current, finish)) = pending.pop() {
                self.checkpoint()?;
                if self.memo.contains_key(&current) {
                    continue;
                }
                if finish {
                    if let Some(limit) = self.expansion_depth {
                        let depth = 1 + self
                            .dependencies(current)?
                            .iter()
                            .filter_map(|child| self.memo_depths.get(child))
                            .copied()
                            .max()
                            .unwrap_or(0);
                        if depth > limit {
                            return Err(TypeSubstitutionError::ExpansionDepth(limit));
                        }
                        self.memo_depths.insert(current, depth);
                    }
                    // Every immediate dependency is memoized by the postorder
                    // walk, so assembly never recursively expands the graph.
                    let specialized = self.assemble(current)?;
                    self.active.remove(&current);
                    self.memo.insert(current, specialized);
                    continue;
                }
                if self.active.contains(&current) {
                    return Err(TypeSubstitutionError::CyclicType(current));
                }
                self.check_expansion_depth()?;
                if let Some(budget) = self.budget {
                    budget.node()?;
                }
                self.active.insert(current);
                entered.push(current);
                pending.push((current, true));
                let dependencies = self.dependencies(current)?;
                if let Some(budget) = self.budget {
                    budget.edges(dependencies.len())?;
                }
                pending.extend(dependencies.into_iter().rev().map(|child| (child, false)));
            }
            self.memo
                .get(&ty)
                .copied()
                .ok_or(TypeSubstitutionError::MissingType(ty))
        })();
        for current in entered {
            self.active.remove(&current);
        }
        result
    }

    fn existing_leaf(
        &self,
        store: &TypeStore,
        id: TypeId,
        data: &Type,
    ) -> Option<Result<TypeId, TypeSubstitutionError>> {
        if !matches!(
            data,
            Type::Named(_) | Type::Primitive(_) | Type::Nominal(_) | Type::Enum(_)
        ) {
            return None;
        }
        match self.replacement(id, data) {
            Some(target) if target != id && matches!(data, Type::Named(_)) => Some(
                store
                    .get(target)
                    .map(|_| target)
                    .ok_or(TypeSubstitutionError::MissingType(target)),
            ),
            Some(target) if target != id => None,
            _ => Some(Ok(id)),
        }
    }

    pub fn validate_closed_argument(&self, ty: TypeId) -> Result<(), TypeSubstitutionError> {
        let mut pending = vec![ty];
        let mut visited = HashSet::new();
        while let Some(current) = pending.pop() {
            if let Some(budget) = self.budget {
                budget.checkpoint()?;
            }
            if !visited.insert(current) {
                continue;
            }
            if let Some(budget) = self.budget {
                budget.node()?;
            }
            let data = self.require_type(current)?;
            match &data {
                Type::Var(_) | Type::Named(_) => {
                    return Err(TypeSubstitutionError::UnresolvedType(current));
                }
                Type::Function(flow) => {
                    let row = flow
                        .effects
                        .as_ref()
                        .ok_or(TypeSubstitutionError::UnresolvedType(current))?;
                    require_closed_argument_row(row)?;
                }
                Type::Handler(handler) => {
                    require_closed_argument_row(&handler.handled)?;
                    if let HandlerProducedEffects::Explicit(row) = &handler.produced {
                        require_closed_argument_row(row)?;
                    }
                }
                Type::Task(task) => require_closed_argument_row(&task.effects)?,
                Type::Continuation(continuation) => {
                    if let Some(row) = &continuation.residual_effects {
                        require_closed_argument_row(row)?;
                    }
                }
                _ => {}
            }
            let dependencies = self.dependencies(current)?;
            if let Some(budget) = self.budget {
                budget.edges(dependencies.len())?;
            }
            pending.extend(dependencies);
        }
        Ok(())
    }

    pub fn validate_closed_effect_argument(
        &self,
        row: &EffectRowRef,
    ) -> Result<(), TypeSubstitutionError> {
        require_closed_argument_row(row)?;
        for effect in &row.effects {
            if let Some(budget) = self.budget {
                budget.node()?;
                budget.edges(effect.args.len())?;
            }
            for argument in &effect.args {
                if let EffectArgRef::Type(ty) = argument {
                    self.validate_closed_argument(*ty)?;
                }
            }
        }
        Ok(())
    }

    fn check_expansion_depth(&self) -> Result<(), TypeSubstitutionError> {
        if let Some(limit) = self.expansion_depth
            && self.active.len() >= limit
        {
            return Err(TypeSubstitutionError::ExpansionDepth(limit));
        }
        Ok(())
    }

    fn dependencies(&self, ty: TypeId) -> Result<Vec<TypeId>, TypeSubstitutionError> {
        let data = self
            .input_store()
            .get(ty)
            .ok_or(TypeSubstitutionError::MissingType(ty))?;
        let mapped = match &self.target {
            SubstitutionTarget::Relocate(input) => input.declaration_types.contains_key(&ty),
            SubstitutionTarget::RelocateMaterialize(input) => {
                self.relocation_overrides
                    .is_some_and(|map| map.contains_key(&ty))
                    || input.declaration_types.contains_key(&ty)
            }
            _ => false,
        };
        if mapped {
            return Ok(vec![]);
        }
        if let Some(replacement) = self
            .replacement(ty, data)
            .filter(|replacement| *replacement != ty)
        {
            if matches!(data, Type::Named(_)) {
                return Ok(vec![]);
            }
            return Ok(vec![replacement]);
        }
        let mut dependencies = Vec::new();
        match data {
            Type::Existential { bounds } => {
                dependencies.extend(bounds.iter().flat_map(|bound| &bound.args));
            }
            Type::Array(inner)
            | Type::List(inner)
            | Type::Set(inner)
            | Type::Range { index: inner }
            | Type::Slice(inner)
            | Type::Option(inner)
            | Type::Refined { base: inner, .. }
            | Type::Trust { inner, .. }
            | Type::Schema(inner)
            | Type::Message(inner)
            | Type::MemorySelection(inner)
            | Type::MemoryRegion(inner) => dependencies.push(*inner),
            Type::Map { key, value }
            | Type::Store { key, value }
            | Type::Result {
                ok: key,
                err: value,
            } => dependencies.extend([*key, *value]),
            Type::Record(record) => dependencies.extend(record.fields.iter().map(|field| field.ty)),
            Type::Tuple(elements) => dependencies.extend(elements),
            Type::Function(flow) => {
                dependencies.extend(&flow.input);
                dependencies.push(flow.output);
                if let Some(row) = &flow.effects {
                    self.row_dependencies(row.clone(), &mut dependencies)?;
                }
            }
            Type::Handler(handler) => {
                self.row_dependencies(handler.handled.clone(), &mut dependencies)?;
                if let HandlerProducedEffects::Explicit(row) = &handler.produced {
                    self.row_dependencies(row.clone(), &mut dependencies)?;
                }
                dependencies.extend(handler.result);
            }
            Type::Task(task) => {
                dependencies.push(task.output);
                self.row_dependencies(task.effects.clone(), &mut dependencies)?;
            }
            Type::Continuation(continuation) => {
                dependencies.push(continuation.action_output);
                dependencies.extend(continuation.handled_answer);
                if let Some(row) = &continuation.residual_effects {
                    self.row_dependencies(row.clone(), &mut dependencies)?;
                }
            }
            Type::Applied { constructor, args } => {
                if self.is_relocation() {
                    dependencies.push(TypeId(constructor.0));
                }
                dependencies.extend(args);
            }
            Type::ResourceHandle(ResourceHandleType::MemoryRegion { schema }) => {
                dependencies.push(*schema)
            }
            Type::ResourceHandle(ResourceHandleType::ExternalTool { signature }) => {
                dependencies.push(*signature)
            }
            Type::ResourceHandle(ResourceHandleType::Other { args, .. }) => {
                dependencies.extend(args)
            }
            Type::Primitive(_)
            | Type::IntegerLiteral { .. }
            | Type::Var(_)
            | Type::Enum(_)
            | Type::Named(_)
            | Type::Nominal(_)
            | Type::SchedulerHandle
            | Type::Prompt
            | Type::PromptPart
            | Type::MemoryPlace(_)
            | Type::AgentContext(_) => {}
        }
        Ok(dependencies)
    }

    fn row_dependencies(
        &self,
        row: EffectRowRef,
        dependencies: &mut Vec<TypeId>,
    ) -> Result<(), TypeSubstitutionError> {
        let expanded = self.expanded_row(row)?;
        for (index, effect) in expanded.row.effects.into_iter().enumerate() {
            if expanded.argument_start.is_some_and(|start| index >= start) {
                continue;
            }
            for arg in effect.args {
                if let EffectArgRef::Type(ty) = arg {
                    dependencies.push(ty);
                }
            }
        }
        Ok(())
    }

    fn assemble(&mut self, ty: TypeId) -> Result<TypeId, TypeSubstitutionError> {
        let ty_data = self.require_type(ty)?;
        if let SubstitutionTarget::Relocate(input) = &self.target
            && let Some(mapped) = input.declaration_types.get(&ty)
        {
            input
                .target
                .get(*mapped)
                .ok_or(TypeSubstitutionError::MissingType(*mapped))?;
            return Ok(*mapped);
        }
        if let SubstitutionTarget::RelocateMaterialize(input) = &self.target
            && let Some(mapped) = self
                .relocation_overrides
                .and_then(|map| map.get(&ty))
                .or_else(|| input.declaration_types.get(&ty))
        {
            input
                .target
                .store()
                .get(*mapped)
                .ok_or(TypeSubstitutionError::MissingType(*mapped))?;
            return Ok(*mapped);
        }
        if let Some(replacement) = self
            .replacement(ty, &ty_data)
            .filter(|replacement| *replacement != ty)
        {
            if matches!(ty_data, Type::Named(_)) {
                return self.substitute_argument(replacement);
            }
            return self.substitute(replacement);
        }
        let specialized = match ty_data {
            Type::Existential { mut bounds } => {
                for bound in &mut bounds {
                    if let Some(identity) = self
                        .spec_identities
                        .and_then(|identities| identities.get(&bound.spec))
                    {
                        bound.spec = identity.clone();
                    } else if self.is_relocation()
                        && matches!(
                            bound.spec,
                            crate::CheckedSpecRef::Source(_) | crate::CheckedSpecRef::External(_)
                        )
                    {
                        return Err(TypeSubstitutionError::MissingSpecIdentity(
                            bound.spec.clone(),
                        ));
                    }
                    for arg in &mut bound.args {
                        *arg = self.substitute(*arg)?;
                    }
                }
                Type::Existential { bounds }
            }
            Type::Array(inner) => Type::Array(self.substitute(inner)?),
            Type::List(inner) => Type::List(self.substitute(inner)?),
            Type::Map { key, value } => Type::Map {
                key: self.substitute(key)?,
                value: self.substitute(value)?,
            },
            Type::Set(inner) => Type::Set(self.substitute(inner)?),
            Type::Range { index } => Type::Range {
                index: self.substitute(index)?,
            },
            Type::Slice(inner) => Type::Slice(self.substitute(inner)?),
            Type::Option(inner) => Type::Option(self.substitute(inner)?),
            Type::Result { ok, err } => Type::Result {
                ok: self.substitute(ok)?,
                err: self.substitute(err)?,
            },
            Type::Record(record) => Type::Record(RecordType {
                fields: record
                    .fields
                    .into_iter()
                    .map(|field| {
                        Ok(FieldType {
                            name: field.name,
                            ty: self.substitute(field.ty)?,
                        })
                    })
                    .collect::<Result<Vec<_>, TypeSubstitutionError>>()?,
            }),
            Type::Tuple(elements) => Type::Tuple(
                elements
                    .into_iter()
                    .map(|element| self.substitute(element))
                    .collect::<Result<Vec<_>, _>>()?,
            ),
            Type::Function(flow) => Type::Function(FlowType {
                input: flow
                    .input
                    .into_iter()
                    .map(|input| self.substitute(input))
                    .collect::<Result<Vec<_>, _>>()?,
                output: self.substitute(flow.output)?,
                effects: flow
                    .effects
                    .map(|row| self.substitute_effect_row(row))
                    .transpose()?,
            }),
            Type::Handler(handler) => Type::Handler(Box::new(HandlerType {
                handled: self.substitute_effect_row(handler.handled)?,
                produced: match handler.produced {
                    HandlerProducedEffects::Infer => HandlerProducedEffects::Infer,
                    HandlerProducedEffects::Explicit(row) => {
                        HandlerProducedEffects::Explicit(self.substitute_effect_row(row)?)
                    }
                },
                result: handler
                    .result
                    .map(|result| self.substitute(result))
                    .transpose()?,
            })),
            Type::Task(mut task) => {
                task.output = self.substitute(task.output)?;
                task.effects = self.substitute_effect_row(task.effects)?;
                Type::Task(task)
            }
            Type::Continuation(mut continuation) => {
                continuation.action_output = self.substitute(continuation.action_output)?;
                continuation.handled_answer = continuation
                    .handled_answer
                    .map(|answer| self.substitute(answer))
                    .transpose()?;
                continuation.residual_effects = continuation
                    .residual_effects
                    .map(|row| self.substitute_effect_row(row))
                    .transpose()?;
                Type::Continuation(continuation)
            }
            Type::Applied { constructor, args } => Type::Applied {
                constructor: if self.is_relocation() {
                    super::TypeConstructorId(self.substitute(TypeId(constructor.0))?.0)
                } else {
                    constructor
                },
                args: args
                    .into_iter()
                    .map(|arg| self.substitute(arg))
                    .collect::<Result<Vec<_>, _>>()?,
            },
            Type::Refined { base, predicate } => {
                if self.is_relocation() {
                    return Err(TypeSubstitutionError::MissingTypeIdentity(ty));
                }
                Type::Refined {
                    base: self.substitute(base)?,
                    predicate,
                }
            }
            Type::Trust { wrapper, inner } => Type::Trust {
                wrapper,
                inner: self.substitute(inner)?,
            },
            Type::Schema(inner) => Type::Schema(self.substitute(inner)?),
            Type::Message(inner) => Type::Message(self.substitute(inner)?),
            Type::MemorySelection(inner) => Type::MemorySelection(self.substitute(inner)?),
            Type::Store { key, value } => Type::Store {
                key: self.substitute(key)?,
                value: self.substitute(value)?,
            },
            Type::MemoryRegion(inner) => Type::MemoryRegion(self.substitute(inner)?),
            Type::ResourceHandle(ResourceHandleType::MemoryRegion { schema }) => {
                Type::ResourceHandle(ResourceHandleType::MemoryRegion {
                    schema: self.substitute(schema)?,
                })
            }
            Type::ResourceHandle(ResourceHandleType::ExternalTool { signature }) => {
                Type::ResourceHandle(ResourceHandleType::ExternalTool {
                    signature: self.substitute(signature)?,
                })
            }
            Type::ResourceHandle(ResourceHandleType::Other { name, args }) => {
                Type::ResourceHandle(ResourceHandleType::Other {
                    name,
                    args: args
                        .into_iter()
                        .map(|arg| self.substitute(arg))
                        .collect::<Result<Vec<_>, _>>()?,
                })
            }
            Type::Primitive(_)
            | Type::SchedulerHandle
            | Type::Prompt
            | Type::PromptPart
            | Type::MemoryPlace(_) => {
                if self.is_relocation() {
                    ty_data
                } else {
                    return Ok(ty);
                }
            }
            Type::Var(_) if self.closed_named_types.is_some() => {
                return Err(TypeSubstitutionError::UnresolvedParameter(ty));
            }
            Type::Named(_) if self.closed_named_types.is_some_and(|known| !known(ty)) => {
                return Err(TypeSubstitutionError::UnresolvedParameter(ty));
            }
            Type::IntegerLiteral { .. }
            | Type::Var(_)
            | Type::Enum(_)
            | Type::Named(_)
            | Type::AgentContext(_)
            | Type::Nominal(_) => {
                if self.is_relocation() {
                    return Err(TypeSubstitutionError::MissingTypeIdentity(ty));
                }
                return Ok(ty);
            }
        };
        self.materialize(ty, specialized)
    }

    fn substitute_argument(&mut self, ty: TypeId) -> Result<TypeId, TypeSubstitutionError> {
        self.require_type(ty)?;
        if self.variables.is_none() && self.closed_named_types.is_none() {
            return Ok(ty);
        }
        // Arguments belong to the caller's binder namespace. Only globally
        // unique solver variables may be normalized inside them.
        let named = self.named.take();
        let parameters = self.parameters.take();
        let type_parameters = self.type_parameters.take();
        let canonical_parameters = self.canonical_parameters.take();
        let rows = self.effect_rows.take();
        let memo = std::mem::take(&mut self.memo);
        let depths = std::mem::take(&mut self.memo_depths);
        let active = std::mem::take(&mut self.active);
        let result = self.substitute(ty);
        self.named = named;
        self.parameters = parameters;
        self.type_parameters = type_parameters;
        self.canonical_parameters = canonical_parameters;
        self.effect_rows = rows;
        self.memo = memo;
        self.memo_depths = depths;
        self.active = active;
        result
    }

    fn replacement(&self, id: TypeId, ty: &Type) -> Option<TypeId> {
        if let Some(replacement) = self.type_parameters.and_then(|params| params.get(&id)) {
            return Some(*replacement);
        }
        let store = self.input_store();
        if let Some(identity) = store.parameter_identity(id) {
            return self
                .canonical_parameters
                .and_then(|parameters| parameters.get(identity).copied());
        }
        match ty {
            Type::Named(name) => match self.parameters {
                Some(parameters) => name
                    .source_parameter
                    .and_then(|symbol| parameters.get(&symbol).copied()),
                None => self.named.and_then(|named| named.get(&name.name).copied()),
            },
            Type::Var(var) => self.variables.and_then(|variables| variables.get(*var)),
            _ => None,
        }
    }

    fn require_type(&self, ty: TypeId) -> Result<Type, TypeSubstitutionError> {
        self.type_data(ty)
            .ok_or(TypeSubstitutionError::MissingType(ty))
    }

    fn type_data(&self, ty: TypeId) -> Option<Type> {
        match &self.target {
            SubstitutionTarget::Materialize(interner) => interner.store().get(ty).cloned(),
            SubstitutionTarget::Existing(store) => store.get(ty).cloned(),
            SubstitutionTarget::Relocate(input) => input.source.get(ty).cloned(),
            SubstitutionTarget::RelocateMaterialize(input) => input.source.get(ty).cloned(),
        }
    }

    fn materialize(
        &mut self,
        original: TypeId,
        specialized: Type,
    ) -> Result<TypeId, TypeSubstitutionError> {
        if !self.is_relocation() && self.input_store().get(original) == Some(&specialized) {
            return Ok(original);
        }
        let result = match &mut self.target {
            SubstitutionTarget::Materialize(interner) => Ok(interner.intern(specialized)),
            SubstitutionTarget::Existing(store) => {
                let found = if let Some(lookup) = self.existing_lookup {
                    lookup.resolve_substitution(store, &specialized)
                } else {
                    store.existing_structural_type(&specialized)
                };
                found.ok_or(TypeSubstitutionError::UnmaterializedType(specialized))
            }
            SubstitutionTarget::Relocate(input) => input
                .target_types
                .get(input.target, &specialized)
                .ok_or(TypeSubstitutionError::UnmaterializedType(specialized)),
            SubstitutionTarget::RelocateMaterialize(input) => Ok(input.target.intern(specialized)),
        };
        if let Err(TypeSubstitutionError::UnmaterializedType(ty)) = &result
            && let Some(requests) = self.type_requests
        {
            requests.borrow_mut().push(ty.clone());
        }
        result
    }
}

fn require_closed_argument_row(row: &EffectRowRef) -> Result<(), TypeSubstitutionError> {
    match &row.tail {
        Some(tail) => Err(TypeSubstitutionError::OpenEffectRow(tail.clone())),
        None => Ok(()),
    }
}

pub fn substitute_named_params(
    interner: &mut TypeInterner,
    ty: TypeId,
    substitutions: &HashMap<String, TypeId>,
) -> Result<TypeId, TypeSubstitutionError> {
    TypeSubstitutionEngine::materializing(interner, substitutions, None).substitute(ty)
}

pub fn substitute_type_params(
    interner: &mut TypeInterner,
    ty: TypeId,
    named: &HashMap<String, TypeId>,
    variables: &Substitution,
) -> Result<TypeId, TypeSubstitutionError> {
    TypeSubstitutionEngine::materializing(interner, named, Some(variables)).substitute(ty)
}

pub fn substitute_effect_row_params(
    interner: &mut TypeInterner,
    row: EffectRowRef,
    named: &HashMap<String, TypeId>,
    variables: &Substitution,
) -> Result<EffectRowRef, TypeSubstitutionError> {
    TypeSubstitutionEngine::materializing(interner, named, Some(variables))
        .substitute_effect_row(row)
}

pub fn substitute_named_params_in_store(
    store: &TypeStore,
    ty: TypeId,
    substitutions: &HashMap<String, TypeId>,
) -> Result<TypeId, TypeSubstitutionError> {
    TypeSubstitutionEngine::existing(store, substitutions).substitute(ty)
}

#[cfg(test)]
mod closed_tests;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{EffectRef, NamedTypeRef, NominalTypeRef, PrimitiveType, TypeConstructorId};

    fn typed_row(ty: TypeId) -> EffectRowRef {
        EffectRowRef {
            effects: vec![EffectRef {
                name: "Fs.read".to_owned(),
                args: vec![EffectArgRef::Type(ty)],
            }],
            tail: None,
        }
    }

    #[test]
    fn substitution_specializes_function_and_handler_effect_rows() {
        let mut interner = TypeInterner::new();
        let param = interner.intern(Type::Named(NamedTypeRef {
            source_parameter: None,
            name: "T".to_owned(),
        }));
        let concrete = interner.primitive(PrimitiveType::String);
        let function = interner.intern(Type::Function(FlowType {
            input: vec![param],
            output: param,
            effects: Some(typed_row(param)),
        }));
        let handler = interner.intern(Type::Handler(Box::new(HandlerType {
            handled: typed_row(param),
            produced: HandlerProducedEffects::Explicit(typed_row(param)),
            result: Some(function),
        })));

        let substitutions = HashMap::from([("T".to_owned(), concrete)]);
        let specialized = substitute_named_params(&mut interner, handler, &substitutions)
            .expect("substitution should materialize");
        let Type::Handler(handler) = interner.store().get(specialized).unwrap() else {
            panic!("expected handler")
        };
        assert_eq!(
            handler.handled.effects[0].args,
            vec![EffectArgRef::Type(concrete)]
        );
        let HandlerProducedEffects::Explicit(produced) = &handler.produced else {
            panic!("expected explicit produced row")
        };
        assert_eq!(produced.effects[0].args, vec![EffectArgRef::Type(concrete)]);
        let Type::Function(flow) = interner.store().get(handler.result.unwrap()).unwrap() else {
            panic!("expected function result")
        };
        assert_eq!(
            flow.effects.as_ref().unwrap().effects[0].args,
            vec![EffectArgRef::Type(concrete)]
        );
    }

    #[test]
    fn readonly_substitution_specializes_nested_applied_types() {
        let mut interner = TypeInterner::new();
        let param = interner.intern(Type::Named(NamedTypeRef {
            source_parameter: None,
            name: "T".to_owned(),
        }));
        let concrete_arg = interner.primitive(PrimitiveType::I32);
        let wrapper = interner.intern(Type::Nominal(NominalTypeRef {
            read_only_erased_view: false,
            name: "Wrapper".to_owned(),
            params: vec!["T".to_owned()],
            representation: None,
        }));
        let generic = interner.intern(Type::Applied {
            constructor: TypeConstructorId(wrapper.0),
            args: vec![param],
        });
        let without_specialization = interner.store().clone();
        let concrete = interner.intern(Type::Applied {
            constructor: TypeConstructorId(wrapper.0),
            args: vec![concrete_arg],
        });
        let store = interner.into_store();
        let substitutions = HashMap::from([("T".to_owned(), concrete_arg)]);

        assert_eq!(
            substitute_named_params_in_store(&store, generic, &substitutions),
            Ok(concrete)
        );
        assert!(matches!(
            substitute_named_params_in_store(&without_specialization, generic, &substitutions),
            Err(TypeSubstitutionError::UnmaterializedType(Type::Applied { args, .. }))
                if args == vec![concrete_arg]
        ));
    }

    #[test]
    fn effect_row_bindings_specialize_nested_function_and_handler_rows() {
        let mut interner = TypeInterner::new();
        let param = interner.intern(Type::Named(NamedTypeRef {
            source_parameter: None,
            name: "T".into(),
        }));
        let concrete = interner.primitive(PrimitiveType::String);
        let mut open = typed_row(param);
        open.tail = Some("E".into());
        let function = interner.intern(Type::Function(FlowType {
            input: vec![param],
            output: param,
            effects: Some(open.clone()),
        }));
        let handler = interner.intern(Type::Handler(Box::new(HandlerType {
            handled: open.clone(),
            produced: HandlerProducedEffects::Explicit(open),
            result: Some(function),
        })));
        let named = HashMap::from([("T".into(), concrete)]);
        let mut closed = typed_row(param);
        closed.effects.push(EffectRef {
            name: "Console.stdout_write".into(),
            args: vec![],
        });
        let rows = HashMap::from([
            (
                "E".into(),
                EffectRowRef {
                    effects: vec![],
                    tail: Some("F".into()),
                },
            ),
            ("F".into(), closed),
        ]);
        let specialized = TypeSubstitutionEngine::materializing(&mut interner, &named, None)
            .with_row_equations(&rows)
            .substitute(handler)
            .unwrap();
        let Type::Handler(handler) = interner.store().get(specialized).unwrap() else {
            panic!("handler")
        };
        let Type::Function(function) = interner.store().get(handler.result.unwrap()).unwrap()
        else {
            panic!("function")
        };
        let HandlerProducedEffects::Explicit(produced) = &handler.produced else {
            panic!("explicit row")
        };
        for row in [
            &handler.handled,
            produced,
            function.effects.as_ref().unwrap(),
        ] {
            assert_eq!(row.tail, None);
            assert_eq!(row.effects.len(), 2, "duplicate row members must be merged");
            assert_eq!(row.effects[0].args, [EffectArgRef::Type(concrete)]);
            assert_eq!(row.effects[1].name, "Console.stdout_write");
        }
        assert_eq!(function.input, [concrete]);
        assert_eq!(function.output, concrete);
    }

    #[test]
    fn effect_arguments_preserve_the_callers_type_and_row_binder_namespace() {
        let mut interner = TypeInterner::new();
        let param = interner.intern(Type::Named(NamedTypeRef {
            source_parameter: None,
            name: "T".into(),
        }));
        let string = interner.primitive(PrimitiveType::String);
        let mut template = typed_row(param);
        template.tail = Some("E".into());
        let mut argument = typed_row(param);
        argument.tail = Some("E".into());
        let names = HashMap::from([("T".into(), string)]);
        let rows = HashMap::from([("E".into(), argument)]);
        let mut engine = TypeSubstitutionEngine::materializing(&mut interner, &names, None)
            .with_effect_arguments(&rows);
        let actual = engine.substitute_effect_row(template).unwrap();
        assert_eq!(actual.tail.as_deref(), Some("E"));
        assert_eq!(actual.effects.len(), 2);
        assert_eq!(actual.effects[0].args, [EffectArgRef::Type(string)]);
        assert_eq!(actual.effects[1].args, [EffectArgRef::Type(param)]);
    }

    #[test]
    fn effect_arguments_are_simultaneous_not_transitive_solver_equations() {
        let mut interner = TypeInterner::new();
        let names = HashMap::new();
        let rows = HashMap::from([
            (
                "E".into(),
                EffectRowRef {
                    effects: vec![],
                    tail: Some("F".into()),
                },
            ),
            (
                "F".into(),
                EffectRowRef {
                    effects: vec![],
                    tail: None,
                },
            ),
        ]);
        let mut engine = TypeSubstitutionEngine::materializing(&mut interner, &names, None)
            .with_effect_arguments(&rows);
        let actual = engine
            .substitute_effect_row(EffectRowRef {
                effects: vec![],
                tail: Some("E".into()),
            })
            .unwrap();
        assert_eq!(actual.tail.as_deref(), Some("F"));
    }

    #[test]
    fn identity_effect_row_substitution_keeps_the_open_binder_without_recursion() {
        let mut interner = TypeInterner::new();
        let named = HashMap::new();
        let row = EffectRowRef {
            effects: vec![],
            tail: Some("E".into()),
        };
        let rows = HashMap::from([("E".into(), row.clone())]);
        let mut engine = TypeSubstitutionEngine::materializing(&mut interner, &named, None)
            .with_row_equations(&rows);
        assert_eq!(engine.substitute_effect_row(row.clone()).unwrap(), row);
    }

    #[test]
    fn cyclic_effect_row_bindings_are_rejected_on_each_query() {
        let mut interner = TypeInterner::new();
        let named = HashMap::new();
        let rows = HashMap::from([
            (
                "E".into(),
                EffectRowRef {
                    effects: vec![],
                    tail: Some("F".into()),
                },
            ),
            (
                "F".into(),
                EffectRowRef {
                    effects: vec![],
                    tail: Some("E".into()),
                },
            ),
        ]);
        let mut engine = TypeSubstitutionEngine::materializing(&mut interner, &named, None)
            .with_row_equations(&rows);
        for _ in 0..2 {
            assert_eq!(
                engine.substitute_effect_row(EffectRowRef {
                    effects: vec![],
                    tail: Some("E".into()),
                }),
                Err(TypeSubstitutionError::CyclicEffectRow("E".into()))
            );
        }
    }

    #[test]
    fn relocation_reuses_the_substitution_walk_for_nested_callable_and_handler_types() {
        let mut source = TypeInterner::new();
        let a = source.intern(Type::Nominal(NominalTypeRef {
            read_only_erased_view: false,
            name: "app.UserId".into(),
            params: vec![],
            representation: None,
        }));
        let array = source.intern(Type::Array(a));
        let function = source.intern(Type::Function(FlowType {
            input: vec![array],
            output: a,
            effects: Some(typed_row(a)),
        }));
        let handler = source.intern(Type::Handler(Box::new(HandlerType {
            handled: typed_row(a),
            produced: HandlerProducedEffects::Explicit(typed_row(a)),
            result: Some(function),
        })));
        let mut target = TypeInterner::new();
        target.intern(Type::Nominal(NominalTypeRef {
            read_only_erased_view: false,
            name: "app.Unrelated".into(),
            params: vec![],
            representation: None,
        }));
        let a2 = target.intern(Type::Nominal(NominalTypeRef {
            read_only_erased_view: false,
            name: "app.UserId".into(),
            params: vec![],
            representation: None,
        }));
        assert_ne!(a, a2);
        let array2 = target.intern(Type::Array(a2));
        let function2 = target.intern(Type::Function(FlowType {
            input: vec![array2],
            output: a2,
            effects: Some(typed_row(a2)),
        }));
        let handler2 = target.intern(Type::Handler(Box::new(HandlerType {
            handled: typed_row(a2),
            produced: HandlerProducedEffects::Explicit(typed_row(a2)),
            result: Some(function2),
        })));
        let source = source.into_store();
        let target = target.into_store();
        let declarations = HashMap::from([(a, a2)]);
        let types = super::super::TypeLookupIndex::new(&target);
        let effects = HashMap::from([("Fs.read".into(), "Fs.read".into())]);
        let mut engine = TypeSubstitutionEngine::relocating(TypeRelocationInput {
            source: &source,
            target: &target,
            declaration_types: &declarations,
            target_types: &types,
            effect_names: &effects,
        });
        assert_eq!(engine.substitute(handler), Ok(handler2));
        assert_eq!(engine.substitute(function), Ok(function2));
        assert_eq!(engine.substitute(array), Ok(array2));
    }

    #[test]
    fn relocation_rejects_unproven_nominal_names_and_open_effect_rows() {
        let mut interner = TypeInterner::new();
        let nominal = interner.intern(Type::Nominal(NominalTypeRef {
            read_only_erased_view: false,
            name: "app.SameName".into(),
            params: vec![],
            representation: None,
        }));
        let unit = interner.primitive(PrimitiveType::Unit);
        let function = interner.intern(Type::Function(FlowType {
            input: vec![],
            output: unit,
            effects: Some(EffectRowRef {
                effects: vec![],
                tail: Some("E".into()),
            }),
        }));
        let store = interner.into_store();
        let declarations = HashMap::new();
        let types = super::super::TypeLookupIndex::new(&store);
        let effects = HashMap::new();
        let mut engine = TypeSubstitutionEngine::relocating(TypeRelocationInput {
            source: &store,
            target: &store,
            declaration_types: &declarations,
            target_types: &types,
            effect_names: &effects,
        });
        assert_eq!(
            engine.substitute(nominal),
            Err(TypeSubstitutionError::MissingTypeIdentity(nominal))
        );
        assert_eq!(
            engine.substitute(function),
            Err(TypeSubstitutionError::OpenEffectRow("E".into()))
        );
    }

    #[test]
    fn relocation_preserves_checked_effect_template_binders() {
        let mut source = TypeInterner::new();
        let unit = source.primitive(PrimitiveType::Unit);
        let callback = source.intern(Type::Function(FlowType {
            input: vec![],
            output: unit,
            effects: Some(EffectRowRef {
                effects: vec![],
                tail: Some("E".into()),
            }),
        }));
        let source = source.into_store();
        let mut target = TypeInterner::new();
        let declarations = HashMap::new();
        let effects = HashMap::new();
        let parameters = HashMap::from([("E".into(), "CallerEffects".into())]);
        let relocated =
            TypeSubstitutionEngine::relocating_materialized(TypeRelocationMaterializationInput {
                source: &source,
                target: &mut target,
                declaration_types: &declarations,
                effect_names: &effects,
            })
            .with_relocated_effect_parameters(&parameters)
            .substitute(callback)
            .unwrap();
        let Some(Type::Function(function)) = target.store().get(relocated) else {
            panic!("expected relocated callback");
        };
        assert_eq!(
            function.effects.as_ref().unwrap().tail.as_deref(),
            Some("CallerEffects")
        );
    }

    #[test]
    fn relocation_materializes_aggregate_types_without_inventing_declaration_identity() {
        let mut source = TypeInterner::new();
        let nominal = source.intern(Type::Nominal(NominalTypeRef {
            read_only_erased_view: false,
            name: "app.Id".into(),
            params: vec![],
            representation: None,
        }));
        let option = source.intern(Type::Option(nominal));
        let source = source.into_store();
        let mut target = TypeInterner::new();
        target.primitive(PrimitiveType::Bool);
        let destination = target.intern(Type::Nominal(NominalTypeRef {
            read_only_erased_view: false,
            name: "app.Id".into(),
            params: vec![],
            representation: None,
        }));
        let declarations = HashMap::from([(nominal, destination)]);
        let effects = HashMap::new();
        let relocated =
            TypeSubstitutionEngine::relocating_materialized(TypeRelocationMaterializationInput {
                source: &source,
                target: &mut target,
                declaration_types: &declarations,
                effect_names: &effects,
            })
            .substitute(option)
            .unwrap();
        assert_eq!(
            target.store().get(relocated),
            Some(&Type::Option(destination))
        );
        let missing = HashMap::new();
        assert_eq!(
            TypeSubstitutionEngine::relocating_materialized(TypeRelocationMaterializationInput {
                source: &source,
                target: &mut target,
                declaration_types: &missing,
                effect_names: &effects,
            })
            .substitute(option),
            Err(TypeSubstitutionError::MissingTypeIdentity(nominal))
        );
    }

    #[test]
    fn deeply_nested_substitution_uses_a_heap_worklist() {
        let mut interner = TypeInterner::new();
        let parameter = interner.intern(Type::Named(NamedTypeRef {
            source_parameter: None,
            name: "T".into(),
        }));
        let concrete = interner.primitive(PrimitiveType::I32);
        let mut root = parameter;
        for _ in 0..10_000 {
            root = interner.intern(Type::Array(root));
        }
        let substitutions = HashMap::from([("T".into(), concrete)]);
        let mut result = TypeSubstitutionEngine::materializing(&mut interner, &substitutions, None)
            .substitute(root)
            .unwrap();
        for _ in 0..10_000 {
            let Some(Type::Array(inner)) = interner.store().get(result) else {
                panic!("array identity was lost");
            };
            result = *inner;
        }
        assert_eq!(result, concrete);
    }

    #[test]
    fn deep_effect_row_binding_chains_do_not_recurse_on_the_native_stack() {
        let mut interner = TypeInterner::new();
        let names = HashMap::new();
        let mut rows = HashMap::new();
        for index in 0..10_000 {
            rows.insert(
                format!("E{index}"),
                EffectRowRef {
                    effects: vec![],
                    tail: Some(format!("E{}", index + 1)),
                },
            );
        }
        let result = EffectRowRef {
            effects: vec![crate::EffectRef {
                name: "Console.stdout_write".into(),
                args: vec![],
            }],
            tail: None,
        };
        rows.insert("E10000".into(), result.clone());
        let actual = TypeSubstitutionEngine::materializing(&mut interner, &names, None)
            .with_row_equations(&rows)
            .substitute_effect_row(EffectRowRef {
                effects: vec![],
                tail: Some("E0".into()),
            })
            .unwrap();
        assert_eq!(actual, result);
    }

    #[test]
    fn failed_type_cycle_queries_do_not_poison_the_worklist() {
        let mut interner = TypeInterner::new();
        let parameter = interner.intern(Type::Var(crate::TypeVarId(0)));
        let cycle = interner.intern(Type::Array(parameter));
        let bindings = HashMap::new();
        let mut variables = Substitution::default();
        variables.insert(crate::TypeVarId(0), cycle);
        let mut engine =
            TypeSubstitutionEngine::materializing(&mut interner, &bindings, Some(&variables));
        for _ in 0..2 {
            assert_eq!(
                engine.substitute(parameter),
                Err(TypeSubstitutionError::CyclicType(parameter))
            );
        }
    }

    #[test]
    fn readonly_identity_substitution_does_not_rewrite_original_row_members() {
        let mut interner = TypeInterner::new();
        let unit = interner.primitive(PrimitiveType::Unit);
        let member = crate::EffectRef {
            name: "Console.stdout_write".into(),
            args: vec![],
        };
        let function = interner.intern(Type::Function(FlowType {
            input: vec![],
            output: unit,
            effects: Some(EffectRowRef {
                effects: vec![member.clone(), member],
                tail: None,
            }),
        }));
        let store = interner.into_store();
        let bindings = HashMap::new();
        assert_eq!(
            TypeSubstitutionEngine::existing(&store, &bindings).substitute(function),
            Ok(function)
        );
    }

    #[test]
    fn named_arguments_preserve_the_callers_identically_spelled_binder() {
        let mut interner = TypeInterner::new();
        let parameter = interner.intern(Type::Named(NamedTypeRef {
            source_parameter: None,
            name: "T".into(),
        }));
        let argument = interner.intern(Type::Array(parameter));
        let template = interner.intern(Type::Option(parameter));
        let expected = interner.intern(Type::Option(argument));
        let store = interner.into_store();
        let bindings = HashMap::from([("T".into(), argument)]);
        assert_eq!(
            TypeSubstitutionEngine::existing(&store, &bindings).substitute(template),
            Ok(expected)
        );
    }

    #[test]
    fn indexed_readonly_substitution_requires_an_existing_result() {
        let mut interner = TypeInterner::new();
        let parameter = interner.intern(Type::Named(NamedTypeRef {
            source_parameter: None,
            name: "T".into(),
        }));
        let boolean = interner.primitive(PrimitiveType::Bool);
        let integer = interner.primitive(PrimitiveType::I32);
        let template = interner.intern(Type::Option(parameter));
        let expected = interner.intern(Type::Option(boolean));
        let store = interner.into_store();
        let index = super::super::TypeLookupIndex::new(&store);
        let known = HashMap::from([("T".into(), boolean)]);
        assert_eq!(
            TypeSubstitutionEngine::existing_indexed(&store, &index, &known).substitute(template),
            Ok(expected)
        );
        let unknown = HashMap::from([("T".into(), integer)]);
        assert_eq!(
            TypeSubstitutionEngine::existing_indexed(&store, &index, &unknown).substitute(template),
            Err(TypeSubstitutionError::UnmaterializedType(Type::Option(
                integer
            )))
        );
    }

    #[test]
    fn nested_substitutions_are_visible_during_analysis_and_in_the_committed_store() {
        let mut interner = TypeInterner::new();
        let t = interner.intern(Type::Named(NamedTypeRef {
            name: "T".into(),
            source_parameter: None,
        }));
        let unit = interner.primitive(PrimitiveType::Unit);
        let integer = interner.primitive(PrimitiveType::I32);
        let pair = interner.intern(Type::Tuple(vec![t, unit]));
        let template = interner.intern(Type::List(pair));
        let mut output = crate::TypeOutput {
            store: std::sync::Arc::new(interner.into_store()),
            ..Default::default()
        };
        let bindings = HashMap::from([("T".into(), integer)]);
        let result = output
            .with_specializations(64, |checked| {
                let lookup = super::super::TypeLookupIndex::for_substitutions(&checked.store);
                let id =
                    TypeSubstitutionEngine::existing_indexed(&checked.store, &lookup, &bindings)
                        .substitute(template)
                        .unwrap();
                let Some(Type::List(element)) = checked.store.get(id) else {
                    panic!("expected list")
                };
                assert_eq!(
                    checked.store.get(*element),
                    Some(&Type::Tuple(vec![integer, unit]))
                );
                id
            })
            .unwrap();
        assert_eq!(
            TypeSubstitutionEngine::existing(&output.store, &bindings).substitute(template),
            Ok(result)
        );
    }

    #[test]
    fn simultaneous_named_arguments_still_normalize_solver_variables() {
        let mut interner = TypeInterner::new();
        let parameter = interner.intern(Type::Named(NamedTypeRef {
            source_parameter: None,
            name: "T".into(),
        }));
        let variable = interner.intern(Type::Var(crate::TypeVarId(0)));
        let concrete = interner.primitive(PrimitiveType::I32);
        let bindings = HashMap::from([("T".into(), variable)]);
        let mut variables = Substitution::default();
        variables.insert(crate::TypeVarId(0), concrete);
        assert_eq!(
            TypeSubstitutionEngine::materializing(&mut interner, &bindings, Some(&variables))
                .substitute(parameter),
            Ok(concrete)
        );
    }

    #[test]
    fn source_parameter_substitution_does_not_capture_same_spelled_binders() {
        let mut interner = TypeInterner::new();
        let own = interner.intern(Type::Named(NamedTypeRef {
            source_parameter: Some(etas_hir::SymbolId(31)),
            name: "T".into(),
        }));
        let other = interner.intern(Type::Named(NamedTypeRef {
            source_parameter: Some(etas_hir::SymbolId(32)),
            name: "T".into(),
        }));
        let external = interner.intern(Type::Named(NamedTypeRef {
            source_parameter: None,
            name: "T".into(),
        }));
        let boolean = interner.primitive(PrimitiveType::Bool);
        let integer = interner.primitive(PrimitiveType::I32);
        let template = interner.intern(Type::Tuple(vec![own, other, external]));
        let expected = interner.intern(Type::Tuple(vec![boolean, other, external]));
        let names = HashMap::from([("T".into(), integer)]);
        let parameters = HashMap::from([(etas_hir::SymbolId(31), boolean)]);
        assert_eq!(
            TypeSubstitutionEngine::materializing(&mut interner, &names, None)
                .with_source_parameters(&parameters)
                .substitute(template),
            Ok(expected)
        );
    }

    #[test]
    fn relocation_uses_scope_overrides_without_copying_base_declarations() {
        let mut source = TypeStore::new();
        let binder = source.intern(Type::Named(NamedTypeRef {
            name: "T".into(),
            source_parameter: None,
        }));
        let declaration = source.intern(Type::Named(NamedTypeRef {
            name: "U".into(),
            source_parameter: None,
        }));
        let tuple = source.intern(Type::Tuple(vec![binder, declaration]));
        let mut target = TypeInterner::new();
        let boolean = target.primitive(PrimitiveType::Bool);
        let integer = target.primitive(PrimitiveType::I32);
        let base = HashMap::from([(declaration, integer)]);
        let scoped = HashMap::from([(binder, boolean)]);
        let names = HashMap::new();
        let mapped = TypeSubstitutionEngine::relocating_materialized_with_overrides(
            super::TypeRelocationMaterializationInput {
                source: &source,
                target: &mut target,
                declaration_types: &base,
                effect_names: &names,
            },
            &scoped,
        )
        .substitute(tuple)
        .unwrap();
        assert_eq!(
            target.store().get(mapped),
            Some(&Type::Tuple(vec![boolean, integer]))
        );
        assert_eq!(base, HashMap::from([(declaration, integer)]));
    }

    #[test]
    fn relocation_budget_is_shared_across_engines_and_bounds_edges() {
        let mut source = TypeStore::new();
        let boolean = source.intern(Type::Primitive(PrimitiveType::Bool));
        let tuple = source.intern(Type::Tuple(vec![boolean, boolean]));
        let declarations = HashMap::new();
        let names = HashMap::new();
        let budget = super::TypeSubstitutionBudget::new(2, 2, None);
        let mut target = TypeInterner::new();
        let mut engine = TypeSubstitutionEngine::relocating_materialized(
            super::TypeRelocationMaterializationInput {
                source: &source,
                target: &mut target,
                declaration_types: &declarations,
                effect_names: &names,
            },
        )
        .with_budget(&budget);
        assert!(engine.substitute(tuple).is_ok());
        let mut target = TypeInterner::new();
        let mut another = TypeSubstitutionEngine::relocating_materialized(
            super::TypeRelocationMaterializationInput {
                source: &source,
                target: &mut target,
                declaration_types: &declarations,
                effect_names: &names,
            },
        )
        .with_budget(&budget);
        assert_eq!(
            another.substitute(boolean),
            Err(TypeSubstitutionError::WorkLimit {
                resource: "nodes",
                limit: 2
            })
        );
        let edge_budget = super::TypeSubstitutionBudget::new(10, 1, None);
        let mut target = TypeInterner::new();
        let mut limited = TypeSubstitutionEngine::relocating_materialized(
            super::TypeRelocationMaterializationInput {
                source: &source,
                target: &mut target,
                declaration_types: &declarations,
                effect_names: &names,
            },
        )
        .with_budget(&edge_budget);
        assert_eq!(
            limited.substitute(tuple),
            Err(TypeSubstitutionError::WorkLimit {
                resource: "edges",
                limit: 1
            })
        );
    }

    #[test]
    fn relocation_propagates_cancellation_without_returning_a_type() {
        struct Cancel;
        impl etas_utils::PipelineExecutionControl for Cancel {
            fn checkpoint(&self) -> Result<(), etas_utils::PipelineInterruption> {
                Err(etas_utils::PipelineInterruption {
                    kind: etas_utils::PipelineInterruptionKind::Cancelled,
                    reason: "cancel type relocation".into(),
                })
            }
        }
        let mut source = TypeStore::new();
        let boolean = source.intern(Type::Primitive(PrimitiveType::Bool));
        let declarations = HashMap::new();
        let names = HashMap::new();
        let budget = super::TypeSubstitutionBudget::new(10, 10, Some(&Cancel));
        let mut target = TypeInterner::new();
        let mut engine = TypeSubstitutionEngine::relocating_materialized(
            super::TypeRelocationMaterializationInput {
                source: &source,
                target: &mut target,
                declaration_types: &declarations,
                effect_names: &names,
            },
        )
        .with_budget(&budget);
        assert!(matches!(
            engine.substitute(boolean),
            Err(TypeSubstitutionError::Interrupted(_))
        ));
    }

    #[test]
    fn substitution_observes_cancellation_within_a_single_type_and_effect_row() {
        use std::sync::atomic::{AtomicUsize, Ordering};

        struct StopAfter(AtomicUsize);
        impl etas_utils::PipelineExecutionControl for StopAfter {
            fn checkpoint(&self) -> Result<(), etas_utils::PipelineInterruption> {
                if self.0.fetch_add(1, Ordering::SeqCst) >= 2 {
                    return Err(etas_utils::PipelineInterruption {
                        kind: etas_utils::PipelineInterruptionKind::Cancelled,
                        reason: "cancel substitution".into(),
                    });
                }
                Ok(())
            }
        }

        let mut interner = TypeInterner::new();
        let boolean = interner.primitive(PrimitiveType::Bool);
        let tuple = interner.intern(Type::Tuple(vec![boolean, boolean]));
        let names = HashMap::new();
        let control = StopAfter(AtomicUsize::new(0));
        let mut engine = TypeSubstitutionEngine::materializing(&mut interner, &names, None)
            .with_execution_control(Some(&control));
        assert!(matches!(
            engine.substitute(tuple),
            Err(TypeSubstitutionError::Interrupted(_))
        ));
        assert_eq!(control.0.load(Ordering::SeqCst), 3);

        let control = StopAfter(AtomicUsize::new(0));
        let mut engine = TypeSubstitutionEngine::materializing(&mut interner, &names, None)
            .with_execution_control(Some(&control));
        let row = crate::EffectRowRef {
            effects: vec![
                crate::EffectRef {
                    name: "A".into(),
                    args: vec![],
                },
                crate::EffectRef {
                    name: "B".into(),
                    args: vec![],
                },
            ],
            tail: None,
        };
        assert!(matches!(
            engine.substitute_effect_row(row),
            Err(TypeSubstitutionError::Interrupted(_))
        ));
        assert_eq!(control.0.load(Ordering::SeqCst), 3);
    }

    #[test]
    fn checked_parameter_substitution_preserves_identically_named_caller_binders() {
        let mut interner = TypeInterner::new();
        let callee = interner.intern(Type::Named(NamedTypeRef {
            source_parameter: Some(etas_hir::SymbolId(1)),
            name: "T".into(),
        }));
        let caller = interner.intern(Type::Named(NamedTypeRef {
            source_parameter: Some(etas_hir::SymbolId(2)),
            name: "T".into(),
        }));
        let concrete = interner.primitive(PrimitiveType::I32);
        let signature = interner.intern(Type::Tuple(vec![callee, caller]));
        let parameters = HashMap::from([(callee, concrete)]);
        let names = HashMap::new();
        let result = TypeSubstitutionEngine::materializing(&mut interner, &names, None)
            .with_type_parameters(&parameters)
            .substitute(signature)
            .unwrap();
        assert_eq!(
            interner.store().get(result),
            Some(&Type::Tuple(vec![concrete, caller]))
        );
    }

    #[test]
    fn existential_relocation_maps_spec_identity_and_type_arguments_together() {
        let mut source = TypeInterner::new();
        let argument = source.primitive(PrimitiveType::I32);
        let before = crate::CheckedSpecRef::Source(etas_hir::SymbolId(3));
        let after = crate::CheckedSpecRef::Source(etas_hir::SymbolId(9));
        let package = source.intern(Type::Existential {
            bounds: vec![crate::CheckedSpecBound {
                spec: before.clone(),
                args: vec![argument],
            }],
        });
        let mut target = TypeInterner::new();
        target.primitive(PrimitiveType::Bool);
        let expected = target.primitive(PrimitiveType::I32);
        let names = HashMap::new();
        let declarations = HashMap::new();
        let identities = HashMap::from([(before.clone(), after.clone())]);
        let relocated = TypeSubstitutionEngine::relocating_materialized(
            super::TypeRelocationMaterializationInput {
                source: source.store(),
                target: &mut target,
                declaration_types: &declarations,
                effect_names: &names,
            },
        )
        .with_spec_identities(&identities)
        .substitute(package)
        .unwrap();
        assert_eq!(
            target.store().get(relocated),
            Some(&Type::Existential {
                bounds: vec![crate::CheckedSpecBound {
                    spec: after,
                    args: vec![expected]
                }],
            })
        );
        assert_eq!(
            TypeSubstitutionEngine::relocating_materialized(
                super::TypeRelocationMaterializationInput {
                    source: source.store(),
                    target: &mut target,
                    declaration_types: &declarations,
                    effect_names: &names,
                }
            )
            .substitute(package),
            Err(TypeSubstitutionError::MissingSpecIdentity(before))
        );
    }
}
