//! Canonical checked objects: shared declaration/type data and disjoint module
//! bodies. Execution closures are assembled views of these objects, never
//! independently published copies of a checked program.
use super::{
    LibraryHirImage, LibraryHirImageError, decode_prepared_value, encode_prepared_value, error,
};
use crate::ModuleId;
use etas_hir::*;
use serde::{Deserialize, Serialize};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};

mod edges;
mod pages;
mod shared;
pub use edges::DependencyIndex;

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LibraryObjectIndex {
    pub compiler_version: String,
    // The authenticated envelope selects the shared object's type format.
    #[serde(skip)]
    paged: bool,
    #[serde(skip)]
    definition_proofs: bool,
    #[serde(skip)]
    pages: Option<BTreeMap<ModuleId, pages::Module>>,
    #[serde(skip)]
    shared: Option<shared::Directory>,
    pub dependencies: Arc<DependencyIndex>,
    pub declarations: BTreeMap<etas_code::DefinitionKey, HirItemId>,
    pub methods: BTreeMap<etas_code::MethodId, HirItemId>,
    pub definitions: BTreeMap<HirItemId, ModuleId>,
    pub modules: BTreeMap<ModuleId, Vec<String>>,
}
impl LibraryObjectIndex {
    pub fn encode(&self) -> Result<Vec<u8>, LibraryHirImageError> {
        if let Some(pages) = &self.pages {
            if let Some(shared) = &self.shared {
                let mut bytes = if self.definition_proofs {
                    b"ETASOBJ7"
                } else {
                    b"ETASOBJ6"
                }
                .to_vec();
                bytes.extend(encode_prepared_value(&(self, pages, shared))?);
                return Ok(bytes);
            }
            let mut bytes = b"ETASOBJ5".to_vec();
            bytes.extend(encode_prepared_value(&(self, pages))?);
            return Ok(bytes);
        }
        let mut bytes = if self.paged { b"ETASOBJ4" } else { b"ETASOBJ3" }.to_vec();
        bytes.extend(encode_prepared_value(self)?);
        Ok(bytes)
    }
    pub fn decode(bytes: &[u8]) -> Result<Self, LibraryHirImageError> {
        let (paged, payload) = match bytes.split_first_chunk::<8>() {
            Some((b"ETASOBJ7", payload))
            | Some((b"ETASOBJ6", payload))
            | Some((b"ETASOBJ5", payload)) => (true, payload),
            Some((b"ETASOBJ4", payload)) => (true, payload),
            Some((b"ETASOBJ3", payload)) => (false, payload),
            _ => return Err(error("incompatible checked object index")),
        };
        let definition_proofs = bytes.starts_with(b"ETASOBJ7");
        let shared_directory = definition_proofs || bytes.starts_with(b"ETASOBJ6");
        let mut index: Self = if bytes.starts_with(b"ETASOBJ5") || shared_directory {
            let (mut index, pages): (Self, BTreeMap<ModuleId, pages::Module>) = if shared_directory
            {
                let (mut index, pages, shared): (Self, _, shared::Directory) =
                    decode_prepared_value(payload)?;
                index.definition_proofs = definition_proofs;
                shared.validate(&index)?;
                index.shared = Some(shared);
                (index, pages)
            } else {
                decode_prepared_value(payload)?
            };
            for (id, module) in &pages {
                module.validate(*id, &index.definitions)?;
            }
            if pages.keys().ne(index.modules.keys())
                || pages.values().map(pages::Module::count).sum::<usize>()
                    != index.definitions.len()
            {
                return Err(error("incomplete installed definition page directory"));
            }
            index.pages = Some(pages);
            index
        } else {
            decode_prepared_value(payload)?
        };
        index.paged = paged;
        if index.compiler_version != crate::FRONTEND_COMPILER_VERSION {
            return Err(error("incompatible checked object compiler"));
        }
        Ok(index)
    }
    pub fn closure(&self, roots: impl IntoIterator<Item = HirItemId>) -> BTreeSet<HirItemId> {
        self.dependencies.execution_definitions(roots)
    }
    pub fn callable(&self, callable: &etas_code::CallableId) -> Option<HirItemId> {
        callable
            .as_declaration()
            .and_then(|key| self.declarations.get(key))
            .or_else(|| callable.as_method().and_then(|key| self.methods.get(key)))
            .copied()
    }
    /// Resolve executable identities without conflating value initializers with
    /// callables. A missing callable can be a consumer-provided spec witness.
    pub fn checked_roots<'a>(
        &self,
        requirements: &'a crate::StandardLibraryRequirements,
    ) -> Result<Option<BTreeSet<HirItemId>>, &'a str> {
        Ok(requirements
            .object_roots()?
            .map(|id| self.callable(&id))
            .chain(
                requirements
                    .source_value_roots
                    .iter()
                    .map(|key| self.declarations.get(key).copied()),
            )
            .collect())
    }
    /// Lowering invokes the checked controller and implicit protocol flows
    /// without a source HIR call. Include every matching module fragment and
    /// every dynamically selectable SDK tool or agent. Keep the entire
    /// catalog whenever a controller or protocol cannot be resolved.
    pub fn add_agent_roots(
        &self,
        program: &crate::CheckedProgramData,
        protocols: &[&[&str]],
        roots: &mut BTreeSet<HirItemId>,
    ) -> bool {
        use etas_code::DefinitionKind::{Agent, Tool};
        if !self.paged {
            return false;
        }
        for controller in program.types.agent_controllers.values() {
            for target in [controller.step.target, controller.invoke.target] {
                let Some(item) = program
                    .std_registry
                    .body_binding(target)
                    .and_then(|binding| self.callable(&binding.callable))
                else {
                    return false;
                };
                roots.insert(item);
            }
        }
        let mut modules = BTreeSet::new();
        for &protocol in protocols {
            let matched = self
                .modules
                .iter()
                .filter_map(|(id, path)| (path.as_slice() == protocol).then_some(*id));
            let mut matched = matched.peekable();
            if matched.peek().is_none() {
                return false;
            }
            modules.extend(matched);
        }
        roots.extend(
            self.definitions
                .iter()
                .filter_map(|(item, module)| modules.contains(module).then_some(*item)),
        );
        roots.extend(
            self.declarations
                .iter()
                .filter_map(|(key, item)| matches!(key.kind(), Agent | Tool).then_some(*item)),
        );
        roots.extend(self.methods.iter().filter_map(|(key, item)| {
            matches!(key.implementation().subject().kind(), Agent | Tool).then_some(*item)
        }));
        true
    }

    pub fn selected_modules(&self, definitions: &BTreeSet<HirItemId>) -> BTreeSet<ModuleId> {
        definitions
            .iter()
            .map(|item| self.definitions[item])
            .collect()
    }
}

/// The consumer of a one-shot view has already traversed the authenticated
/// index. Reusable images also need an independent graph for later queries.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ObjectUse {
    Reusable,
    SingleCompilation,
}

pub struct LibraryObjectArchive {
    pub index: LibraryObjectIndex,
    pub shared: Vec<u8>,
    pub modules: BTreeMap<ModuleId, Vec<u8>>,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
enum Body {
    Flow(HirFlowBody),
    Tool(HirToolBody),
    Agent(HirAgentBody),
    Value(Option<HirExprId>),
}
// Borrow encoded bodies from the module until a selected definition is decoded.
#[derive(Serialize, Deserialize)]
struct ModuleObject<Bytes> {
    source_map: SourceMap,
    bodies: BTreeMap<HirItemId, Bytes>,
}
#[cfg(test)]
struct BodyBytes(Vec<u8>);
#[cfg(test)]
impl Serialize for BodyBytes {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_bytes(&self.0)
    }
}
#[derive(Default, Serialize, Deserialize)]
struct ModuleBodies {
    kernel: Option<crate::kernels::ArithmeticBody>,
    annotations: Vec<HirAnnotation>,
    defaults: BTreeMap<
        etas_code::descriptor::ParameterDefaultInfo,
        crate::code::parameter_defaults::ParameterDefaultUnit,
    >,
    bodies: BTreeMap<HirItemId, Body>,
    exprs: Vec<(HirExprId, HirExpr)>,
    blocks: Vec<(HirBlockId, HirBlock)>,
    stmts: Vec<(HirStmtId, HirStmt)>,
    pats: Vec<(HirPatId, HirPat)>,
    arms: Vec<(HirHandlerArmId, HirHandlerArm)>,
    scopes: Vec<Scope>,
    source_map: SourceMap,
    types: etas_types::TypeFacts,
    effects: etas_effects::EffectFacts,
}

fn owner(index: &HirTreeIndex, node: HirOwner) -> Option<HirItemId> {
    match node {
        HirOwner::Item(item) => Some(item),
        HirOwner::Body(body) => index
            .body_owner
            .get(&body)
            .and_then(|owner_| owner(index, *owner_)),
        HirOwner::Expr(expr) => index.expr_item.get(&expr).copied(),
        HirOwner::Stmt(stmt) => index.stmt_item.get(&stmt).copied(),
        HirOwner::Block(block) => index
            .block_owner
            .get(&block)
            .and_then(|owner_| owner(index, owner_)),
        HirOwner::HandlerArm(arm) => index
            .handler_arm_owner
            .get(&arm)
            .and_then(|owner_| owner(index, *owner_)),
        HirOwner::Pattern(pat) => index
            .pat_owner
            .get(&pat)
            .and_then(|owner_| owner(index, owner_)),
        HirOwner::Module(_) => None,
    }
}
fn unit_owner(unit: &etas_effects::EffectUnit) -> HirItemId {
    match unit {
        etas_effects::EffectUnit::Item(item) => *item,
        etas_effects::EffectUnit::ParameterDefault { owner, .. }
        | etas_effects::EffectUnit::AnonymousFlow { owner, .. }
        | etas_effects::EffectUnit::HandlerArm { owner, .. } => *owner,
    }
}

macro_rules! type_expressions {
    ($apply:ident) => {
        $apply!(
            declared_call_arguments,
            existential_packs,
            checked_method_calls,
            bound_method_values,
            agent_method_calls,
            source_flow_calls,
            library_flow_calls,
            std_intrinsic_calls,
            action_calls,
            expr_types,
            reflections,
            definition_operations,
            agent_inferences,
            agent_controllers,
            task_owners,
            expr_memory_places,
            field_projections,
            index_facts,
            slice_facts,
            checked_index_errors,
            generic_instantiations,
            try_facts
        );
    };
}
macro_rules! effect_expressions {
    ($apply:ident) => {
        $apply!(
            handled_body_requests,
            native_call_targets,
            contract_method_calls,
            source_call_arguments,
            dynamic_call_sources,
            iteration_call_sources,
            metadata_call_targets,
            generic_effect_rows,
            expr_effects,
            handler_values,
            handle_applications,
            performed_actions,
            try_captures,
            latent_effects,
            std_callable_values,
            std_action_calls,
            task_calls,
            continuation_transfers
        );
    };
}

impl LibraryHirImage {
    pub fn checked_objects(&self) -> Result<LibraryObjectArchive, LibraryHirImageError> {
        let revision = HirRevision::from_shared_program(self.program.clone())
            .map_err(|e| error(format!("{e:?}")))?;
        let tree = revision.index();
        let mut common = self.declaration_image(&revision);
        let mut program = Arc::unwrap_or_clone(common.program);
        let definitions = self
            .program
            .items
            .iter()
            .map(|(id, item)| (id, self.module_index.by_source[&item.span().source]))
            .collect::<BTreeMap<_, _>>();
        let mut index = LibraryObjectIndex {
            pages: None,
            shared: None,
            compiler_version: self.compiler_version.clone(),
            paged: true,
            definition_proofs: true,
            dependencies: Arc::new(
                DependencyIndex::build(&self.semantic_dependencies).map_err(error)?,
            ),
            declarations: self.declarations.clone(),
            methods: self.methods.clone(),
            definitions,
            modules: self
                .module_index
                .modules
                .iter()
                .map(|(id, module)| (id, module.path.segments.clone()))
                .collect(),
        };
        let mut parts = index
            .definitions
            .keys()
            .map(|id| (*id, ModuleBodies::default()))
            .collect::<BTreeMap<_, _>>();
        for (owner, annotations) in &self.program.item_annotations {
            parts.get_mut(owner).unwrap().annotations = annotations.clone();
        }
        for (info, unit) in &self.parameter_defaults {
            parts
                .get_mut(&unit.owner)
                .unwrap()
                .defaults
                .insert(info.clone(), unit.clone());
        }
        for (id, kernel) in self.kernels.iter() {
            parts.get_mut(id).expect("kernel owning definition").kernel = Some(kernel.clone());
        }
        for (id, item) in self.program.items.iter() {
            let body = match item {
                HirItem::Flow(flow) if flow.body.as_block().is_some() => {
                    Some(Body::Flow(flow.body))
                }
                HirItem::Tool(tool) => Some(Body::Tool(tool.body.clone())),
                HirItem::Agent(agent) => Some(Body::Agent(agent.body.clone())),
                HirItem::TopLevelLet(value) => Some(Body::Value(value.value)),
                _ => None,
            };
            if let Some(body) = body {
                parts.get_mut(&id).unwrap().bodies.insert(id, body);
            }
        }
        macro_rules! nodes {
            ($field:ident, $target:ident, $node:ident) => {
                for (id, value) in self.program.$field.iter() {
                    if program.$field.get(id).is_none() {
                        match owner(tree, HirOwner::$node(id)) {
                            Some(item) => parts
                                .get_mut(&item)
                                .unwrap()
                                .$target
                                .push((id, value.clone())),
                            None => program.$field.extend_linked([(id, value.clone())]),
                        }
                    }
                }
            };
        }
        nodes!(exprs, exprs, Expr);
        nodes!(blocks, blocks, Block);
        nodes!(stmts, stmts, Stmt);
        nodes!(pats, pats, Pattern);
        nodes!(handler_arms, arms, HandlerArm);
        for scope in self.program.scopes.iter() {
            if program.scopes.get(scope.id).is_none() {
                let item = match scope.owner {
                    ScopeOwner::Block(block) => owner(tree, HirOwner::Block(block)),
                    ScopeOwner::Lambda(expr)
                    | ScopeOwner::Handler(expr)
                    | ScopeOwner::MatchArm(expr) => owner(tree, HirOwner::Expr(expr)),
                    ScopeOwner::Item(item) => Some(item),
                    ScopeOwner::Module(_) => None,
                };
                match item {
                    Some(item) => parts.get_mut(&item).unwrap().scopes.push(scope.clone()),
                    None => program.scopes.extend_linked([scope.clone()]),
                }
            }
        }
        macro_rules! source_nodes {
            ($field:ident, $arena:ident, $node:ident) => {
                for (id, origin) in &self.program.source_map.$field {
                    if !program.source_map.$field.contains_key(id) {
                        match owner(tree, HirOwner::$node(*id)) {
                            Some(item) => {
                                parts
                                    .get_mut(&item)
                                    .unwrap()
                                    .source_map
                                    .$field
                                    .insert(*id, origin.clone());
                            }
                            None => {
                                program.source_map.$field.insert(*id, origin.clone());
                            }
                        }
                    }
                }
            };
        }
        source_nodes!(expr_sources, exprs, Expr);
        source_nodes!(block_sources, blocks, Block);
        source_nodes!(stmt_sources, stmts, Stmt);
        source_nodes!(pat_sources, pats, Pattern);
        source_nodes!(handler_arm_sources, handler_arms, HandlerArm);
        for (id, references) in &self.program.source_map.syntax_to_hir {
            for reference in references {
                if program
                    .source_map
                    .syntax_to_hir
                    .get(id)
                    .is_some_and(|refs| refs.contains(reference))
                {
                    continue;
                }
                let owning = match reference {
                    HirNodeRef::Expr(id) => owner(tree, HirOwner::Expr(*id)),
                    HirNodeRef::Block(id) => owner(tree, HirOwner::Block(*id)),
                    HirNodeRef::Stmt(id) => owner(tree, HirOwner::Stmt(*id)),
                    HirNodeRef::Pat(id) => owner(tree, HirOwner::Pattern(*id)),
                    HirNodeRef::HandlerArm(id) => owner(tree, HirOwner::HandlerArm(*id)),
                    _ => None,
                };
                let map = match owning {
                    Some(item) => &mut parts.get_mut(&item).unwrap().source_map,
                    None => &mut program.source_map,
                };
                map.syntax_to_hir.entry(*id).or_default().push(*reference);
            }
        }
        let types = Arc::make_mut(&mut common.types);
        macro_rules! type_exprs { ($($field:ident),*) => {$(
            for (id, value) in std::mem::take(&mut types.$field) {
                if program.exprs.get(id).is_none() && let Some(item) = tree.expr_item.get(&id) {
                    parts.get_mut(&*item).unwrap().types.$field.insert(id, value);
                } else { types.$field.insert(id, value); }
            }
        )*}; }
        type_expressions!(type_exprs);
        macro_rules! type_nodes {
            ($field:ident, $arena:ident, $kind:ident) => {
                for (id, value) in std::mem::take(&mut types.$field) {
                    if program.$arena.get(id).is_none()
                        && let Some(item) = owner(tree, HirOwner::$kind(id))
                    {
                        parts.get_mut(&item).unwrap().types.$field.insert(id, value);
                    } else {
                        types.$field.insert(id, value);
                    }
                }
            };
        }
        type_nodes!(stmt_types, stmts, Stmt);
        type_nodes!(pattern_types, pats, Pattern);
        type_nodes!(handler_actions, handler_arms, HandlerArm);
        type_nodes!(deferred_handler_instantiations, handler_arms, HandlerArm);
        for id in std::mem::take(&mut types.trusted_literals) {
            if program.exprs.get(id).is_none()
                && let Some(item) = tree.expr_item.get(&id)
            {
                parts
                    .get_mut(&*item)
                    .unwrap()
                    .types
                    .trusted_literals
                    .insert(id);
            } else {
                types.trusted_literals.insert(id);
            }
        }
        macro_rules! type_items { ($($field:ident),*) => {$(
            for (id, value) in std::mem::take(&mut types.$field) { parts.get_mut(&id).unwrap().types.$field.insert(id, value); }
        )*}; }
        type_items!(body_type_dependencies, body_spec_dependencies);
        let effects = Arc::make_mut(&mut common.effects);
        macro_rules! effect_exprs { ($($field:ident),*) => {$(
            for (id, value) in std::mem::take(&mut effects.$field) {
                if program.exprs.get(id).is_none() && let Some(item) = tree.expr_item.get(&id) {
                    parts.get_mut(&*item).unwrap().effects.$field.insert(id, value);
                } else { effects.$field.insert(id, value); }
            }
        )*}; }
        effect_expressions!(effect_exprs);
        macro_rules! effect_nodes {
            ($field:ident, $arena:ident, $kind:ident) => {
                for (id, value) in std::mem::take(&mut effects.$field) {
                    if program.$arena.get(id).is_none()
                        && let Some(item) = owner(tree, HirOwner::$kind(id))
                    {
                        parts
                            .get_mut(&item)
                            .unwrap()
                            .effects
                            .$field
                            .insert(id, value);
                    } else {
                        effects.$field.insert(id, value);
                    }
                }
            };
        }
        effect_nodes!(stmt_effects, stmts, Stmt);
        effect_nodes!(handler_action_effects, handler_arms, HandlerArm);
        for (id, value) in std::mem::take(&mut effects.item_effects) {
            parts
                .get_mut(&id)
                .unwrap()
                .effects
                .item_effects
                .insert(id, value);
        }
        for (id, value) in std::mem::take(&mut effects.unit_effects) {
            parts
                .get_mut(&unit_owner(&id))
                .unwrap()
                .effects
                .unit_effects
                .insert(id, value);
        }
        for (id, value) in std::mem::take(&mut effects.suspension) {
            parts
                .get_mut(&unit_owner(&id))
                .unwrap()
                .effects
                .suspension
                .insert(id, value);
        }
        for (id, value) in std::mem::take(&mut effects.parameter_projections) {
            parts
                .get_mut(&value.owner)
                .unwrap()
                .effects
                .parameter_projections
                .insert(id, value);
        }
        for (id, value) in std::mem::take(&mut effects.frozen_callable_graphs) {
            parts
                .get_mut(&value.owner)
                .unwrap()
                .effects
                .frozen_callable_graphs
                .insert(id, value);
        }
        // Resolve captured values through their checked environment ownership.
        let environments = std::mem::take(&mut effects.callable_environments);
        for (id, value) in std::mem::take(&mut effects.captured_callables) {
            parts
                .get_mut(&environments[&id.environment].owner)
                .unwrap()
                .effects
                .captured_callables
                .insert(id, value);
        }
        for (id, value) in std::mem::take(&mut effects.callable_references) {
            let item = id
                .environment
                .map_or(id.owner, |id| environments[&id].owner);
            parts
                .get_mut(&item)
                .unwrap()
                .effects
                .callable_references
                .insert(id, value);
        }
        for (id, value) in std::mem::take(&mut effects.metadata_callables) {
            if let Some(environment) = id.environment {
                parts
                    .get_mut(&environments[&environment].owner)
                    .unwrap()
                    .effects
                    .metadata_callables
                    .insert(id, value);
            } else {
                effects.metadata_callables.insert(id, value);
            }
        }
        for (id, value) in environments {
            parts
                .get_mut(&value.owner)
                .unwrap()
                .effects
                .callable_environments
                .insert(id, value);
        }
        for value in std::mem::take(&mut effects.public_contracts) {
            parts
                .get_mut(&value.item)
                .unwrap()
                .effects
                .public_contracts
                .push(value);
        }
        shared::split_proofs(&program, effects, &mut parts);
        // A selected page carries only syntax nodes needed by its own
        // source references and their ancestors. The shared declaration
        // source map already carries the common prefix of these chains.
        let mut modules = index
            .modules
            .keys()
            .map(|id| (*id, id.0.to_le_bytes().to_vec()))
            .collect::<BTreeMap<_, _>>();
        let mut pages = index
            .modules
            .keys()
            .map(|id| (*id, pages::Module::empty()))
            .collect::<BTreeMap<_, _>>();
        let mut compressor = zstd::bulk::Compressor::new(1).map_err(error)?;
        for map in std::iter::once(&mut program.source_map)
            .chain(parts.values_mut().map(|body| &mut body.source_map))
        {
            for &first in map.syntax_to_hir.keys() {
                let mut next = Some(first);
                while let Some(id) = next {
                    let Some(node) = self.program.source_map.syntax_nodes.get(&id) else {
                        break;
                    };
                    if map.syntax_nodes.insert(id, *node).is_some() {
                        break;
                    }
                    next = node.parent;
                }
            }
        }
        for (item, mut body) in parts {
            body.source_map
                .syntax_nodes
                .retain(|id, _| !program.source_map.syntax_nodes.contains_key(id));
            let module = index.definitions[&item];
            pages.get_mut(&module).unwrap().append(
                modules.get_mut(&module).unwrap(),
                &mut compressor,
                item,
                &body,
            )?;
        }
        common.program = Arc::new(program);
        index.pages = Some(pages);
        let (directory, shared) = shared::encode(common)?;
        index.shared = Some(directory);
        Ok(LibraryObjectArchive {
            shared,
            index,
            modules,
        })
    }

    pub fn from_checked_objects(
        shared: impl AsRef<[u8]>,
        index: &LibraryObjectIndex,
        modules: impl IntoIterator<Item = impl AsRef<[u8]>>,
        definitions: &BTreeSet<HirItemId>,
        profile: &etas_utils::ProfileHandle,
    ) -> Result<Self, LibraryHirImageError> {
        Self::from_verified_objects(
            shared,
            index,
            modules.into_iter().map(Ok::<_, String>),
            definitions,
            profile,
        )
    }

    /// The driver authenticates each canonical object against this revision
    /// before handing it to the reader. Consume one module at a time so the
    /// installed image never retains the complete encoded module set.
    pub fn from_verified_objects(
        shared: impl AsRef<[u8]>,
        index: &LibraryObjectIndex,
        modules: impl IntoIterator<Item = Result<impl AsRef<[u8]>, impl std::fmt::Display>>,
        definitions: &BTreeSet<HirItemId>,
        profile: &etas_utils::ProfileHandle,
    ) -> Result<Self, LibraryHirImageError> {
        Self::from_verified_objects_for(
            shared,
            index,
            modules,
            definitions,
            profile,
            ObjectUse::Reusable,
        )
    }

    pub fn from_verified_objects_for(
        shared: impl AsRef<[u8]>,
        index: &LibraryObjectIndex,
        modules: impl IntoIterator<Item = Result<impl AsRef<[u8]>, impl std::fmt::Display>>,
        definitions: &BTreeSet<HirItemId>,
        profile: &etas_utils::ProfileHandle,
        usage: ObjectUse,
    ) -> Result<Self, LibraryHirImageError> {
        let image = {
            let _phase = profile.span("std.decode_shared_object", "std");
            if let Some(directory) = &index.shared {
                directory
                    .load(
                        std::io::Cursor::new(shared.as_ref()),
                        index,
                        definitions,
                        profile,
                    )?
                    .0
            } else if index.paged {
                let (size, payload) = shared
                    .as_ref()
                    .strip_prefix(if index.pages.is_some() {
                        b"ETASSHR5"
                    } else {
                        b"ETASSHR4"
                    })
                    .and_then(|payload| payload.split_first_chunk::<4>())
                    .ok_or_else(|| error("missing installed SDK type directory"))?;
                let (pages, metadata) = payload
                    .split_at_checked(u32::from_le_bytes(*size) as usize)
                    .ok_or_else(|| error("truncated installed SDK type directory"))?;
                let (layouts, metadata) = if index.pages.is_some() {
                    let (size, payload) = metadata
                        .split_first_chunk::<4>()
                        .ok_or_else(|| error("missing installed SDK layout directory"))?;
                    let (layouts, tail) = payload
                        .split_at_checked(u32::from_le_bytes(*size) as usize)
                        .ok_or_else(|| error("truncated installed SDK layout directory"))?;
                    (Some(layouts), tail)
                } else {
                    (None, metadata)
                };
                let mut image = Self::decode_prepared(metadata)?;
                if !image.type_store.is_empty() {
                    return Err(error("unexpected inline type store in paged SDK"));
                }
                let _types = profile.span("std.open_type_pages", "std");
                image.type_store =
                    Arc::new(etas_types::TypeStore::from_sdk_pages(pages, profile).map_err(error)?);
                if let Some(layouts) = layouts {
                    let facts = Arc::make_mut(&mut image.types);
                    if !facts.enum_layouts.is_empty() {
                        return Err(error("unexpected inline enum layouts in paged SDK"));
                    }
                    facts.enum_layouts = etas_types::facts::EnumLayouts::from_sdk_pages(
                        layouts,
                        image.type_store.len(),
                        profile,
                    )
                    .map_err(error)?;
                }
                image
            } else {
                Self::decode_prepared(shared.as_ref())?
            }
        };
        // The decoder owns its result. Let callers move the verified buffers
        // in and retire the last pack reference before building HIR indices.
        drop(shared);
        Self::attach_definitions(image, index, modules, definitions, profile, usage)
    }

    fn attach_definitions(
        mut image: Self,
        index: &LibraryObjectIndex,
        modules: impl IntoIterator<Item = Result<impl AsRef<[u8]>, impl std::fmt::Display>>,
        definitions: &BTreeSet<HirItemId>,
        profile: &etas_utils::ProfileHandle,
        usage: ObjectUse,
    ) -> Result<Self, LibraryHirImageError> {
        image.declarations = index.declarations.clone();
        image.methods = index.methods.clone();
        let program = Arc::make_mut(&mut image.program);
        let types = Arc::make_mut(&mut image.types);
        let effects = Arc::make_mut(&mut image.effects);
        let mut nodes = ModuleBodies::default();
        let _body = profile.span("std.decode_definition_objects", "std");
        let mut loaded = BTreeSet::new();
        let mut decompressor = zstd::bulk::Decompressor::new().map_err(error)?;
        let mut peak_bytes = 0;
        for payload in modules {
            let payload = payload.map_err(error)?;
            let size = payload.as_ref().len();
            let _lease = etas_utils::CompilerExecutor::current_budget()
                .map(|b| b.reserve_batch_for(etas_utils::compiler_memory::Owner::Sdk, size, 1));
            peak_bytes = peak_bytes.max(size);
            let directory = match &index.pages {
                Some(pages) => {
                    let header = payload
                        .as_ref()
                        .first_chunk::<4>()
                        .ok_or_else(|| error("missing installed module ID"))?;
                    let id = ModuleId(u32::from_le_bytes(*header));
                    Some(
                        pages
                            .get(&id)
                            .ok_or_else(|| error("unknown installed module ID"))?,
                    )
                }
                None => None,
            };
            let object: ModuleObject<&[u8]> = match directory {
                Some(module) => module.selected(payload.as_ref(), definitions)?,
                None => decode_prepared_value(payload.as_ref())?,
            };
            program
                .source_map
                .syntax_nodes
                .extend(object.source_map.syntax_nodes);
            for (item, payload) in object.bodies {
                if !definitions.contains(&item) {
                    continue;
                }
                if !loaded.insert(item) {
                    return Err(error("duplicate installed definition page"));
                }
                let body = match directory {
                    Some(module) => module.decode(item, payload, &mut decompressor)?,
                    None => decode_prepared_value(payload)?,
                };
                if !body.annotations.is_empty() {
                    program.item_annotations.insert(item, body.annotations);
                }
                for (info, unit) in body.defaults {
                    program
                        .parameter_defaults
                        .insert(unit.parameter, unit.expression);
                    if info.injected {
                        program.parameter_injections.insert(unit.parameter);
                    }
                    image.parameter_defaults.insert(info, unit);
                }
                if let Some(kernel) = body.kernel {
                    Arc::make_mut(&mut image.kernels).insert(item, kernel);
                }
                for (id, value) in body.bodies {
                    match (&mut program.items[id], value) {
                        (HirItem::Flow(flow), Body::Flow(body)) => flow.body = body,
                        (HirItem::Tool(tool), Body::Tool(body)) => tool.body = body,
                        (HirItem::Agent(agent), Body::Agent(body)) => agent.body = body,
                        (HirItem::TopLevelLet(value), Body::Value(body)) => value.value = body,
                        _ => unreachable!("checked body declaration kind"),
                    }
                }
                nodes.exprs.extend(body.exprs);
                nodes.blocks.extend(body.blocks);
                nodes.stmts.extend(body.stmts);
                nodes.pats.extend(body.pats);
                nodes.arms.extend(body.arms);
                nodes.scopes.extend(body.scopes);
                program
                    .source_map
                    .expr_sources
                    .extend(body.source_map.expr_sources);
                program
                    .source_map
                    .block_sources
                    .extend(body.source_map.block_sources);
                program
                    .source_map
                    .stmt_sources
                    .extend(body.source_map.stmt_sources);
                program
                    .source_map
                    .pat_sources
                    .extend(body.source_map.pat_sources);
                program
                    .source_map
                    .handler_arm_sources
                    .extend(body.source_map.handler_arm_sources);
                program
                    .source_map
                    .syntax_nodes
                    .extend(body.source_map.syntax_nodes);
                for (id, refs) in body.source_map.syntax_to_hir {
                    program
                        .source_map
                        .syntax_to_hir
                        .entry(id)
                        .or_default()
                        .extend(refs);
                }
                macro_rules! type_exprs { ($($field:ident),*) => {$(types.$field.extend(body.types.$field);)*}; }
                type_expressions!(type_exprs);
                types.stmt_types.extend(body.types.stmt_types);
                types.pattern_types.extend(body.types.pattern_types);
                types.handler_actions.extend(body.types.handler_actions);
                types
                    .deferred_handler_instantiations
                    .extend(body.types.deferred_handler_instantiations);
                // The authenticated index has already selected this closure.
                // Only reusable images publish a graph or per-body deltas.
                if usage == ObjectUse::Reusable {
                    types
                        .body_type_dependencies
                        .extend(body.types.body_type_dependencies);
                    types
                        .body_spec_dependencies
                        .extend(body.types.body_spec_dependencies);
                }
                types.trusted_literals.extend(body.types.trusted_literals);
                macro_rules! effect_exprs { ($($field:ident),*) => {$(effects.$field.extend(body.effects.$field);)*}; }
                effect_expressions!(effect_exprs);
                effects.stmt_effects.extend(body.effects.stmt_effects);
                effects
                    .handler_action_effects
                    .extend(body.effects.handler_action_effects);
                if index.definition_proofs {
                    effects
                        .requirements
                        .items
                        .extend(body.effects.requirements.items);
                    effects
                        .interpreter_support
                        .items
                        .extend(body.effects.interpreter_support.items);
                    effects
                        .requirements
                        .symbols
                        .extend(body.effects.requirements.symbols);
                    effects.symbol_effects.extend(body.effects.symbol_effects);
                    effects
                        .inferred_parameter_effects
                        .extend(body.effects.inferred_parameter_effects);
                }
                effects.item_effects.extend(body.effects.item_effects);
                effects.unit_effects.extend(body.effects.unit_effects);
                effects.suspension.extend(body.effects.suspension);
                effects
                    .parameter_projections
                    .extend(body.effects.parameter_projections);
                effects
                    .frozen_callable_graphs
                    .extend(body.effects.frozen_callable_graphs);
                effects
                    .captured_callables
                    .extend(body.effects.captured_callables);
                effects
                    .callable_references
                    .extend(body.effects.callable_references);
                effects
                    .metadata_callables
                    .extend(body.effects.metadata_callables);
                effects
                    .callable_environments
                    .extend(body.effects.callable_environments);
                effects
                    .public_contracts
                    .extend(body.effects.public_contracts);
            }
        }
        if loaded.len() != definitions.len() {
            return Err(error("missing installed definition page"));
        }
        profile.counter("std.definition_pages.peak_encoded_bytes", peak_bytes as u64);
        profile.counter("std.decoded_definition_pages", loaded.len() as u64);
        profile.counter(
            "std.definition_pages.embedded_proofs",
            if index.definition_proofs {
                loaded.len() as u64
            } else {
                0
            },
        );
        program.exprs.extend_linked(nodes.exprs);
        program.blocks.extend_linked(nodes.blocks);
        program.stmts.extend_linked(nodes.stmts);
        program.pats.extend_linked(nodes.pats);
        program.handler_arms.extend_linked(nodes.arms);
        program.scopes.extend_linked(nodes.scopes);
        drop(_body);
        let _view = profile.span("std.link_checked_view", "std");
        let mut image = image.into_execution_slice(definitions);
        if usage == ObjectUse::Reusable {
            image.semantic_dependencies = Arc::new(index.dependencies.project(definitions));
        }
        profile.counter(
            "std.retained_dependency_rows",
            image.semantic_dependencies.edges.len() as u64,
        );
        Ok(image)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checked_module_borrows_encoded_bodies_until_selection() {
        let id = HirItemId(7);
        let module = ModuleObject {
            source_map: SourceMap::default(),
            bodies: BTreeMap::from([(id, BodyBytes(vec![2, 3, 5, 7]))]),
        };
        let mut encoded = encode_prepared_value(&module).unwrap();
        let view: ModuleObject<&[u8]> = decode_prepared_value(&encoded).unwrap();
        let body = view.bodies[&id];
        assert_eq!(body, [2, 3, 5, 7]);
        assert!(encoded.as_ptr_range().contains(&body.as_ptr()));
        encoded.push(0);
        assert!(decode_prepared_value::<ModuleObject<&[u8]>>(&encoded).is_err());
    }
}
