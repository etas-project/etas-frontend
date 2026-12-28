//! Projection of a checked revision onto the installed SDK. Imports make
//! interfaces visible. Only value uses and checked operations select bodies.
use crate::{CheckedProgramData, code::definition::DefinitionCatalog};
use etas_code::{CallableId, DefinitionKey, MethodId};
use etas_hir::{HirExpr, ResolveResult, SymbolDef, SymbolId};
use etas_std::{StdDecl, StdSymbolId};
use etas_types::{DefaultArgument, ParameterDefaultRef, method::MethodTarget};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::{Arc, OnceLock, Weak},
};

/// These operations can select additional definitions at run time. They need
/// more than an ordinary closure of statically known SDK call targets.
#[derive(Clone, Copy, Debug, PartialEq, Eq, etas_core::RetainedSize)]
pub enum StandardLibraryCatalogReason {
    Reflection,
    AgentOrTool,
    DefinitionOperation,
    Action,
    ImplicitTarget,
}

#[derive(Debug, etas_core::RetainedSize)]
pub struct StandardLibraryRequirements {
    /// Resolved imports, including unused declarations and signature-only types.
    pub interface_symbols: BTreeMap<SymbolId, StdSymbolId>,
    pub referenced_symbols: BTreeSet<StdSymbolId>,
    /// Non-overloaded imports used as functions, including first-class values.
    pub aliases: BTreeMap<StdSymbolId, CallableId>,
    pub required_methods: BTreeSet<MethodId>,
    /// Consumer-visible calls. Generic witnesses invoked inside SDK bodies
    /// select additional objects but have no direct caller ABI.
    pub executable_roots: BTreeSet<CallableId>,
    /// Checked initializers have no caller ABI. Resolve them against the same
    /// declaration index as callable roots when selecting executable objects.
    pub source_value_roots: BTreeSet<DefinitionKey>,
    pub generic_witnesses: Result<BTreeSet<MethodId>, String>,
    pub catalog_reason: Option<StandardLibraryCatalogReason>,
}

#[derive(Debug, Default)]
pub(crate) struct RequirementsCache(OnceLock<StandardLibraryRequirements>);

impl etas_core::memory::RetainedSize for RequirementsCache {
    fn visit_retained<'a>(&'a self, visitor: &mut etas_core::memory::MemoryVisitor<'a>) {
        if let Some(facts) = self.0.get() {
            facts.visit_retained(visitor);
        }
    }
}

/// Type-driven dependencies are used before Effect inference to select public
/// behavior. Reuse them for linking only if the same HIR and type owners are
/// still current after refinement. Weak keys do not keep old revisions alive.
pub(crate) struct PreparedRequirements {
    hir: Weak<etas_hir::HirTreeIndex>,
    types: Weak<etas_types::TypeFacts>,
    store: Weak<etas_types::TypeStore>,
    pub(crate) facts: StandardLibraryRequirements,
}

impl PreparedRequirements {
    pub(crate) fn new(
        hir: &etas_hir::HirRevision,
        types: &etas_types::TypeOutput,
        registry: &etas_std::StdRegistry,
        reachability: &crate::ReachabilityFacts,
    ) -> Self {
        Self {
            hir: Arc::downgrade(hir.shared_index()),
            types: Arc::downgrade(&types.facts),
            store: Arc::downgrade(&types.store),
            facts: StandardLibraryRequirements::from_types(
                hir,
                &types.facts,
                &types.store,
                registry,
                reachability,
            ),
        }
    }

    pub(crate) fn publish(self, program: &CheckedProgramData) {
        if self.hir.as_ptr() == Arc::as_ptr(program.hir.shared_index())
            && self.types.as_ptr() == Arc::as_ptr(&program.types)
            && self.store.as_ptr() == Arc::as_ptr(&program.type_store)
        {
            program
                .standard_requirements
                .0
                .get_or_init(|| self.facts.finish(program));
        }
    }
}

impl CheckedProgramData {
    /// This projection belongs to the checked call sites. ABI materialization
    /// appends type identities without changing those sites.
    pub fn standard_library_requirements(&self) -> &StandardLibraryRequirements {
        self.standard_requirements.0.get_or_init(|| {
            StandardLibraryRequirements::from_types(
                &self.hir,
                &self.types,
                &self.type_store,
                &self.std_registry,
                &self.reachability,
            )
            .finish(self)
        })
    }

    pub fn referenced_standard_methods(&self) -> BTreeSet<MethodId> {
        self.standard_library_requirements()
            .required_methods
            .clone()
    }

    pub fn referenced_standard_symbols(&self) -> BTreeSet<StdSymbolId> {
        self.standard_library_requirements()
            .referenced_symbols
            .clone()
    }

    pub fn requires_definition_catalog(&self) -> bool {
        // An archived executable can answer this without restoring call sites.
        !self.types.reflections.is_empty()
            || StandardLibraryRequirements::dynamic_catalog(&self.types).is_some()
    }

    pub fn requires_executable_standard_library(&self) -> bool {
        self.lowered_methods_sdk_required
            .unwrap_or_else(|| self.standard_library_requirements().requires_execution())
    }
}

impl StandardLibraryRequirements {
    /// Keep open-ended reflection, actions and definition operations on
    /// the complete catalog even if a model step is present in the same unit.
    pub fn has_closed_agent_roots(&self, program: &CheckedProgramData) -> bool {
        self.catalog_reason == Some(StandardLibraryCatalogReason::AgentOrTool)
            && program.types.definition_operations.is_empty()
            && program.types.action_calls.is_empty()
    }

    pub fn requires_execution(&self) -> bool {
        self.catalog_reason.is_some()
            || !self.executable_roots.is_empty()
            || !self.source_value_roots.is_empty()
            || !matches!(&self.generic_witnesses, Ok(methods) if methods.is_empty())
    }

    pub fn imported_body(&self, symbol: SymbolId) -> Option<&CallableId> {
        self.aliases.get(self.interface_symbols.get(&symbol)?)
    }

    /// Bound spec targets can be implemented by the caller. Only SDK-owned
    /// methods receive an ABI in the SDK's type arena.
    pub fn abi_callables<'a>(
        &'a self,
        source: &'a DefinitionCatalog,
    ) -> impl Iterator<Item = &'a CallableId> {
        self.executable_roots
            .iter()
            .filter(|id| id.as_method().is_none() || source.item_owner(id).is_some())
    }

    // Static targets are resolved by the consumer's own checked catalog,
    // including external declarations from its authenticated descriptor sets.
    // Only values whose concrete declaration is decided at run time can
    // require arbitrary additional SDK bodies.
    fn dynamic_catalog(types: &etas_types::TypeFacts) -> Option<StandardLibraryCatalogReason> {
        use etas_std::intrinsic::runtime::{AGENT_STEP, TOOL_INVOKE, TOOL_REFERENCE};
        use etas_types::CheckedReflectionTarget;
        if types.reflections.values().any(|fact| {
            matches!(
                fact.target,
                CheckedReflectionTarget::CallableValue { .. }
                    | CheckedReflectionTarget::AgentValue { .. }
            )
        }) {
            Some(StandardLibraryCatalogReason::Reflection)
        } else if !types.agent_inferences.is_empty()
            || types
                .std_intrinsic_calls
                .values()
                .any(|fact| matches!(fact.intrinsic, TOOL_REFERENCE | AGENT_STEP | TOOL_INVOKE))
        {
            Some(StandardLibraryCatalogReason::AgentOrTool)
        } else {
            None
        }
    }

    fn from_types(
        hir: &etas_hir::HirRevision,
        types: &etas_types::TypeFacts,
        store: &etas_types::TypeStore,
        registry: &etas_std::StdRegistry,
        reachability: &crate::ReachabilityFacts,
    ) -> Self {
        use StandardLibraryCatalogReason::*;
        let interface_symbols = hir
            .symbols
            .iter()
            .filter_map(|symbol| {
                let SymbolDef::ImportAlias { path, .. } = &symbol.def else {
                    return None;
                };
                registry
                    .lookup_qualified(path)
                    .map(|import| (symbol.id, import.id))
            })
            .collect::<BTreeMap<_, _>>();
        let mut referenced_symbols = BTreeSet::new();
        for (site, expr) in hir.exprs.iter() {
            let HirExpr::Path(path) = expr else { continue };
            // A field projection on an imported constant still evaluates its
            // initializer, even when there is no independent path expression.
            let symbol = match &path.resolution {
                ResolveResult::Resolved(symbol) => *symbol,
                ResolveResult::PartiallyResolved(partial)
                    if partial.reason
                        == etas_hir::PartialResolutionReason::MemberRequiresTypeChecking =>
                {
                    let Some(symbol) = partial.resolved_prefix else {
                        continue;
                    };
                    symbol
                }
                _ => continue,
            };
            if let Some(&import) = interface_symbols.get(&symbol)
                && (reachability.analysis_items.is_empty()
                    || hir
                        .index()
                        .expr_item
                        .get(&site)
                        .is_none_or(|owner| reachability.analysis_items.contains(owner)))
            {
                referenced_symbols.insert(import);
            }
        }
        // Overload resolution and explicit source dispatch may name a different
        // symbol from the written callee.
        referenced_symbols.extend(
            types
                .source_flow_calls
                .values()
                .filter_map(|id| interface_symbols.get(id).copied()),
        );
        let mut executable_roots = BTreeSet::new();
        for call in types.library_flow_calls.values() {
            referenced_symbols.insert(call.symbol);
            executable_roots.insert(call.callable.clone());
        }
        let catalog_reason = Self::dynamic_catalog(types)
            .or_else(|| (!types.definition_operations.is_empty()).then_some(DefinitionOperation))
            .or_else(|| (!types.action_calls.is_empty()).then_some(Action));
        let mut aliases = BTreeMap::new();
        let mut source_value_roots = BTreeSet::new();
        for &symbol in &referenced_symbols {
            if let Some(binding) = registry.body_binding(symbol) {
                aliases.insert(symbol, binding.callable.clone());
                executable_roots.insert(binding.callable.clone());
            }
            if registry
                .symbol(symbol)
                .is_some_and(|symbol| matches!(symbol.decl, StdDecl::Value(_)))
                && let Some(key) = registry.declaration_key(symbol)
            {
                source_value_roots.insert(key.clone());
            }
        }
        let mut required_methods = types.referenced_external_methods();
        required_methods.extend(types.value_equality_dependencies(store));
        executable_roots.extend(required_methods.iter().cloned().map(CallableId::method));
        let generic_witnesses = if types.definition_operations.is_empty()
            && types
                .methods
                .entries()
                .any(|method| matches!(method.target, MethodTarget::External { .. }))
            && (!types.generic_instantiations.is_empty()
                || types
                    .checked_method_calls
                    .values()
                    .any(|call| !call.owner_bindings.is_empty()))
        {
            types.generic_method_dependencies(store)
        } else {
            Ok(BTreeSet::new())
        };
        Self {
            interface_symbols,
            referenced_symbols,
            aliases,
            required_methods,
            executable_roots,
            source_value_roots,
            generic_witnesses,
            catalog_reason,
        }
    }

    // ABC can freeze only declaration-backed reflections. An immutable local
    // initialized directly from a source flow has no possible SDK target.
    // Keep the reflection itself and the complete caller catalog: lowering
    // decides reachability and reports RuntimeRevisionRequired at the same site.
    fn closed_local_reflections(program: &CheckedProgramData) -> bool {
        use etas_hir::{HirItem, HirStmt};
        use etas_types::CheckedReflectionTarget;
        let types = &program.types;
        if program.compile_options.execution_target != crate::ExecutionTarget::Abc
            || !types.agent_inferences.is_empty()
            || !types.std_intrinsic_calls.is_empty()
            || !types.action_calls.is_empty()
            || !types.definition_operations.is_empty()
            || types.reflections.is_empty()
        {
            return false;
        }
        let hir = &program.hir;
        types.reflections.values().all(|fact| {
            let CheckedReflectionTarget::CallableValue { binding, .. } = fact.target else {
                return false;
            };
            let Some(SymbolDef::Local { binding: statement, initializer: Some(value), .. }) =
                hir.symbols.get(binding).map(|s| &s.def) else { return false };
            if !matches!(hir.stmts.get(*statement), Some(HirStmt::Let { value: expr, .. }) if expr == value) {
                return false;
            }
            let Some(HirExpr::Path(path)) = hir.exprs.get(*value) else { return false };
            let ResolveResult::Resolved(symbol) = path.resolution else { return false };
            let Some(SymbolDef::Item { item }) = hir.symbols.get(symbol).map(|s| &s.def) else { return false };
            matches!(hir.items.get(*item), Some(HirItem::Flow(flow)) if flow.symbol == symbol && flow.body.as_block().is_some())
        })
    }

    fn finish(mut self, program: &CheckedProgramData) -> Self {
        let types = &program.types;
        // Model steps reconstruct provider data through the source Map adapter.
        if types.model_step_provider_map(&program.type_store).is_some() {
            let adapters = types.storage_methods().filter_map(|(method, identity)| {
                let owner = identity.implementation().subject();
                (method.name == etas_std::SOURCE_STORAGE_BUILD
                    && owner.declaration().last().is_some_and(|name| name == "Map"))
                .then(|| identity.clone())
            });
            for method in adapters {
                self.executable_roots
                    .insert(CallableId::method(method.clone()));
                self.required_methods.insert(method);
            }
        }
        if self.catalog_reason == Some(StandardLibraryCatalogReason::Reflection)
            && self.executable_roots.is_empty()
            && self.source_value_roots.is_empty()
            && matches!(&self.generic_witnesses, Ok(methods) if methods.is_empty())
            && Self::closed_local_reflections(program)
        {
            self.catalog_reason = None;
        }
        if !self.requires_execution() && Self::has_implicit_target(program) {
            self.catalog_reason = Some(StandardLibraryCatalogReason::ImplicitTarget);
        }
        self
    }

    pub fn object_roots(&self) -> Result<impl Iterator<Item = CallableId> + '_, &str> {
        let witnesses = self.generic_witnesses.as_ref().map_err(String::as_str)?;
        Ok(self
            .executable_roots
            .iter()
            .cloned()
            .chain(witnesses.iter().cloned().map(CallableId::method)))
    }

    fn has_implicit_target(program: &CheckedProgramData) -> bool {
        let types = &program.types;
        let external = |default: &DefaultArgument| {
            matches!(default.source, ParameterDefaultRef::External { .. })
        };
        program.has_external_callable_implementations()
            || types
                .declared_call_arguments
                .values()
                .any(|binding| binding.defaults.iter().any(external))
            || types
                .checked_method_calls
                .values()
                .chain(
                    types
                        .bound_method_values
                        .values()
                        .map(|value| &value.method),
                )
                .any(|method| {
                    matches!(
                        method.target,
                        MethodTarget::External { .. } | MethodTarget::BoundSpec { .. }
                    ) || method.defaults.iter().any(external)
                })
            || types
                .existential_packs
                .values()
                .flat_map(|pack| &pack.witnesses)
                .any(|witness| {
                    matches!(
                        witness.target,
                        MethodTarget::External { .. }
                            | MethodTarget::BoundSpec { .. }
                            | MethodTarget::Standard { .. }
                    )
                })
    }
}
