//! Solved environments consumed by execution lowering. These reuse the same
//! native-instance and Handler-request closure that materialized the type
//! universe; a backend does not invent combinations of unrelated arguments.
use super::instantiation::{HandlerContexts, normalized_row, owner_parameters, signature};
use crate::{CheckedCallableApplication, CheckedProgram, CheckedProgramData};
use etas_hir::{HirExprId, HirItemId};
use etas_types::{EffectRowRef, TypeId, TypeSubstitutionEngine};
use std::collections::{BTreeMap, HashMap};
use std::sync::{
    Arc, OnceLock,
    atomic::{AtomicUsize, Ordering},
};

#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CheckedExecutionBindings {
    pub types: Vec<(String, TypeId)>,
    pub parameters: Vec<(TypeId, TypeId)>,
    pub rows: Vec<(String, EffectRowRef)>,
}

// Keys use impl subjects only: the method's own parameters already appear
// in `types`. Keep the original row spellings for readonly type substitution.
impl CheckedExecutionBindings {
    fn canonical(mut self) -> Self {
        self.types.sort_unstable();
        self.parameters.sort_unstable();
        for (_, row) in &mut self.rows {
            *row = normalized_row(row);
        }
        self.rows.sort_unstable();
        self
    }
}

#[derive(Default)]
struct CheckedApplicationIndex {
    bindings: Vec<CheckedExecutionBindings>,
    by_key: HashMap<CheckedExecutionBindings, PreparedApplication>,
}

struct PreparedApplication {
    position: usize,
    checked: OnceLock<Result<Box<CheckedCallableApplication>, String>>,
    verified: OnceLock<Result<(), String>>,
}

#[derive(Debug, Default, Clone, Copy)]
pub struct CheckedApplicationStats {
    pub lookups: usize,
    pub validations: usize,
}

/// Compiler-session view. Returned dictionaries contain IDs and operands only.
pub struct ExecutionLoweringInputs<P = CheckedProgram> {
    program: P,
    index: Arc<ExecutionIndex>,
}

struct ExecutionIndex {
    handlers: HandlerContexts,
    owners: BTreeMap<HirItemId, CheckedApplicationIndex>,
    lookups: AtomicUsize,
    validations: AtomicUsize,
}

impl CheckedProgramData {
    pub fn execution_lowering_inputs(
        self: &std::sync::Arc<Self>,
    ) -> Result<ExecutionLoweringInputs, String> {
        self.lowering_inputs(self.clone())
    }

    fn lowering_inputs<P>(&self, program: P) -> Result<ExecutionLoweringInputs<P>, String> {
        let mut owners = BTreeMap::<_, CheckedApplicationIndex>::new();
        for instance in self.native_instantiations.instances() {
            let signature = signature(&self.types, instance.owner);
            let owner_params = owner_parameters(&self.hir, &self.types, instance.owner);
            let mut type_owners = owner_params
                .iter()
                .filter(|p| p.kind == etas_types::CallableGenericParamKind::Type);
            let argument_count = super::instantiation::invocation_parameters(
                signature.map_or(&[][..], |s| s.generic_params.as_slice()),
                owner_params,
            )
            .count();
            if argument_count != instance.arguments.len()
                || type_owners.clone().count() != instance.owner_bindings.len()
                || type_owners.any(|parameter| {
                    !instance
                        .owner_bindings
                        .iter()
                        .any(|(id, _)| *id == parameter.subject)
                })
            {
                continue;
            }
            let (types, rows) = instance.bindings(signature, owner_params)?;
            let bindings = ordered(types, instance.type_parameters(signature), rows);
            let instances = owners.entry(instance.owner).or_default();
            let key = CheckedExecutionBindings {
                types: bindings.types.clone(),
                parameters: instance.owner_bindings.clone(),
                rows: bindings.rows.clone(),
            }
            .canonical();
            instances.by_key.entry(key).or_insert_with(|| {
                let position = instances.bindings.len();
                instances.bindings.push(bindings);
                PreparedApplication {
                    position,
                    checked: OnceLock::new(),
                    verified: OnceLock::new(),
                }
            });
        }
        Ok(ExecutionLoweringInputs {
            program,
            index: Arc::new(ExecutionIndex {
                handlers: HandlerContexts::for_checked(
                    &self.types,
                    &self.type_store,
                    self.compiler_effects()?,
                ),
                owners,
                lookups: AtomicUsize::new(0),
                validations: AtomicUsize::new(0),
            }),
        })
    }
}

fn ordered(
    types: HashMap<String, TypeId>,
    parameters: HashMap<TypeId, TypeId>,
    rows: HashMap<String, EffectRowRef>,
) -> CheckedExecutionBindings {
    let mut bindings = CheckedExecutionBindings {
        types: types.into_iter().collect(),
        parameters: parameters.into_iter().collect(),
        rows: rows.into_iter().collect(),
    };
    bindings.types.sort_unstable();
    bindings.parameters.sort_unstable();
    bindings.rows.sort_unstable();
    bindings
}

impl<P: std::borrow::Borrow<CheckedProgram>> ExecutionLoweringInputs<P> {
    pub fn application_stats(&self) -> CheckedApplicationStats {
        CheckedApplicationStats {
            lookups: self.index.lookups.load(Ordering::Relaxed),
            validations: self.index.validations.load(Ordering::Relaxed),
        }
    }

    /// Query this checked revision only. Supply named invocation arguments,
    /// including receiver Effect rows, and impl type bindings by subject ID.
    /// The first lookup checks the complete application against the native
    /// plan. All specializations of the same application share that proof.
    pub fn checked_application(
        &self,
        owner: HirItemId,
        key: CheckedExecutionBindings,
    ) -> Result<Option<&CheckedCallableApplication>, String> {
        self.index.lookups.fetch_add(1, Ordering::Relaxed);
        let Some((key, prepared)) = self
            .index
            .owners
            .get(&owner)
            .and_then(|index| index.by_key.get_key_value(&key.canonical()))
        else {
            return Ok(None);
        };
        prepared
            .checked
            .get_or_init(|| {
                self.index.validations.fetch_add(1, Ordering::Relaxed);
                self.program
                    .borrow()
                    .checked_callable_application_with_owner_bindings(
                        owner,
                        &key.types,
                        &key.rows,
                        &key.parameters,
                    )
                    .map(Box::new)
                    .map_err(|error| error.to_string())
            })
            .as_ref()
            .map(|application| Some(application.as_ref()))
            .map_err(Clone::clone)
    }

    pub fn owner_bindings(&self, owner: HirItemId) -> Vec<CheckedExecutionBindings> {
        self.owner_bindings_ref(owner).to_vec()
    }

    pub fn owner_bindings_ref(&self, owner: HirItemId) -> &[CheckedExecutionBindings] {
        if let Some(index) = self.index.owners.get(&owner) {
            return &index.bindings;
        }
        if signature(&self.program.borrow().types, owner)
            .is_none_or(|signature| signature.generic_params.is_empty())
            && owner_parameters(
                &self.program.borrow().hir,
                &self.program.borrow().types,
                owner,
            )
            .is_empty()
        {
            static EMPTY: CheckedExecutionBindings = CheckedExecutionBindings {
                types: Vec::new(),
                parameters: Vec::new(),
                rows: Vec::new(),
            };
            std::slice::from_ref(&EMPTY)
        } else {
            &[]
        }
    }

    pub fn at(&self, site: HirExprId) -> Result<Vec<CheckedExecutionBindings>, String> {
        self.at_for_application(site, None)
    }

    /// Apply Handler substitutions only to the selected application if the
    /// caller knows its exact identity. Open templates still need projection.
    pub fn at_for_application(
        &self,
        site: HirExprId,
        key: Option<CheckedExecutionBindings>,
    ) -> Result<Vec<CheckedExecutionBindings>, String> {
        let program = self.program.borrow();
        let owner = *program
            .hir
            .index()
            .expr_item
            .get(&site)
            .ok_or("execution site has no HIR owner")?;
        let selected = key.and_then(|key| {
            let index = self.index.owners.get(&owner)?;
            let entry = index.by_key.get(&key.canonical())?;
            Some(&index.bindings[entry.position])
        });
        let instances =
            selected.map_or_else(|| self.owner_bindings_ref(owner), std::slice::from_ref);
        let contexts = self
            .index
            .handlers
            .at(&program.hir, site, usize::MAX)
            .map_err(|error| match error {
                super::instantiation::InstantiationError::Invalid(error)
                | super::instantiation::InstantiationError::Source { reason: error, .. }
                | super::instantiation::InstantiationError::Resource { reason: error, .. } => error,
                super::instantiation::InstantiationError::Interrupted(error) => error.reason,
            })?;
        let mut result = Vec::new();
        for instance in instances {
            let names: HashMap<_, _> = instance.types.iter().cloned().collect();
            let outer_parameters: HashMap<_, _> = instance.parameters.iter().copied().collect();
            let outer_rows: HashMap<_, _> = instance.rows.iter().cloned().collect();
            for context in &contexts {
                let mut parameters = outer_parameters.clone();
                let mut rows = outer_rows.clone();
                let mut substitution =
                    TypeSubstitutionEngine::existing(&program.type_store, &names)
                        .with_type_parameters(&outer_parameters)
                        .with_effect_arguments(&outer_rows);
                for (&parameter, &argument) in &context.types {
                    parameters.insert(
                        parameter,
                        substitution
                            .substitute(argument)
                            .map_err(|error| error.to_string())?,
                    );
                }
                for (parameter, argument) in &context.rows {
                    rows.insert(
                        parameter.clone(),
                        substitution
                            .substitute_effect_row(argument.clone())
                            .map_err(|error| error.to_string())?,
                    );
                }
                result.push(ordered(names.clone(), parameters, rows));
            }
        }
        result.sort_unstable();
        result.dedup();
        Ok(result)
    }
}

/// Read-only access to one linked revision, after the compiler has validated
/// the target. A directory lookup cannot outlive the checked owner.
pub struct CheckedCompilation<'revision> {
    inputs: ExecutionLoweringInputs<&'revision CheckedProgram>,
}

impl<'revision> CheckedCompilation<'revision> {
    /// The view cannot be cloned into a new strong reference to the revision.
    pub fn program(&self) -> &'revision CheckedProgramData {
        self.inputs.program
    }

    pub fn application_stats(&self) -> CheckedApplicationStats {
        self.inputs.application_stats()
    }

    pub fn owner_bindings_ref(&self, owner: HirItemId) -> &[CheckedExecutionBindings] {
        self.inputs.owner_bindings_ref(owner)
    }

    pub fn at(&self, site: HirExprId) -> Result<Vec<CheckedExecutionBindings>, String> {
        self.inputs.at(site)
    }

    pub fn at_for_application(
        &self,
        site: HirExprId,
        key: Option<CheckedExecutionBindings>,
    ) -> Result<Vec<CheckedExecutionBindings>, String> {
        self.inputs.at_for_application(site, key)
    }

    /// Resolve callable IDs without exporting a catalog that owns this revision.
    pub fn definition_owners(&self) -> Result<crate::code::definition::DefinitionOwners, String> {
        crate::code::definition::DefinitionCatalog::for_execution(self.inputs.program)
            .map(|catalog| catalog.into_owners())
    }

    /// FIR needs the verdict, not a callable permit. Memoize the verdict
    /// under the exact same owner and normalized key, releasing the permit's
    /// strong reference to the program before the next borrowing barrier.
    pub fn validate_application(
        &self,
        owner: HirItemId,
        key: CheckedExecutionBindings,
    ) -> Result<bool, String> {
        let index = &self.inputs.index;
        index.lookups.fetch_add(1, Ordering::Relaxed);
        let Some((key, prepared)) = index
            .owners
            .get(&owner)
            .and_then(|index| index.by_key.get_key_value(&key.canonical()))
        else {
            return Ok(false);
        };
        prepared
            .verified
            .get_or_init(|| {
                index.validations.fetch_add(1, Ordering::Relaxed);
                self.inputs
                    .program
                    .checked_callable_application_with_owner_bindings(
                        owner,
                        &key.types,
                        &key.rows,
                        &key.parameters,
                    )
                    .map(drop)
                    .map_err(|e| e.to_string())
            })
            .as_ref()
            .map(|_| true)
            .map_err(Clone::clone)
    }

    /// Called only after freezing tool identities and reflection. Shared
    /// projects, IDE snapshots and interpreter inputs remain unchanged.
    pub fn prepare_owned(mut project: CheckedProgram) -> Result<CheckedProgram, String> {
        Self::release_workspaces(&mut project)?;
        Ok(project)
    }

    fn release_workspaces(project: &mut CheckedProgram) -> Result<(), String> {
        use std::sync::Arc;
        etas_utils::compiler_memory::count(
            "frontend.lowering_project_owners",
            Arc::strong_count(project),
        );
        etas_utils::compiler_memory::count(
            "frontend.lowering_hir_owners",
            Arc::strong_count(project.hir.shared_program()),
        );
        if Arc::strong_count(project) != 1 {
            return Ok(());
        }
        let data = Arc::make_mut(project);
        let _release = etas_utils::compiler_memory::stage("frontend.release_lowering_inputs");
        data.toolchain_base = None;
        crate::code::definition::DefinitionCatalogCache::handoff_for_fir(data, |data| {
            if !data.foreign_type_bindings.is_empty() {
                Arc::make_mut(&mut data.foreign_type_bindings).freeze_for_fir()?;
            }
            // Resolve reverse witnesses before retiring the requesting
            // owner's body. A foreign proof can retain an older checked
            // revision that still shares the same HIR and type store.
            if let Some(library) = data.standard_library.as_mut() {
                etas_utils::compiler_memory::count(
                    "frontend.lowering_sdk_owners",
                    Arc::strong_count(library),
                );
                if let Some(sdk) = Arc::get_mut(library) {
                    Self::release_workspaces(&mut sdk.program)?;
                }
            }
            etas_utils::compiler_memory::count(
                "frontend.frozen_hir_owners",
                Arc::strong_count(data.hir.shared_program()),
            );
            // Weak keys from the old revision can still exist. Detach them
            // before rebinding the catalog, without cloning a shared store.
            if Arc::strong_count(&data.type_store) == 1 {
                Arc::make_mut(&mut data.type_store).retire_sdk_pages();
            }
            data.reflection_targets
                .edit_pages(&mut data.types, |facts| -> Result<(), String> {
                    facts.freeze_body_columns()?;
                    facts.trim_body_columns(0);
                    Ok(())
                })
                .transpose()?;
            // A specialized instance may still query deferred methods and
            // their metadata proofs. Keep the checked execution facts until
            // the instance queue has drained.
            data.hir.prepare_lowering()
        })?;
        data.semantic_dependencies = Default::default();
        data.cpu_parallel = Default::default();
        Ok(())
    }
}

impl CheckedProgramData {
    pub fn checked_compilation(
        self: &std::sync::Arc<Self>,
    ) -> Result<CheckedCompilation<'_>, String> {
        if self.methods_in_prepared_layouts() {
            return Err(
                "compiler requires checked method evidence, found prepared execution layouts"
                    .into(),
            );
        }
        self.compiler_effects()?;
        self.compiler_item_summaries()?;
        Ok(CheckedCompilation {
            inputs: self.lowering_inputs(self)?,
        })
    }
}

/// A single lowering request. The checked revision and its validation
/// directories never change, but a body-page borrow ends before release.
pub struct CheckedCompilationSession<'p> {
    project: std::borrow::Cow<'p, CheckedProgram>,
    user: OnceLock<Arc<ExecutionIndex>>,
    sdk: OnceLock<Arc<ExecutionIndex>>,
    budget: etas_utils::MemoryBudget,
}
impl<'p> CheckedCompilationSession<'p> {
    pub fn new(project: std::borrow::Cow<'p, CheckedProgram>) -> Self {
        Self {
            project,
            user: OnceLock::new(),
            sdk: OnceLock::new(),
            budget: etas_utils::CompilerExecutor::for_request(1).memory_budget(),
        }
    }

    /// The returned queue and frozen functions cannot carry a reference to a
    /// checked page. Adjacent instances may share hot pages until pressure.
    pub fn with_window<T>(
        &self,
        f: impl for<'w> FnOnce(&'w CheckedCompilationSession<'w>) -> T,
    ) -> T {
        f(self)
    }

    pub fn view(&self, sdk: bool) -> Result<CheckedCompilation<'_>, String> {
        let (program, cache) = if sdk {
            (
                &self
                    .project
                    .standard_library
                    .as_ref()
                    .ok_or("missing checked SDK program")?
                    .program,
                &self.sdk,
            )
        } else {
            (self.project.as_ref(), &self.user)
        };
        if let Some(index) = cache.get() {
            return Ok(CheckedCompilation {
                inputs: ExecutionLoweringInputs {
                    program,
                    index: index.clone(),
                },
            });
        }
        let view = program.checked_compilation()?;
        let _ = cache.set(view.inputs.index.clone());
        Ok(view)
    }

    // Keep one eighth of the shared working set for page locality. Each
    // trim leaves at least half this window available for the next bodies.
    fn page_window(&self) -> usize {
        self.budget.limit() / 8
    }

    /// A single specialization may touch several owners, including a
    /// reverse impl witness. Never evict until its last reference is gone.
    pub fn needs_release(&self) -> bool {
        let std::borrow::Cow::Owned(p) = &self.project else {
            return false;
        };
        if Arc::strong_count(p) != 1 {
            return false;
        }
        let releasable = |owner: &CheckedProgram| {
            owner.hir.body_page_bytes()
                + if owner.reflection_targets.exclusive_pages(&owner.types) {
                    owner.types.body_column_bytes()
                } else {
                    0
                }
        };
        let bytes = releasable(p)
            + p.standard_library
                .as_ref()
                .filter(|sdk| Arc::strong_count(sdk) == 1 && Arc::strong_count(&sdk.program) == 1)
                .map_or(0, |sdk| releasable(&sdk.program));
        (bytes > 0 && (bytes >= self.page_window() || self.budget.available() == 0))
            || p.type_store.sdk_pages_under_pressure()
            || p.standard_library
                .as_ref()
                .is_some_and(|lib| lib.program.type_store.sdk_pages_under_pressure())
    }

    /// Once the queue has copied the callable-to-item map, its original
    /// catalog is pure cache. A lazy owner that has not opened the map yet
    /// must keep its original revision available.
    pub fn release_pages(&mut self, user_indexed: bool, sdk_indexed: bool) {
        let retained = self.page_window() / 2;
        // Reserve a share of the hot window for decoded call metadata.
        // If it is unused the entire window remains available to HIR.
        let quota = (retained / 4).min(self.budget.available());
        let mut kept = 0;
        let mut trim_types = |owner: &mut CheckedProgramData| {
            owner
                .reflection_targets
                .edit_pages(&mut owner.types, |facts| {
                    facts.trim_body_columns(quota.saturating_sub(kept));
                    kept += facts.body_column_bytes();
                });
        };
        let retire = |store: &mut Arc<etas_types::TypeStore>| {
            if store.sdk_pages_under_pressure() && Arc::strong_count(store) == 1 {
                Arc::make_mut(store).retire_sdk_pages();
            }
        };
        if let std::borrow::Cow::Owned(project) = &mut self.project
            && let Some(data) = Arc::get_mut(project)
        {
            if user_indexed && data.definition_catalog_cache.has_entries() {
                data.definition_catalog_cache = Default::default();
            }
            retire(&mut data.type_store);
            trim_types(data);
            let linked = data
                .standard_library
                .as_mut()
                .and_then(Arc::get_mut)
                .and_then(|sdk| Arc::get_mut(&mut sdk.program))
                .map(|owner| {
                    if sdk_indexed && owner.definition_catalog_cache.has_entries() {
                        owner.definition_catalog_cache = Default::default();
                    }
                    retire(&mut owner.type_store);
                    trim_types(owner);
                    &mut owner.hir
                });
            let limit = retained.saturating_sub(kept).min(self.budget.available());
            data.hir.trim_body_pages(linked, limit);
        }
    }
}
