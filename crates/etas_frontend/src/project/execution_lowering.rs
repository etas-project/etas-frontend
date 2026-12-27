//! Solved environments consumed by execution lowering. These reuse the same
//! native-instance and Handler-request closure that materialized the type
//! universe; a backend does not invent combinations of unrelated arguments.
use super::instantiation::{HandlerContexts, normalized_row, owner_parameters, signature};
use crate::{CheckedCallableApplication, CheckedProgram, CheckedProgramData};
use etas_hir::{HirExprId, HirItemId};
use etas_types::{EffectRowRef, TypeId, TypeSubstitutionEngine};
use std::collections::{BTreeMap, HashMap};
use std::sync::{
    OnceLock,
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
}

#[derive(Debug, Default, Clone, Copy)]
pub struct CheckedApplicationStats {
    pub lookups: usize,
    pub validations: usize,
}

/// Compiler-session view. Returned dictionaries contain IDs and operands only.
pub struct ExecutionLoweringInputs<P = CheckedProgram> {
    program: P,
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
                }
            });
        }
        Ok(ExecutionLoweringInputs {
            program,
            handlers: HandlerContexts::for_checked(
                &self.types,
                &self.type_store,
                self.compiler_effects()?,
            ),
            owners,
            lookups: AtomicUsize::new(0),
            validations: AtomicUsize::new(0),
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
            lookups: self.lookups.load(Ordering::Relaxed),
            validations: self.validations.load(Ordering::Relaxed),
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
        self.lookups.fetch_add(1, Ordering::Relaxed);
        let Some((key, prepared)) = self
            .owners
            .get(&owner)
            .and_then(|index| index.by_key.get_key_value(&key.canonical()))
        else {
            return Ok(None);
        };
        prepared
            .checked
            .get_or_init(|| {
                self.validations.fetch_add(1, Ordering::Relaxed);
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
        if let Some(index) = self.owners.get(&owner) {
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
            let index = self.owners.get(&owner)?;
            let entry = index.by_key.get(&key.canonical())?;
            Some(&index.bindings[entry.position])
        });
        let instances =
            selected.map_or_else(|| self.owner_bindings_ref(owner), std::slice::from_ref);
        let contexts =
            self.handlers
                .at(&program.hir, site, usize::MAX)
                .map_err(|error| match error {
                    super::instantiation::InstantiationError::Invalid(error)
                    | super::instantiation::InstantiationError::Source { reason: error, .. }
                    | super::instantiation::InstantiationError::Resource {
                        reason: error, ..
                    } => error,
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
    pub fn program(&self) -> &'revision CheckedProgram {
        self.inputs.program
    }

    /// Called only after freezing tool identities and reflection. Shared
    /// projects, IDE snapshots and interpreter inputs remain unchanged.
    pub fn prepare_owned(mut project: CheckedProgram) -> Result<CheckedProgram, String> {
        Self::release_workspaces(&mut project)?;
        Ok(project)
    }

    fn release_workspaces(project: &mut CheckedProgram) -> Result<(), String> {
        use std::sync::Arc;
        if Arc::strong_count(project) != 1 {
            return Ok(());
        }
        let data = Arc::make_mut(project);
        let _release = etas_utils::compiler_memory::stage("frontend.release_lowering_inputs");
        data.toolchain_base = None;
        crate::code::definition::DefinitionCatalogCache::handoff_for_fir(data, |bindings| {
            if bindings.is_empty() {
                return Ok(());
            }
            Arc::make_mut(bindings).freeze_for_fir()
        })?;
        data.semantic_dependencies = Default::default();
        data.cpu_parallel = Default::default();
        if let Some(sdk) = data.standard_library.as_mut().and_then(Arc::get_mut) {
            Self::release_workspaces(&mut sdk.program)?;
        }
        Ok(())
    }
}

impl<'revision> std::ops::Deref for CheckedCompilation<'revision> {
    type Target = ExecutionLoweringInputs<&'revision CheckedProgram>;
    fn deref(&self) -> &Self::Target {
        &self.inputs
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
