//! Solved environments consumed by execution lowering. These reuse the same
//! native-instance and Handler-request closure that materialized the type
//! universe; a backend does not invent combinations of unrelated arguments.
use super::instantiation::{HandlerContexts, owner_parameters, signature};
use crate::{CheckedProgram, CheckedProgramData};
use etas_hir::{HirExprId, HirItemId};
use etas_types::{EffectRowRef, TypeId, TypeSubstitutionEngine};
use std::collections::{BTreeMap, HashMap};

#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct CheckedExecutionBindings {
    pub types: Vec<(String, TypeId)>,
    pub parameters: Vec<(TypeId, TypeId)>,
    pub rows: Vec<(String, EffectRowRef)>,
}

/// Compiler-session view. Returned dictionaries contain IDs and operands only.
pub struct ExecutionLoweringInputs {
    program: CheckedProgram,
    handlers: HandlerContexts,
    owners: BTreeMap<HirItemId, Vec<CheckedExecutionBindings>>,
}

impl CheckedProgramData {
    pub fn execution_lowering_inputs(
        self: &std::sync::Arc<Self>,
    ) -> Result<ExecutionLoweringInputs, String> {
        let mut owners = BTreeMap::<_, Vec<_>>::new();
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
            if !instances.contains(&bindings) {
                instances.push(bindings);
            }
        }
        Ok(ExecutionLoweringInputs {
            program: self.clone(),
            handlers: HandlerContexts::for_checked(
                &self.types,
                &self.type_store,
                self.compiler_effects()?,
            ),
            owners,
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

impl ExecutionLoweringInputs {
    pub fn owner_bindings(&self, owner: HirItemId) -> Vec<CheckedExecutionBindings> {
        if let Some(instances) = self.owners.get(&owner) {
            return instances.clone();
        }
        if signature(&self.program.types, owner)
            .is_none_or(|signature| signature.generic_params.is_empty())
            && owner_parameters(&self.program.hir, &self.program.types, owner).is_empty()
        {
            vec![CheckedExecutionBindings::default()]
        } else {
            Vec::new()
        }
    }

    pub fn at(&self, site: HirExprId) -> Result<Vec<CheckedExecutionBindings>, String> {
        let program = &self.program;
        let owner = *program
            .hir
            .index()
            .expr_item
            .get(&site)
            .ok_or("execution site has no HIR owner")?;
        let empty = [CheckedExecutionBindings::default()];
        let instances: &[CheckedExecutionBindings] =
            if let Some(instances) = self.owners.get(&owner) {
                instances.as_slice()
            } else if signature(&program.types, owner)
                .is_none_or(|signature| signature.generic_params.is_empty())
                && owner_parameters(&program.hir, &program.types, owner).is_empty()
            {
                &empty
            } else {
                &[]
            };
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
                let bindings = ordered(names.clone(), parameters, rows);
                if !result.contains(&bindings) {
                    result.push(bindings);
                }
            }
        }
        result.sort_unstable();
        Ok(result)
    }
}
