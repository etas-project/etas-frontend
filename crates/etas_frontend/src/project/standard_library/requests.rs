use std::{collections::BTreeMap, sync::Arc};

use etas_hir::{HirExpr, HirItemId};
use etas_types::{TypeId, TypeSubstitutionEngine};

use crate::CheckedProgramData;

use super::super::instantiation;

#[derive(Clone, Default)]
pub(super) struct ControlTypes {
    pub requests: Vec<TypeId>,
    pub values: Vec<TypeId>,
}

/// The checked caller's lexical exits do not change when relocation appends
/// instances. Keep their IDs, never a caller revision or a borrowed HIR page.
#[derive(Default)]
pub(super) struct ControlRoots {
    sites: Vec<(HirItemId, bool, TypeId)>,
    solved: Option<Arc<instantiation::NativeInstantiationPlan>>,
    result: ControlTypes,
}

impl ControlRoots {
    fn index(program: &CheckedProgramData) -> Result<Vec<(HirItemId, bool, TypeId)>, String> {
        let index = program.hir.index();
        let mut sites = Vec::new();
        for (site, output) in &program.types.expr_types {
            if program.hir.program().is_expr_optimized_out(*site) {
                continue;
            }
            let owner = || {
                index
                    .expr_item
                    .get(site)
                    .copied()
                    .ok_or("caller request has no checked body owner")
            };
            match program.hir.exprs.get(*site) {
                Some(HirExpr::Perform { .. }) => sites.push((owner()?, true, *output)),
                Some(HirExpr::Handle { body, .. }) => {
                    let exits = program.lexical_exit_types(*site)?;
                    let owner = owner()?;
                    sites.push((owner, false, *output));
                    sites.push((owner, false, program.types.expr_types[body]));
                    sites.extend(
                        [exits.returning, exits.resuming, exits.finishing]
                            .into_iter()
                            .flatten()
                            .map(|ty| (owner, false, ty)),
                    );
                }
                _ => {}
            }
        }
        Ok(sites)
    }

    pub(super) fn collect(
        &mut self,
        program: &CheckedProgramData,
        profile: &etas_utils::ProfileHandle,
    ) -> Result<ControlTypes, String> {
        if self.solved.is_none() {
            self.sites = Self::index(program)?;
        }
        let current = program.native_instantiations.instances();
        let prefix = self
            .solved
            .as_ref()
            .map(|plan| plan.instances())
            .filter(|prior| current.starts_with(prior));
        if prefix.is_none() {
            self.result = ControlTypes::default();
        }
        let delta = &current[prefix.map_or(0, |prior| prior.len())..];
        profile.counter("std.relocation.control_delta", delta.len() as u64);
        let mut instances = BTreeMap::<_, Vec<_>>::new();
        for instance in delta {
            instances.entry(instance.owner).or_default().push(instance);
        }
        let limits = etas_code::descriptor::DescriptorLimits::default();
        let control = super::Continue;
        let result = &mut self.result;
        for &(owner, request, output) in &self.sites {
            let signature = instantiation::signature(&program.types, owner);
            let mut push = |ty| {
                result.values.push(ty);
                if request {
                    result.requests.push(ty);
                }
            };
            if prefix.is_none()
                && signature.is_none_or(|signature| signature.generic_params.is_empty())
                && instantiation::owner_parameters(&program.hir, &program.types, owner).is_empty()
            {
                push(output);
            }
            for instance in instances.get(&owner).into_iter().flatten() {
                let (types, rows) = instance.bindings(
                    signature,
                    instantiation::owner_parameters(&program.hir, &program.types, owner),
                )?;
                let parameters = instance.type_parameters(signature);
                let mut substitution =
                    TypeSubstitutionEngine::existing(&program.type_store, &types)
                        .with_type_parameters(&parameters)
                        .with_effect_arguments(&rows)
                        .with_expansion_depth(limits.max_expansion_depth)
                        .with_execution_control(Some(&control));
                push(substitution.substitute(output).map_err(|e| e.to_string())?);
            }
        }
        result.requests.sort_unstable();
        result.requests.dedup();
        result.values.sort_unstable();
        result.values.dedup();
        self.solved = Some(program.native_instantiations.clone());
        Ok(result.clone())
    }
}
