use std::collections::HashMap;

use etas_hir::{HirItem, HirItemId, HirRevision};

use crate::{EffectFacts, EffectOutput, EffectUnit};

/// Item-owned facts, including its nested lambdas and handler arms. Registry,
/// project diagnostics and entry selection remain on the project revision.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize, etas_core::RetainedSize)]
pub struct BodyEffectOutput {
    pub owner: HirItemId,
    pub facts: EffectFacts,
}

impl BodyEffectOutput {
    pub fn project(
        output: &EffectOutput,
        hir: &HirRevision,
        items: impl IntoIterator<Item = HirItemId>,
    ) -> Result<HashMap<HirItemId, Self>, String> {
        Self::project_facts(&output.facts, hir, items)
    }

    pub fn project_facts(
        facts: &EffectFacts,
        hir: &HirRevision,
        items: impl IntoIterator<Item = HirItemId>,
    ) -> Result<HashMap<HirItemId, Self>, String> {
        let index = hir.index();
        let mut bodies = HashMap::new();
        let mut symbols = HashMap::new();
        for item in items {
            let declaration = hir
                .items
                .get(item)
                .ok_or_else(|| format!("effect body references missing HIR item {item:?}"))?;
            let symbol = match declaration {
                HirItem::Flow(flow) => Some(flow.symbol),
                HirItem::Tool(tool) => Some(tool.symbol),
                HirItem::Agent(agent) => Some(agent.symbol),
                HirItem::TopLevelLet(value) => Some(value.symbol),
                _ => None,
            };
            if let Some(symbol) = symbol {
                symbols.insert(symbol, item);
            }
            bodies.insert(
                item,
                Self {
                    owner: item,
                    facts: EffectFacts::default(),
                },
            );
        }

        // Visit each project fact once and construct compact local maps directly.
        // A cloned global map followed by retain would keep global capacity.
        macro_rules! expressions {
            ($($field:ident),+ $(,)?) => {$(
                for (expr, fact) in &facts.$field {
                    let owner = index.expr_item.get(expr).ok_or_else(|| {
                        format!("effect fact has no validated expression owner: {expr:?}")
                    })?;
                    if let Some(body) = bodies.get_mut(owner) {
                        body.facts.$field.insert(*expr, fact.clone());
                    }
                }
            )+};
        }
        expressions!(
            handled_body_requests,
            native_call_targets,
            source_call_arguments,
            dynamic_call_sources,
            iteration_call_sources,
            metadata_call_targets,
            generic_effect_rows,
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
        for (key, projection) in &facts.parameter_projections {
            if let Some(body) = bodies.get_mut(&projection.owner) {
                body.facts
                    .parameter_projections
                    .insert(*key, projection.clone());
            }
        }
        for (expr, fact) in facts.expr_effects.iter() {
            let owner = index.expr_item.get(&expr).ok_or_else(|| {
                format!("effect fact has no validated expression owner: {expr:?}")
            })?;
            if let Some(body) = bodies.get_mut(owner) {
                body.facts.expr_effects.insert(expr, fact.clone());
            }
        }
        for (stmt, fact) in facts.stmt_effects.iter() {
            let owner = index
                .stmt_item
                .get(&stmt)
                .ok_or_else(|| format!("effect fact has no validated statement owner: {stmt:?}"))?;
            if let Some(body) = bodies.get_mut(owner) {
                body.facts.stmt_effects.insert(stmt, fact.clone());
            }
        }
        for (symbol, summary) in &facts.inferred_parameter_effects {
            let Some(etas_hir::SymbolDef::Param { owner, .. }) =
                hir.symbols.get(*symbol).map(|data| &data.def)
            else {
                return Err(format!(
                    "inferred callback behavior has no parameter owner: {symbol:?}"
                ));
            };
            if let Some(body) = bodies.get_mut(owner) {
                body.facts
                    .inferred_parameter_effects
                    .insert(*symbol, summary.clone());
            }
        }
        for (id, snapshot) in &facts.callable_environments {
            if let Some(body) = bodies.get_mut(&snapshot.owner) {
                body.facts
                    .callable_environments
                    .insert(*id, snapshot.clone());
            }
        }
        for (key, proof) in &facts.frozen_callable_graphs {
            if let Some(body) = bodies.get_mut(&proof.owner) {
                body.facts
                    .frozen_callable_graphs
                    .insert(*key, proof.clone());
            }
        }
        for (id, analysis) in &facts.captured_callables {
            let owner = facts
                .callable_environments
                .get(&id.environment)
                .ok_or_else(|| format!("captured callable has no checked environment: {id:?}"))?
                .owner;
            if let Some(body) = bodies.get_mut(&owner) {
                body.facts.captured_callables.insert(*id, analysis.clone());
            }
        }
        for (source, analysis) in &facts.metadata_callables {
            let Some(environment) = source.environment else {
                continue;
            };
            let owner = facts
                .callable_environments
                .get(&environment)
                .ok_or_else(|| format!("metadata callable has no checked environment: {source:?}"))?
                .owner;
            if let Some(body) = bodies.get_mut(&owner) {
                body.facts
                    .metadata_callables
                    .insert(*source, analysis.clone());
            }
        }
        for (reference, analysis) in &facts.callable_references {
            let owner = match reference.environment {
                Some(environment) => {
                    facts
                        .callable_environments
                        .get(&environment)
                        .ok_or_else(|| {
                            format!("callable reference has no checked environment: {reference:?}")
                        })?
                        .owner
                }
                None => reference.owner,
            };
            if let Some(body) = bodies.get_mut(&owner) {
                body.facts
                    .callable_references
                    .insert(reference.clone(), analysis.clone());
            }
        }
        for (unit, fact) in facts.unit_effects.shared() {
            let owner = match unit {
                EffectUnit::Item(item) => item,
                EffectUnit::HandlerArm { owner, .. }
                | EffectUnit::AnonymousFlow { owner, .. }
                | EffectUnit::ParameterDefault { owner, .. } => owner,
            };
            if let Some(body) = bodies.get_mut(owner) {
                body.facts.unit_effects.insert(*unit, fact.clone());
                if let Some(summary) = facts.suspension.get(unit) {
                    body.facts.suspension.insert(*unit, *summary);
                }
            }
        }
        for contract in &facts.public_contracts {
            if let Some(body) = bodies.get_mut(&contract.item) {
                body.facts.public_contracts.push(contract.clone());
            }
        }
        for (item, body) in &mut bodies {
            if let Some(summary) = facts.item_effects.shared().get(item) {
                body.facts.item_effects.insert(*item, summary.clone());
            }
            if let Some(requirements) = facts.requirements.items.get(item) {
                body.facts
                    .requirements
                    .items
                    .insert(*item, requirements.clone());
            }
            if let Some(specs) = facts.trace_specs.items.get(item) {
                body.facts.trace_specs.items.insert(*item, specs.clone());
            }
            if let Some(alternatives) = facts.trace_specs.declaration_alternatives.get(item) {
                body.facts
                    .trace_specs
                    .declaration_alternatives
                    .insert(*item, alternatives.clone());
            }
            if let Some(models) = facts.trace_specs.conformances.get(item) {
                body.facts
                    .trace_specs
                    .conformances
                    .insert(*item, models.clone());
            }
            if let Some(support) = facts.interpreter_support.items.get(item) {
                body.facts
                    .interpreter_support
                    .items
                    .insert(*item, support.clone());
            }
        }
        for (symbol, item) in symbols {
            let body = bodies.get_mut(&item).ok_or_else(|| {
                format!("effect symbol {symbol:?} has no projected body {item:?}")
            })?;
            if let Some(summary) = facts.symbol_effects.shared().get(&symbol) {
                body.facts.symbol_effects.insert(symbol, summary.clone());
            }
            if let Some(requirements) = facts.requirements.symbols.get(&symbol) {
                body.facts
                    .requirements
                    .symbols
                    .insert(symbol, requirements.clone());
            }
            if let Some(specs) = facts.trace_specs.symbols.get(&symbol) {
                body.facts.trace_specs.symbols.insert(symbol, specs.clone());
            }
        }
        for body in bodies.values_mut() {
            body.facts.external_parameter_projections =
                facts.external_parameter_projections.clone();
        }
        Ok(bodies)
    }
}
