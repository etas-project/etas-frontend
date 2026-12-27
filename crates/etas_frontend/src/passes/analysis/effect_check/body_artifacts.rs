use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use etas_effects::BodyEffectOutput;
use etas_utils::UnitKey;

use crate::incremental::{BodyArtifactIdentity, dependency_fingerprints_match};
use crate::session::effect_revision::Verified;
use crate::{BODY_UNIT_KIND, CheckScope, ProjectContext, UnitId, UnitKind, UnitTarget};

type Bodies = HashMap<UnitId, Arc<BodyEffectOutput>>;

/// Project only the final solution. Refining task rows may invalidate a
/// previous solution and require the entire Effect analysis to run again.
/// Return the previous index when all of its bindings still apply.
pub(super) fn project(
    context: &mut ProjectContext,
    previous: Option<&Verified>,
) -> Result<Option<Arc<Bodies>>, String> {
    if !context.collect_body_artifacts {
        return Ok(None);
    }
    let (Some(units), Some(bindings)) = (&context.units, &context.hir_body_bindings) else {
        return Ok(None);
    };
    let mut body_items = Vec::new();
    for (unit, node) in units.nodes.iter() {
        if node.kind != UnitKind::Body {
            continue;
        }
        if context.check_scope == CheckScope::EntryReachable
            && context
                .reachability
                .as_ref()
                .is_some_and(|reachability| !reachability.analysis_bodies.contains(&unit))
        {
            continue;
        }
        let UnitTarget::AstBody(body) = &node.target else {
            continue;
        };
        if let Some(item) = bindings.body_items.get(body).copied() {
            body_items.push((unit, item));
        }
    }
    if let Some(previous) = previous {
        // An equivalent solution can have different frontend unit bindings.
        // Check each current owner before sharing its immutable local facts.
        if body_items.len() == previous.bodies.len()
            && body_items.iter().all(|(unit, item)| {
                previous
                    .bodies
                    .get(unit)
                    .is_some_and(|body| body.owner == *item)
            })
        {
            context.effect_body_outputs = (*previous.bodies).clone();
            return Ok(Some(Arc::clone(&previous.bodies)));
        }
        let mut owners = HashSet::with_capacity(body_items.len());
        context.effect_body_outputs.reserve(body_items.len());
        for &(unit, item) in &body_items {
            if !owners.insert(item) {
                return Err("effect body has duplicate or missing item ownership".into());
            }
            if let Some(body) = previous.bodies.get(&unit)
                && body.owner == item
            {
                context.effect_body_outputs.insert(unit, Arc::clone(body));
            }
        }
        body_items.retain(|(unit, _)| !context.effect_body_outputs.contains_key(unit));
        if body_items.is_empty() {
            return Ok(None);
        }
    }
    let mut bodies = BodyEffectOutput::project_facts(
        &context.effects.as_ref().expect("solved effects").facts,
        &context.hir.as_ref().expect("checked HIR").hir,
        body_items.iter().map(|(_, item)| *item),
    )?;
    for (unit, item) in body_items {
        let body = bodies
            .remove(&item)
            .ok_or("effect body has duplicate or missing item ownership")?;
        context.effect_body_outputs.insert(unit, Arc::new(body));
    }
    Ok(None)
}

pub(super) fn record_reused_effect_body_artifacts(
    context: &mut ProjectContext,
) -> Result<(), String> {
    if !context.incremental || context.body_artifact_reuse.effect_outputs.is_empty() {
        return Ok(());
    }
    let Some(units) = context.units.as_ref() else {
        return Ok(());
    };
    let Some(sources) = context.sources.as_ref() else {
        return Ok(());
    };
    let current_manifest = context.current_artifact_manifest()?;
    let mut reused: Vec<_> = context.body_artifact_reuse.effect_outputs.iter().collect();
    reused.sort_by_key(|artifact| artifact.unit.0);
    let mut seen: HashSet<_> = context.reused_cache_artifacts.iter().collect();
    let mut events = Vec::new();

    for artifact in reused {
        if !context.type_body_outputs.contains_key(&artifact.unit) {
            continue;
        }
        let unit_key = UnitKey::new(BODY_UNIT_KIND, artifact.unit.0 as u64);
        if context.effect_body_outputs.contains_key(&artifact.unit) {
            continue;
        }
        let Some(current_identity) = BodyArtifactIdentity::for_unit(artifact.unit, units, sources)
        else {
            continue;
        };
        if current_identity != artifact.identity {
            continue;
        }
        if !dependency_fingerprints_match(&artifact.dependencies, &current_manifest) {
            continue;
        }
        let expected_key = crate::artifact::FrontendArtifactKey::unit(
            crate::artifact::FrontendArtifactKind::EffectFacts,
            unit_key,
        )
        .to_cache_key();
        if artifact.cache_key == expected_key && seen.insert(&artifact.cache_key) {
            events.push(expected_key);
        }
    }
    context.reused_cache_artifacts.extend(events);
    Ok(())
}
