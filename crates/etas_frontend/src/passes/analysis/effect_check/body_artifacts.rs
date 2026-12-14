use etas_utils::UnitKey;

use crate::incremental::{BodyArtifactIdentity, dependency_fingerprints_match};
use crate::{BODY_UNIT_KIND, CheckScope, ProjectContext, UnitKind, UnitTarget};

/// Project only the final solution. Refining task rows may invalidate a
/// previous solution and require the entire Effect analysis to run again.
pub(super) fn project(context: &mut ProjectContext) -> Result<(), String> {
    let (Some(units), Some(bindings)) = (&context.units, &context.hir_body_bindings) else {
        return Ok(());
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
    let mut bodies = etas_effects::BodyEffectOutput::project_facts(
        &context.effects.as_ref().expect("solved effects").facts,
        &context.hir.as_ref().expect("checked HIR").hir,
        body_items.iter().map(|(_, item)| *item),
    )?;
    for (unit, item) in body_items {
        let body = bodies
            .remove(&item)
            .ok_or("effect body has duplicate or missing item ownership")?;
        context
            .effect_body_outputs
            .insert(unit, std::sync::Arc::new(body));
    }
    Ok(())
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
    let mut reused = context.body_artifact_reuse.effect_outputs.clone();
    reused.sort_by_key(|artifact| artifact.unit.0);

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
        if artifact.cache_key == expected_key
            && !context.reused_cache_artifacts.contains(&artifact.cache_key)
        {
            context.reused_cache_artifacts.push(artifact.cache_key);
        }
    }
    Ok(())
}
