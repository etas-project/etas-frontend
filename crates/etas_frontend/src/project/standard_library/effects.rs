use super::*;

/// Generic payloads can carry caller-owned effects even when the SDK body
/// only returns that payload. Retain their checked identity in its type arena.
pub(super) fn import(
    caller: &Arc<DefinitionCatalog>,
    program: &Arc<CheckedProgramData>,
    profile: &etas_utils::ProfileHandle,
) -> Result<Arc<CheckedProgramData>, String> {
    let target = DefinitionCatalog::for_consumer(program, profile, "effect_import")?;
    let mut known = program
        .effect_registry
        .tags()
        .map(|tag| {
            target
                .native_effect_identity(tag.id)
                .map(|identity| (identity.clone(), tag.id))
                .map_err(|e| e.to_string())
        })
        .collect::<Result<std::collections::BTreeMap<_, _>, _>>()?;
    let mut registry = program.effect_registry.clone();
    let mut bindings = program.foreign_type_bindings.clone();
    let mut tags = std::collections::BTreeMap::new();
    for tag in caller.checked_program().effect_registry.tags() {
        let identity = caller
            .native_effect_identity(tag.id)
            .map_err(|e| e.to_string())?;
        let target_tag = if let Some(target) = known.get(identity) {
            *target
        } else {
            let target = Arc::make_mut(&mut registry)
                .register_carried_effect(tag, format!("$etas.effect.{}", identity.fingerprint()));
            Arc::make_mut(&mut bindings)
                .bind_effect(caller, tag.id, target)
                .map_err(|e| e.to_string())?;
            known.insert(identity.clone(), target);
            target
        };
        tags.insert(tag.id, target_tag);
    }
    let source = &caller.checked_program().effect_registry;
    for (action, name) in source.action_identities() {
        let tag = tags[&action.tag];
        let selectors = source
            .action_selectors(&action)
            .ok_or("carried action has no checked selector shape")?;
        let owner = registry
            .tag_name(tag)
            .ok_or("missing carried action owner")?;
        if registry
            .action_by_name(&format!("{owner}.{name}"))
            .is_none()
        {
            Arc::make_mut(&mut registry).register_carried_action(tag, name, selectors);
        }
    }
    if Arc::ptr_eq(&registry, &program.effect_registry) {
        return Ok(program.clone());
    }
    let mut result = program.as_ref().clone();
    // The linked registry and foreign identities are local to this consumer.
    // Never append this revision to the shared SDK's cache.
    result.definition_catalog_cache =
        crate::code::definition::DefinitionCatalogCache::invalidated("effect_bindings");
    result.effect_registry = registry;
    result.foreign_type_bindings = bindings;
    Ok(Arc::new(result))
}
