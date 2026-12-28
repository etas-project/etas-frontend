use std::collections::{BTreeMap, HashMap};

use etas_types::TypeId;

use super::DefinitionCatalog;
use crate::code::{
    descriptor::{DescriptorInput, ProjectionError},
    identity::DefinitionIdentityIndex,
};

/// Correspondence between checked native universes, keyed by declaration identity.
#[derive(serde::Serialize, serde::Deserialize)]
pub struct NativeTypeCorrespondence {
    declarations: HashMap<TypeId, TypeId>,
    effect_names: HashMap<String, String>,
}

impl NativeTypeCorrespondence {
    pub fn build(
        source: &DefinitionCatalog,
        target: &DefinitionCatalog,
    ) -> Result<Self, ProjectionError> {
        let mut correspondence = Self::from_inputs(
            source.checked_program().as_ref().into(),
            &source.identities,
            target.checked_program().as_ref().into(),
            &target.identities,
        )?;
        let mut targets = BTreeMap::new();
        for (ty, identity) in target.native_type_parameters() {
            targets
                .entry(identity)
                .and_modify(|previous| {
                    if target
                        .checked_program()
                        .type_store
                        .parameter_identity(ty)
                        .is_some()
                    {
                        *previous = ty;
                    }
                })
                .or_insert(ty);
        }
        for (ty, identity) in source.native_type_parameters() {
            if let Some(target) = targets.get(&identity) {
                correspondence.declarations.insert(ty, *target);
            }
        }
        Ok(correspondence)
    }

    /// Build the same canonical correspondence from signature-stage facts.
    /// This descriptive mapping is not a checked-program or execution permit.
    pub(crate) fn from_inputs(
        source: DescriptorInput<'_>,
        source_identities: &DefinitionIdentityIndex,
        target: DescriptorInput<'_>,
        target_identities: &DefinitionIdentityIndex,
    ) -> Result<Self, ProjectionError> {
        let mut declarations = BTreeMap::new();
        let imported = target
            .types
            .external_type_declarations
            .values()
            .copied()
            .collect::<std::collections::HashSet<_>>();
        for (ty, identity) in native_type_declarations(target.type_store, target_identities) {
            declarations
                .entry(identity)
                .and_modify(|previous| {
                    if target.type_store.nominal_identity(ty).is_some()
                        || target.type_store.parameter_identity(ty).is_some()
                        || imported.contains(&ty)
                    {
                        *previous = ty;
                    }
                })
                .or_insert(ty);
        }
        let mut declarations: HashMap<_, _> =
            native_type_declarations(source.type_store, source_identities)
                .filter_map(|(ty, identity)| declarations.get(identity).map(|target| (ty, *target)))
                .collect();
        let target_contexts = agent_context_types(target.type_store, target_identities)?;
        for (method, source_type) in agent_context_types(source.type_store, source_identities)? {
            if let Some(target_type) = target_contexts.get(&method) {
                declarations.insert(source_type, *target_type);
            }
        }
        let from = source;
        let to = target;
        let mut tags = BTreeMap::new();
        for tag in to.effect_registry.tags() {
            let identity = target_identities.effect_tag(tag.id)?;
            if let Some(previous) = tags.insert(identity, tag.id) {
                return Err(ProjectionError::Invalid(format!(
                    "ambiguous target effect identity {identity:?}: `{}` and `{}`",
                    to.effect_registry.tag_name(previous).unwrap_or("<unnamed>"),
                    to.effect_registry.tag_name(tag.id).unwrap_or("<unnamed>"),
                )));
            }
        }
        let mut effect_names = HashMap::new();
        for (name, tag) in from.effect_registry.named_tags() {
            let identity = source_identities.effect_tag(tag)?;
            if let Some(target_tag) = tags.get(identity) {
                let fallback = to.effect_registry.tag_name(*target_tag).ok_or_else(|| {
                    ProjectionError::Invalid("target effect has no canonical name".into())
                })?;
                let declared = identity
                    .module()
                    .iter()
                    .chain(identity.declaration())
                    .cloned()
                    .collect::<Vec<_>>()
                    .join(".");
                let canonical = if to.effect_registry.tag_by_name(&declared) == Some(*target_tag) {
                    declared.as_str()
                } else {
                    fallback
                };
                let target_name = if to.effect_registry.tag_by_name(name) == Some(*target_tag) {
                    name
                } else {
                    canonical
                };
                effect_names.insert(name.into(), target_name.into());
            }
        }
        let mut actions = BTreeMap::new();
        for (reference, name) in to.effect_registry.action_identities() {
            let identity = target_identities.effect_tag(reference.tag)?;
            if actions
                .insert((identity, name), reference.clone())
                .is_some_and(|old| old != reference)
            {
                return Err(ProjectionError::Invalid(
                    "ambiguous target action identity".into(),
                ));
            }
        }
        for (name, action) in from.effect_registry.named_actions() {
            let action_name = from
                .effect_registry
                .action_name(action.tag, action.action)
                .ok_or_else(|| {
                    ProjectionError::Invalid("source action alias has no descriptor".into())
                })?;
            let owner = source_identities.effect_tag(action.tag)?;
            if let Some(target_action) = actions.get(&(owner, action_name)) {
                let owner = to
                    .effect_registry
                    .tag_name(target_action.tag)
                    .ok_or_else(|| ProjectionError::Invalid("target action has no owner".into()))?;
                let canonical = format!("{owner}.{action_name}");
                let target_name =
                    if to.effect_registry.action_by_name(name).as_ref() == Some(target_action) {
                        name
                    } else {
                        canonical.as_str()
                    };
                effect_names.insert(name.into(), target_name.into());
            }
        }
        Ok(Self {
            declarations,
            effect_names,
        })
    }

    pub fn declarations(&self) -> &HashMap<TypeId, TypeId> {
        &self.declarations
    }

    /// Reserve checked binders that have no declaration in the destination.
    /// A marker impl may own binders without owning any callable signature.
    pub(crate) fn reserve_parameters(
        &mut self,
        source: &DefinitionCatalog,
        reachable: &[TypeId],
        target: &mut etas_types::TypeInterner,
        budget: &etas_types::TypeSubstitutionBudget<'_>,
    ) -> Result<(), etas_types::TypeSubstitutionError> {
        let parameters = source.native_type_parameters();
        for ty in reachable {
            budget.charge_node()?;
            if self.declarations.contains_key(ty) {
                continue;
            }
            let Some(identity) = parameters.get(ty) else {
                continue;
            };
            let Some(etas_types::Type::Named(parameter)) = source.checked.type_store.get(*ty)
            else {
                return Err(etas_types::TypeSubstitutionError::MissingTypeIdentity(*ty));
            };
            let mapped = target
                .intern_canonical_parameter(identity.clone(), parameter.name.clone())
                .map_err(|_| etas_types::TypeSubstitutionError::MissingTypeIdentity(*ty))?;
            self.declarations.insert(*ty, mapped);
        }
        Ok(())
    }

    pub fn effect_names(&self) -> &HashMap<String, String> {
        &self.effect_names
    }
}

pub(super) fn native_type_declarations<'a>(
    store: &'a etas_types::TypeStore,
    identities: &'a DefinitionIdentityIndex,
) -> impl Iterator<Item = (TypeId, &'a etas_code::DefinitionKey)> + 'a {
    let mut declarations = identities
        .types
        .iter()
        .filter(|(ty, declaration)| (ty.0 as usize) < store.len() && declaration.alias.is_none())
        .map(|(&ty, declaration)| (ty, &declaration.identity))
        .collect::<Vec<_>>();
    // Correspondence prefers the last imported declaration in TypeId order.
    declarations.sort_unstable_by_key(|(ty, _)| *ty);
    declarations.into_iter()
}

fn agent_context_types(
    store: &etas_types::TypeStore,
    identities: &DefinitionIdentityIndex,
) -> Result<BTreeMap<etas_code::MethodId, TypeId>, ProjectionError> {
    let mut contexts = BTreeMap::new();
    for (ty, value) in store.agent_contexts() {
        let (method, native) = match value {
            etas_types::Type::AgentContext(etas_types::AgentContextRef::Source(symbol)) => (
                identities
                    .method(*symbol)
                    .ok_or(ProjectionError::MissingCallable(*symbol))?
                    .clone(),
                true,
            ),
            etas_types::Type::AgentContext(etas_types::AgentContextRef::Portable(method)) => {
                ((**method).clone(), false)
            }
            _ => continue,
        };
        contexts
            .entry(method)
            .and_modify(|previous| {
                if native {
                    *previous = ty;
                }
            })
            .or_insert(ty);
    }
    Ok(contexts)
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use etas_code::{CodeFingerprint, PackageKey, descriptor::DescriptorLimits};
    use etas_types::{SymbolTypeFact, Type, TypeId};

    use super::{DescriptorInput, NativeTypeCorrespondence, native_type_declarations};
    use crate::{
        CheckedProgram, EntryPolicy, ProjectContext, ProjectInput, SourceInput,
        code::{definition::DefinitionCatalog, identity::DefinitionOrigins},
    };

    fn catalog(source: &str) -> (CheckedProgram, DefinitionCatalog, etas_types::TypeOutput) {
        let mut input = ProjectInput::single_source(SourceInput::anonymous(source));
        input.options.entry_policy = EntryPolicy::Optional;
        let mut context = ProjectContext::new(input);
        let plan = crate::optimization::OptimizationPlan::from_options(&context.input.options);
        let mut pipeline = crate::pipeline::project_pipeline(&plan);
        let run = etas_utils::PassManager::new().run_pipeline(&mut pipeline, &mut context);
        assert!(
            matches!(run.control, etas_utils::PassControl::Continue),
            "{:?}",
            run.control
        );
        assert!(context.diagnostics.is_empty(), "{:?}", context.diagnostics);
        let signatures = context.signature_types.take().unwrap();
        let checked = context.checked.take().unwrap();
        let package = |name: &[u8]| {
            PackageKey::from_canonical_fingerprint(CodeFingerprint::of_bytes(
                "test.signature-stage-correspondence.v1",
                name,
            ))
        };
        let origins = DefinitionOrigins {
            source_modules: DefinitionOrigins::declared_source_modules(&checked, package(b"app"))
                .unwrap(),
            standard_package: package(b"std"),
            external_definitions: BTreeMap::new(),
        };
        let catalog =
            DefinitionCatalog::build(checked.clone(), &origins, DescriptorLimits::default())
                .unwrap();
        (checked, catalog, signatures)
    }

    fn nominal(checked: &CheckedProgram, name: &str) -> TypeId {
        let symbol = checked
            .symbols
            .iter()
            .find(|symbol| symbol.name == name)
            .unwrap()
            .id;
        match &checked.types.symbol_types[&symbol] {
            SymbolTypeFact::NominalType { constructor, .. }
            | SymbolTypeFact::Type { constructor } => TypeId(constructor.0),
            _ => panic!("expected nominal type"),
        }
    }

    #[test]
    fn marker_implementation_binders_relocate_without_method_signatures() {
        let (checked, source, _) =
            catalog("module app; spec Allowed; type Box<T> = { value: T }; impl Box<T> ~ Allowed;");
        let (_, destination, _) = catalog("module app; spec Allowed; type Box<T> = { value: T };");
        let parameter = checked
            .types
            .spec_impls
            .iter()
            .find(|implementation| !implementation.generic_params.is_empty())
            .unwrap()
            .generic_params[0]
            .subject;
        let mut correspondence = NativeTypeCorrespondence::build(&source, &destination).unwrap();
        let mut target =
            etas_types::TypeInterner::from_store(destination.checked.type_store.as_ref().clone());
        let budget = etas_types::TypeSubstitutionBudget::new(1024, 1024, None);
        correspondence
            .reserve_parameters(&source, &[parameter], &mut target, &budget)
            .unwrap();
        let mapped = correspondence.declarations()[&parameter];
        assert_eq!(
            target.store().parameter_identity(mapped),
            source.native_type_parameters().get(&parameter)
        );
        assert!(matches!(
            target.store().parameter_identity(mapped).unwrap().owner(),
            etas_code::descriptor::GenericOwner::Implementation(_)
        ));
        let again = target.store().len();
        correspondence
            .reserve_parameters(&source, &[parameter], &mut target, &budget)
            .unwrap();
        assert_eq!(target.store().len(), again);
    }

    #[test]
    fn action_parameters_follow_their_effect_and_action_identity() {
        let (_, source, _) = catalog(
            "module app; effect Query { action<T> value(value: T) -> T; } effect Other { action<T> value(value: T) -> T; }",
        );
        let (_, target, _) = catalog(
            "module app; effect Other { action<T> value(value: T) -> T; } effect Query { action<T> value(value: T) -> T; }",
        );
        let correspondence = NativeTypeCorrespondence::build(&source, &target).unwrap();
        let parameters = |catalog: &DefinitionCatalog| {
            catalog
                .native_action_signatures()
                .unwrap()
                .into_iter()
                .filter(|action| action.effect.module() == ["app"])
                .map(|action| (action.effect, action.signature.generic_params[0].subject))
                .collect::<BTreeMap<_, _>>()
        };
        let targets = parameters(&target);
        for (effect, parameter) in parameters(&source) {
            assert_eq!(
                correspondence.declarations().get(&parameter),
                targets.get(&effect)
            );
        }
        let (_, source, _) = catalog(
            "module app; effect Query { action<T> value(value: T) -> T; action<U> value(value: Array<U>) -> U; }",
        );
        let (_, target, _) = catalog(
            "module app; effect Query { action<U> value(value: Array<U>) -> U; action<T> value(value: T) -> T; }",
        );
        let correspondence = NativeTypeCorrespondence::build(&source, &target).unwrap();
        let overload_parameters = |catalog: &DefinitionCatalog| {
            catalog
                .native_action_signatures()
                .unwrap()
                .into_iter()
                .filter(|action| action.effect.module() == ["app"])
                .map(|action| {
                    (
                        (action.effect, action.overload.unwrap()),
                        action.signature.generic_params[0].subject,
                    )
                })
                .collect::<BTreeMap<_, _>>()
        };
        let targets = overload_parameters(&target);
        assert_eq!(targets.len(), 2);
        for (identity, parameter) in overload_parameters(&source) {
            assert_eq!(
                correspondence.declarations().get(&parameter),
                targets.get(&identity)
            );
        }
    }

    #[test]
    fn signature_stage_correspondence_preserves_nominal_and_effect_identities() {
        let (source, source_catalog, source_signatures) = catalog(
            "module app; type A; type B; flow run() -> unit ![Console::stdout_write] { perform Console::stdout_write(\"a\"); return; }",
        );
        let (target, target_catalog, target_signatures) = catalog(
            "module app; type B; type A; flow run() -> unit ![Console::stdout_write] { perform Console::stdout_write(\"b\"); return; }",
        );
        let mut source_input = DescriptorInput::from(source.as_ref()).without_effects();
        let mut target_input = DescriptorInput::from(target.as_ref()).without_effects();
        source_input.types = &source_signatures.facts;
        source_input.type_store = &source_signatures.store;
        target_input.types = &target_signatures.facts;
        target_input.type_store = &target_signatures.store;
        let source_identities =
            crate::code::identity::DefinitionIdentityIndex::from_input_with_limits(
                source_input,
                &source_catalog.origins,
                DescriptorLimits::default(),
            )
            .unwrap();
        let target_identities =
            crate::code::identity::DefinitionIdentityIndex::from_input_with_limits(
                target_input,
                &target_catalog.origins,
                DescriptorLimits::default(),
            )
            .unwrap();
        let correspondence = NativeTypeCorrespondence::from_inputs(
            source_input,
            &source_identities,
            target_input,
            &target_identities,
        )
        .unwrap();
        for name in ["A", "B"] {
            assert_eq!(
                correspondence.declarations().get(&nominal(&source, name)),
                Some(&nominal(&target, name))
            );
        }
        assert_eq!(
            correspondence
                .effect_names()
                .get("Console.stdout_write")
                .map(String::as_str),
            Some("Console.stdout_write")
        );
        let complete = NativeTypeCorrespondence::build(&source_catalog, &target_catalog).unwrap();
        for name in ["A", "B"] {
            assert_eq!(
                correspondence.declarations().get(&nominal(&source, name)),
                complete.declarations().get(&nominal(&source, name))
            );
        }
        assert_eq!(correspondence.effect_names(), complete.effect_names());
    }

    #[test]
    fn an_unresolved_same_named_type_is_not_a_declaration_identity() {
        let (checked, catalog, _) = catalog("module app; type A; flow run() -> unit { return; }");
        let id = nominal(&checked, "A");
        let Some(Type::Nominal(known)) = checked.type_store.get(id) else {
            panic!("nominal type");
        };
        let mut types = etas_types::TypeInterner::from_store((*checked.type_store).clone());
        let unresolved = types.intern(Type::Named(etas_types::NamedTypeRef {
            name: known.name.clone(),
            source_parameter: None,
        }));
        let types = types.into_store();
        let mapped = native_type_declarations(&types, &catalog.identities).collect::<Vec<_>>();
        assert!(mapped.iter().any(|(ty, _)| *ty == id));
        assert!(!mapped.iter().any(|(ty, _)| *ty == unresolved));
        let mut target = etas_types::TypeInterner::from_store(types.clone());
        let declarations = mapped.into_iter().map(|(ty, _)| (ty, ty)).collect();
        let effects = std::collections::HashMap::new();
        let mut relocation = etas_types::TypeSubstitutionEngine::relocating_materialized(
            etas_types::ty::TypeRelocationMaterializationInput {
                source: &types,
                target: &mut target,
                declaration_types: &declarations,
                effect_names: &effects,
            },
        );
        assert_eq!(
            relocation.substitute(unresolved),
            Err(etas_types::TypeSubstitutionError::MissingTypeIdentity(
                unresolved
            ))
        );
    }
}
