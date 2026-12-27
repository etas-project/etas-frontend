use std::{collections::HashMap, hash::BuildHasher};

use etas_code::descriptor::{
    GenericOwner, GenericParameterInfo, GenericParameterKind, GenericParameterRef,
};
use etas_types::TypeId;

use super::{DefinitionDescriptorProjector, ProjectionError, project::Work};
use crate::code::identity::GenericDeclaration;

pub(super) struct Scope {
    pub owner: GenericOwner,
    pub binders: HashMap<String, GenericParameterRef>,
    pub type_parameters: HashMap<TypeId, GenericParameterRef>,
    pub own_binders: Vec<GenericParameterRef>,
    parameters: Vec<GenericDeclaration>,
}

impl DefinitionDescriptorProjector<'_> {
    fn push_scope(&mut self, scope: Scope) -> usize {
        let index = self.scopes.len();
        let key = self.scope_index.hasher().hash_one(&scope.owner);
        self.scope_index.entry(key).or_default().push(index);
        self.scopes.push(scope);
        index
    }

    // Keep only indices here rather than a second copy of each owner's paths.
    // A hash selects candidates. Full identity and declaration order decide.
    fn owner_scopes<'s>(&'s self, owner: &'s GenericOwner) -> impl Iterator<Item = usize> + 's {
        let key = self.scope_index.hasher().hash_one(owner);
        self.scope_index
            .get(&key)
            .into_iter()
            .flatten()
            .copied()
            .filter(move |&index| &self.scopes[index].owner == owner)
    }

    pub(super) fn first_scope(&self, owner: &GenericOwner) -> Option<usize> {
        self.owner_scopes(owner).next()
    }

    pub(super) fn callable_scope(
        &mut self,
        owner: GenericOwner,
        parameters: &[GenericDeclaration],
    ) -> Result<usize, ProjectionError> {
        let inherited = if let GenericOwner::Method(method) = &owner {
            self.identities
                .method_owner_parameters(method)
                .map(|parameters| {
                    (
                        GenericOwner::Implementation(method.implementation().clone()),
                        parameters.to_vec(),
                    )
                })
        } else {
            None
        };
        let inherited = inherited
            .map(|(owner, parameters)| {
                let parent = if let Some(scope) = self.first_scope(&owner) {
                    if self.scopes[scope].parameters.len() != parameters.len()
                        || self.scopes[scope]
                            .parameters
                            .iter()
                            .zip(&parameters)
                            .any(|(a, b)| a.effect != b.effect)
                    {
                        return Err(ProjectionError::Invalid(
                            "implementation has inconsistent checked binders".into(),
                        ));
                    }
                    scope
                } else {
                    self.scope(owner, &parameters)?
                };
                Ok((parent, parameters))
            })
            .transpose()?;
        let scope = self.scope(owner, parameters)?;
        if let Some((parent, parameters)) = inherited {
            for (parameter, binder) in parameters
                .iter()
                .zip(self.scopes[parent].own_binders.clone())
            {
                if let Some(subject) = parameter.subject {
                    self.scopes[scope].type_parameters.insert(subject, binder);
                }
                // Row tails retain lexical names. Keep the impl binder's
                // canonical identity without treating it as a method argument.
                if parameter.effect {
                    self.scopes[scope]
                        .binders
                        .entry(parameter.name.clone())
                        .or_insert(binder);
                }
            }
        }
        Ok(scope)
    }

    pub(super) fn scope(
        &mut self,
        owner: GenericOwner,
        parameters: &[GenericDeclaration],
    ) -> Result<usize, ProjectionError> {
        // Alpha-renamed headers may have distinct lexical names. Prefer the
        // earliest exact match, falling back to the first scope for this owner.
        let mut first = None;
        let existing = self
            .owner_scopes(&owner)
            .find(|&index| {
                first.get_or_insert(index);
                let scope = &self.scopes[index];
                scope.parameters.len() == parameters.len()
                    && scope
                        .parameters
                        .iter()
                        .zip(parameters)
                        .all(|(a, b)| a.name == b.name && a.effect == b.effect)
            })
            .or(first);
        if let Some(mut scope) = existing {
            let previous = self.scopes[scope].parameters.clone();
            if previous.len() != parameters.len()
                || previous
                    .iter()
                    .zip(parameters)
                    .any(|(a, b)| a.effect != b.effect)
            {
                return Err(ProjectionError::Invalid(format!(
                    "one definition identity has conflicting generic binders: {owner:?}; previous={:?}; incoming={:?}",
                    previous
                        .iter()
                        .map(|p| (&p.name, p.effect))
                        .collect::<Vec<_>>(),
                    parameters
                        .iter()
                        .map(|p| (&p.name, p.effect))
                        .collect::<Vec<_>>(),
                )));
            }
            if previous
                .iter()
                .zip(parameters)
                .any(|(a, b)| a.bounds != b.bounds)
                && self.binder_contract(owner.clone(), &previous)?
                    != self.binder_contract(owner.clone(), parameters)?
            {
                return Err(ProjectionError::Invalid(format!(
                    "one definition identity has conflicting generic bounds: {owner:?}"
                )));
            }
            if previous
                .iter()
                .zip(parameters)
                .any(|(a, b)| a.name != b.name)
            {
                // Alpha-renamed source headers share canonical owner/position
                // binders, but retain separate lexical name environments.
                let own_binders = self.scopes[scope].own_binders.clone();
                let type_parameters = self.scopes[scope].type_parameters.clone();
                scope = self.push_scope(Scope {
                    owner: owner.clone(),
                    binders: parameters
                        .iter()
                        .zip(&own_binders)
                        .map(|(parameter, binder)| (parameter.name.clone(), *binder))
                        .collect(),
                    type_parameters,
                    own_binders,
                    parameters: parameters.to_vec(),
                });
            }
            // A declaration can have both an imported signature and a linked
            // source signature. Their local parameter IDs share one portable
            // owner/position, while each checked type needs its scoped origin.
            for (parameter, binder) in parameters
                .iter()
                .zip(self.scopes[scope].own_binders.clone())
            {
                if let Some(subject) = parameter.subject {
                    if !matches!(
                        self.checked.type_store.get(subject),
                        Some(etas_types::Type::Var(_) | etas_types::Type::Named(_))
                    ) {
                        return Err(ProjectionError::Invalid(format!(
                            "generic binder subject is not a parameter: {:?}",
                            self.checked.type_store.get(subject)
                        )));
                    }
                    if self.scopes[scope]
                        .type_parameters
                        .insert(subject, binder)
                        .is_some_and(|old| old != binder)
                    {
                        return Err(ProjectionError::Invalid(
                            "conflicting checked generic parameter identity".into(),
                        ));
                    }
                }
            }
            return Ok(scope);
        }
        self.ensure_nodes(parameters.len())?;
        let scope = self.push_scope(Scope {
            owner: owner.clone(),
            binders: HashMap::new(),
            type_parameters: HashMap::new(),
            own_binders: Vec::with_capacity(parameters.len()),
            parameters: parameters.to_vec(),
        });
        for (position, parameter) in parameters.iter().enumerate() {
            self.node()?;
            self.text(&parameter.name)?;
            let target = GenericParameterRef(self.binders.len() as u32);
            if let Some(subject) = parameter.subject
                && self.scopes[scope]
                    .type_parameters
                    .insert(subject, target)
                    .is_some()
            {
                return Err(ProjectionError::Invalid(
                    "duplicate checked generic parameter identity".into(),
                ));
            }
            if self.scopes[scope]
                .binders
                .insert(parameter.name.clone(), target)
                .is_some()
            {
                return Err(ProjectionError::Invalid(
                    "duplicate checked generic binder name".into(),
                ));
            }
            self.scopes[scope].own_binders.push(target);
            self.binders.push(GenericParameterInfo {
                owner: owner.clone(),
                position: position as u32,
                name: parameter.name.clone(),
                kind: if parameter.effect {
                    GenericParameterKind::EffectRow
                } else {
                    GenericParameterKind::Type
                },
                bounds: Vec::new(),
            });
            self.work.push(Work::Bounds {
                declaration: parameter.clone(),
                scope,
                target,
            });
        }
        Ok(scope)
    }

    fn binder_contract(
        &self,
        owner: GenericOwner,
        parameters: &[GenericDeclaration],
    ) -> Result<etas_code::CodeFingerprint, ProjectionError> {
        use etas_code::descriptor::{PrimitiveInfo, SignatureInfo, TypeInfo};
        // Compare portable declarations: linked Source and imported External
        // spec references can name the same canonical bound.
        let mut projection = Self::from_input(self.checked, self.identities, self.limits);
        let scope = projection.callable_scope(owner, parameters)?;
        let unit = projection.reserve_type()?;
        projection.types[unit.0 as usize] = Some(TypeInfo::Primitive(PrimitiveInfo::Unit));
        let root = projection.reserve_type()?;
        projection.types[root.0 as usize] = Some(TypeInfo::Function(SignatureInfo {
            generics: projection.scopes[scope].own_binders.clone(),
            parameters: Vec::new(),
            output: unit,
            declared_output: None,
            effects: None,
        }));
        Ok(projection.finish()?.type_fingerprint(root)?)
    }
}
