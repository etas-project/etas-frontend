use etas_code::PackageKey;
use etas_types::Type;

use super::{BoundDeclaration, DefinitionIdentityIndex, GenericDeclaration, TypeDeclaration};
use crate::code::descriptor::{DescriptorInput, ProjectionError};

impl DefinitionIdentityIndex {
    pub(super) fn bind_foreign_types(
        &mut self,
        checked: DescriptorInput<'_>,
    ) -> Result<(), ProjectionError> {
        let Some(bindings) = checked.foreign_type_bindings else {
            if !checked.types.canonical_specs.signatures.is_empty()
                || !checked.types.canonical_specs.impls.is_empty()
            {
                return Err(ProjectionError::MissingIdentity(
                    "canonical spec origin proof".into(),
                ));
            }
            return Ok(());
        };
        for identity in checked.types.canonical_specs.signatures.keys() {
            if !bindings.verifies_spec(identity) {
                return Err(ProjectionError::MissingIdentity(
                    "canonical spec origin proof".into(),
                ));
            }
        }
        for implementation in &checked.types.canonical_specs.impls {
            if !checked
                .types
                .canonical_specs
                .signatures
                .contains_key(&implementation.spec)
                || !bindings.verifies_spec(&implementation.spec)
            {
                return Err(ProjectionError::MissingIdentity(
                    "canonical spec implementation proof".into(),
                ));
            }
        }
        for (ty, identity, source, catalog) in bindings.iter() {
            if catalog?.native_type_declaration(source) != Some(identity)
                || checked.type_store.nominal_identity(ty) != Some(identity)
            {
                return Err(ProjectionError::MissingIdentity(format!(
                    "foreign checked type {ty:?}"
                )));
            }
            if let Some(existing) = self.types.get(&ty) {
                if existing.identity != *identity {
                    return Err(ProjectionError::Invalid(
                        "foreign type conflicts with a checked declaration".into(),
                    ));
                }
                continue;
            }
            if !matches!(
                checked.type_store.get(ty),
                Some(Type::Nominal(_) | Type::Enum(_))
            ) {
                return Err(ProjectionError::MissingType(ty));
            }
            let parameters = checked.types.type_generics.get(&ty).ok_or_else(|| {
                ProjectionError::MissingIdentity(format!("foreign type parameters {identity:?}"))
            })?;
            let declaration = TypeDeclaration {
                identity: identity.clone(),
                parameters: parameters
                    .iter()
                    .map(|parameter| GenericDeclaration {
                        name: parameter.name.clone(),
                        subject: Some(parameter.subject),
                        effect: parameter.kind == etas_types::CallableGenericParamKind::Effect,
                        bounds: parameter
                            .bounds
                            .iter()
                            .cloned()
                            .map(BoundDeclaration::Checked)
                            .collect(),
                    })
                    .collect(),
                alias: None,
                checked_type: Some(ty),
                standard: None,
            };
            self.types.insert(ty, declaration);
        }
        Ok(())
    }

    pub(super) fn bind_external_types(
        &mut self,
        checked: DescriptorInput<'_>,
        standard_package: PackageKey,
    ) -> Result<(), ProjectionError> {
        let external_identities = checked
            .types
            .reflection_declaration_identities
            .values()
            .collect::<std::collections::HashSet<_>>();
        let bound_identities = self
            .paths
            .values()
            .collect::<std::collections::HashSet<_>>();
        for (ty, identity) in &checked.types.reflection_type_identities {
            if identity.package() == standard_package {
                continue;
            }
            if let Some(declaration) = self.types.get(ty) {
                if declaration.identity != *identity {
                    return Err(ProjectionError::Invalid(
                        "checked type has conflicting source and external identities".into(),
                    ));
                }
                continue;
            }
            if !external_identities.contains(identity) || !bound_identities.contains(identity) {
                return Err(ProjectionError::MissingIdentity(format!(
                    "external type declaration {identity:?}"
                )));
            }
            let name = match checked.type_store.get(*ty) {
                Some(Type::Nominal(nominal)) => &nominal.name,
                Some(Type::Enum(enumeration)) => &enumeration.name,
                _ => return Err(ProjectionError::MissingType(*ty)),
            };
            let parameters = checked.types.type_generics.get(ty).ok_or_else(|| {
                ProjectionError::MissingIdentity(format!(
                    "checked external type generics {identity:?}"
                ))
            })?;
            let declaration = TypeDeclaration {
                identity: identity.clone(),
                parameters: parameters
                    .iter()
                    .map(|parameter| GenericDeclaration {
                        name: parameter.name.clone(),
                        subject: Some(parameter.subject),
                        effect: parameter.kind == etas_types::CallableGenericParamKind::Effect,
                        bounds: parameter
                            .bounds
                            .iter()
                            .cloned()
                            .map(BoundDeclaration::Checked)
                            .collect(),
                    })
                    .collect(),
                alias: None,
                checked_type: Some(*ty),
                standard: None,
            };
            if let Some(previous) = self.type_names.get(name)
                && previous.identity != *identity
            {
                return Err(ProjectionError::Invalid(format!(
                    "external type `{name}` has conflicting checked identities: {:?} and {identity:?}",
                    previous.identity,
                )));
            }
            self.type_names.insert(name.clone(), declaration.clone());
            self.types.insert(*ty, declaration);
        }
        Ok(())
    }
}
