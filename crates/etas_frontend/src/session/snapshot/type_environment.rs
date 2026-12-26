use std::collections::{HashMap, HashSet};

use crate::artifact::fingerprint_text;
use etas_cache::ArtifactFingerprint;
use etas_types::{
    TypeFacts,
    method::{MethodReceiver, MethodTarget},
};
use serde::Serialize;

pub(super) fn fingerprint(facts: &TypeFacts) -> Result<ArtifactFingerprint, String> {
    let mut parts = Vec::new();
    append(&mut parts, "known-std-types", &facts.known_std_types)?;
    // Task-owner analysis also visits scope calls in enclosing bodies. Its
    // fallback lookup requires a unique associated candidate for this owner
    // and name, so retain that bucket even when another method joins it.
    let scoped = facts
        .methods
        .entries()
        .filter(|entry| {
            entry.receiver == MethodReceiver::Associated
                && match &entry.target {
                    MethodTarget::Source { symbol, .. } => {
                        facts.scoped_callbacks.contains_key(symbol)
                    }
                    MethodTarget::External { identity } => {
                        facts.external_scoped_methods.contains_key(identity)
                            || facts.external_resource_boundaries.contains_key(identity)
                    }
                    _ => false,
                }
        })
        .map(|entry| (entry.receiver_type, entry.name.as_str()))
        .collect::<HashSet<_>>();
    append(
        &mut parts,
        "scoped-callbacks",
        (
            sorted(&facts.scoped_callbacks),
            sorted(&facts.external_scoped_methods),
            sorted(&facts.external_resource_boundaries),
        ),
    )?;
    append(
        &mut parts,
        "shared-method-environment-v2",
        facts
            .methods
            .entries()
            .filter(|entry| {
                !entry.is_local_inherent()
                    || (entry.receiver == MethodReceiver::Associated
                        && scoped.contains(&(entry.receiver_type, entry.name.as_str())))
            })
            .collect::<Vec<_>>(),
    )?;
    append(&mut parts, "enum-layouts", sorted(&facts.enum_layouts))?;
    append(
        &mut parts,
        "action-signatures",
        sorted(&facts.action_signatures),
    )?;
    append(
        &mut parts,
        "qualified-actions",
        sorted(&facts.qualified_action_signatures),
    )?;
    append(&mut parts, "type-generics", sorted(&facts.type_generics))?;
    append(&mut parts, "signatures", sorted(&facts.spec_signatures))?;
    append(
        &mut parts,
        "parameter-bounds",
        sorted(&facts.type_param_bounds),
    )?;
    append(&mut parts, "std-aliases", sorted(&facts.std_spec_aliases))?;
    append(&mut parts, "std-impls", &facts.std_spec_impls)?;
    append(&mut parts, "checked-impls", &facts.checked_spec_impls)?;
    append(
        &mut parts,
        "impls",
        facts
            .spec_impls
            .iter()
            .map(|fact| {
                (
                    fact.self_type,
                    fact.spec_symbol,
                    &fact.args,
                    &fact.methods,
                    fact.impl_group,
                )
            })
            .collect::<Vec<_>>(),
    )?;
    append(
        &mut parts,
        "type-satisfactions",
        facts
            .type_spec_satisfactions
            .iter()
            .map(|fact| {
                (
                    fact.self_type,
                    fact.spec_symbol,
                    &fact.args,
                    fact.impl_group,
                )
            })
            .collect::<Vec<_>>(),
    )?;
    append(
        &mut parts,
        "callable-satisfactions",
        facts
            .callable_spec_satisfactions
            .iter()
            .map(|fact| {
                (
                    fact.item,
                    fact.symbol,
                    fact.spec_symbol,
                    &fact.args,
                    &fact.effect_bound,
                )
            })
            .collect::<Vec<_>>(),
    )?;
    append(
        &mut parts,
        "trace-conformances",
        facts
            .trace_spec_conformances
            .iter()
            .map(|fact| (fact.item, fact.symbol, &fact.target))
            .collect::<Vec<_>>(),
    )?;
    append(
        &mut parts,
        "external-aliases",
        sorted(&facts.external_specs.aliases),
    )?;
    let mut signatures = facts.external_specs.signatures.iter().collect::<Vec<_>>();
    signatures.sort_by(|(left, _), (right, _)| {
        (left.package, &left.path).cmp(&(right.package, &right.path))
    });
    append(&mut parts, "external-signatures", signatures)?;
    append(&mut parts, "external-impls", &facts.external_specs.impls)?;
    append(
        &mut parts,
        "external-std-identities",
        facts
            .external_specs
            .std_identities
            .iter()
            .collect::<Vec<_>>(),
    )?;
    append(
        &mut parts,
        "canonical-spec-signatures",
        sorted(&facts.canonical_specs.signatures),
    )?;
    append(
        &mut parts,
        "canonical-spec-impls",
        &facts.canonical_specs.impls,
    )?;
    append(
        &mut parts,
        "external-callables",
        facts
            .external_callable_spec_satisfactions
            .iter()
            .map(|fact| (&fact.item, &fact.spec, &fact.args))
            .collect::<Vec<_>>(),
    )?;
    append(
        &mut parts,
        "external-traces",
        facts
            .external_trace_spec_conformances
            .iter()
            .map(|fact| (&fact.item, &fact.target))
            .collect::<Vec<_>>(),
    )?;
    Ok(fingerprint_text(
        &parts.iter().map(String::as_str).collect::<Vec<_>>(),
    ))
}

fn sorted<K: Ord, V>(map: &HashMap<K, V>) -> Vec<(&K, &V)> {
    let mut bindings = map.iter().collect::<Vec<_>>();
    bindings.sort_by_key(|(key, _)| *key);
    bindings
}

fn append(parts: &mut Vec<String>, name: &str, value: impl Serialize) -> Result<(), String> {
    parts.push(format!(
        "{name}:{}",
        serde_json::to_string(&value)
            .map_err(|error| format!("invalid checked spec environment: {error}"))?
    ));
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn external_spec_method_changes_environment_fingerprint() {
        use etas_types::facts::specs::{
            ExternalSpecIdentity, ExternalSpecSignatureFact, SpecMethodFact, SpecMethodIdentity,
        };
        let identity = ExternalSpecIdentity {
            package: 1,
            path: vec!["dep".into(), "Show".into()],
        };
        let mut facts = TypeFacts::default();
        facts.external_specs.signatures.insert(
            identity.clone(),
            ExternalSpecSignatureFact {
                kind: etas_types::SpecKind::TypeSpec,
                param_names: vec![],
                generic_params: vec![],
                methods: vec![SpecMethodFact {
                    updating_receiver: false,
                    receiver_param: None,
                    identity: SpecMethodIdentity::External {
                        package: 1,
                        path: vec!["dep".into(), "Show".into(), "show".into()],
                    },
                    name: "show".into(),
                    parameter_names: vec!["self".into()],
                    signature: Some(etas_types::CallableSignature {
                        parameter_interface: None,
                        generic_params: vec![],
                        params: vec![etas_types::TypeId(1)],
                        output: etas_types::TypeId(2),
                        effects: None,
                        requested_actions: None,
                    }),
                }],
                super_specs: vec![],
            },
        );
        let before = fingerprint(&facts).unwrap();
        let mut renamed = facts.clone();
        renamed
            .external_specs
            .signatures
            .get_mut(&identity)
            .unwrap()
            .methods[0]
            .parameter_names[0] = "receiver".into();
        assert_ne!(before, fingerprint(&renamed).unwrap());
        facts
            .external_specs
            .signatures
            .get_mut(&identity)
            .unwrap()
            .methods[0]
            .signature
            .as_mut()
            .unwrap()
            .output = etas_types::TypeId(3);
        assert_ne!(before, fingerprint(&facts).unwrap());
    }

    #[test]
    fn canonical_spec_evidence_changes_environment_fingerprint() {
        let original = TypeFacts::default();
        let mut modified = original.clone();
        let key = etas_code::DefinitionKey::new(
            etas_code::PackageKey::from_name_and_version("caller", "1.0.0").unwrap(),
            vec!["app".into()],
            vec!["Allowed".into()],
            etas_code::DefinitionKind::Spec,
        )
        .unwrap();
        modified.canonical_specs.signatures.insert(
            key.clone(),
            etas_types::facts::specs::CanonicalSpecSignatureFact {
                kind: etas_types::SpecKind::TypeSpec,
                param_names: vec![],
                param_kinds: vec![],
                param_bounds: vec![],
                super_specs: vec![],
            },
        );
        assert_ne!(
            fingerprint(&original).unwrap(),
            fingerprint(&modified).unwrap()
        );
        let before_impl = fingerprint(&modified).unwrap();
        modified
            .canonical_specs
            .impls
            .push(etas_types::facts::specs::CanonicalSpecImplFact {
                generic_params: Vec::new(),
                self_type: etas_types::TypeId(1),
                spec: key,
                args: vec![],
            });
        assert_ne!(before_impl, fingerprint(&modified).unwrap());
    }
}
