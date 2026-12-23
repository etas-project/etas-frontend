use super::*;
use etas_code::{
    CallableId, CodeFingerprint, DefinitionKey, DefinitionKind, ImplementationKey, MethodId,
    PackageKey,
    descriptor::{
        BuiltinTypeInfo, CallableHeaderInfo, DescriptorGraphInput, GenericOwner,
        GenericParameterInfo, GenericParameterKind, GenericParameterRef, ParameterInfo,
        SignatureInfo, TypeInfo, TypeInfoRef,
    },
};
use etas_core::{SourceFile, SourceId};
use etas_types::{
    CallableSignature, GenericInstantiationFact, TypeConstructorId, TypeInterner, TypeOutput,
    facts::CheckedMethodCallFact,
    method::{MethodEvidence, MethodReceiver, MethodTarget},
    ty::CanonicalTypeParameterIdentity,
};

fn method(header: u8) -> MethodId {
    let package = PackageKey::from_name_and_version("std", "0.16.0").unwrap();
    let module = vec!["std".into(), "compiler".into()];
    let subject = DefinitionKey::new(
        package,
        module.clone(),
        vec!["CallableDef".into()],
        DefinitionKind::Type,
    )
    .unwrap();
    let implementation = ImplementationKey::new(
        package,
        module,
        subject,
        None,
        CodeFingerprint::from_bytes([header; 32]),
    )
    .unwrap();
    MethodId::new(implementation, "with_body".into()).unwrap()
}

fn descriptor(interner: &mut TypeInterner, argument: TypeId) -> (TypeId, TypeId) {
    let family = interner.intern(Type::Nominal(etas_types::NominalTypeRef {
        name: "std.compiler.CallableDef".into(),
        params: vec!["F".into()],
        representation: None,
        read_only_erased_view: false,
    }));
    let definition = interner.intern(Type::Applied {
        constructor: TypeConstructorId(family.0),
        args: vec![argument],
    });
    (family, definition)
}

#[test]
fn external_descriptor_matches_only_its_implementation_binder() {
    let owner = GenericOwner::Implementation(method(1).implementation().clone());
    let mut interner = TypeInterner::new();
    let parameter = interner
        .intern_canonical_parameter(
            CanonicalTypeParameterIdentity::new_scoped(owner.clone(), 0).unwrap(),
            "F".into(),
        )
        .unwrap();
    let (family, definition) = descriptor(&mut interner, parameter);
    let scalar = interner.primitive(etas_types::PrimitiveType::I32);
    let concrete = interner.intern(Type::Function(etas_types::FlowType {
        input: vec![scalar],
        output: scalar,
        effects: None,
    }));
    let mut types = TypeOutput {
        store: interner.into_store().into(),
        ..Default::default()
    };
    std::sync::Arc::make_mut(&mut types.facts)
        .known_std_types
        .code
        .callable_definition = Some(family);
    let hir = etas_hir::HirRevision::try_new(etas_hir::HirProgram::default()).unwrap();
    let std = etas_std::standard_registry();
    let registry = crate::EffectRegistry::with_standard_effects_from(&std);
    let semantics = EffectSemantics::new(&hir, &types, &std, &registry, &[], &[]);
    // The method has no generics of its own. The implementation supplies F.
    let graph = DescriptorGraphInput {
        binders: vec![GenericParameterInfo {
            owner,
            position: 0,
            name: "F".into(),
            kind: GenericParameterKind::Type,
            bounds: vec![],
        }],
        types: vec![
            TypeInfo::Parameter(GenericParameterRef(0)),
            TypeInfo::Builtin {
                constructor: BuiltinTypeInfo::CallableDefinition,
                arguments: vec![TypeInfoRef(0)],
            },
            TypeInfo::Function(SignatureInfo {
                generics: vec![],
                parameters: vec![ParameterInfo {
                    name: Some("self".into()),
                    ty: TypeInfoRef(1),
                    default: None,
                }],
                output: TypeInfoRef(1),
                declared_output: None,
                effects: None,
            }),
        ],
        ..Default::default()
    };
    graph.validate(Default::default()).unwrap();
    let check = |id| {
        let contract = crate::ExternalCallableContract {
            descriptor_fingerprint: CodeFingerprint::from_bytes([1; 32]),
            graph: graph.clone().into(),
            header: CallableHeaderInfo {
                id: CallableId::method(id),
                signature: TypeInfoRef(2),
                analysis: Default::default(),
            }
            .into(),
            definition_paths: Default::default(),
        };
        semantics.external_callback_outcomes(
            &contract,
            &EffectSummary::local(),
            &etas_types::FlowType {
                input: vec![definition],
                output: definition,
                effects: None,
            },
            Span::empty(SourceId(0), etas_core::TextSize::ZERO),
            &[("F".into(), concrete)],
            &[],
        )
    };
    assert!(check(method(1)).is_ok());
    assert!(check(method(2)).is_err());
}

#[test]
fn only_verified_with_body_preserves_the_receivers_frozen_contract() {
    let parsed = etas_syntax::parse_program(SourceFile::new(
        SourceId(0),
        None,
        "flow edit(draft: D, body: Block) -> D { return draft.with_body(body); }",
    ));
    assert!(parsed.diagnostics.is_empty());
    let hir = etas_hir::HirRevision::try_new(etas_hir::lower_program(&parsed.value)).unwrap();
    let (expr, receiver) = hir
        .exprs
        .iter()
        .find_map(|(id, node)| match node {
            HirExpr::MethodCall { receiver, .. } => Some((id, *receiver)),
            _ => None,
        })
        .unwrap();
    let mut interner = TypeInterner::new();
    let scalar = interner.primitive(etas_types::PrimitiveType::I32);
    let signature = interner.intern(Type::Function(etas_types::FlowType {
        input: vec![scalar],
        output: scalar,
        effects: None,
    }));
    let (family, definition) = descriptor(&mut interner, signature);
    let block = interner.intern(Type::Nominal(etas_types::NominalTypeRef {
        name: "std.compiler.SyntaxBlock".into(),
        params: vec![],
        representation: None,
        read_only_erased_view: false,
    }));
    let mut types = TypeOutput {
        store: interner.into_store().into(),
        ..Default::default()
    };
    let facts = std::sync::Arc::make_mut(&mut types.facts);
    facts.known_std_types.code.callable_definition = Some(family);
    facts.known_std_types.code.syntax_block = Some(block);
    facts
        .expr_types
        .extend([(expr, definition), (receiver, definition)]);
    facts.checked_method_calls.insert(
        expr,
        CheckedMethodCallFact {
            kind: Default::default(),
            request_context: None,
            defaults: vec![],
            target: MethodTarget::External {
                identity: method(1),
            },
            receiver: MethodReceiver::Value { slot: 0 },
            receiver_type: definition,
            signature: CallableSignature {
                parameter_interface: None,
                generic_params: vec![],
                params: vec![definition, block],
                output: definition,
                effects: None,
                requested_actions: None,
            },
            argument_slots: vec![1],
            owner_bindings: vec![],
            instantiation: GenericInstantiationFact {
                type_bindings: vec![],
                effect_row_bindings: vec![],
                deferred_effect_row_obligations: vec![],
            },
            evidence: MethodEvidence::Inherent,
        },
    );
    let std = etas_std::standard_registry();
    let registry = crate::EffectRegistry::with_standard_effects_from(&std);
    let mut state = EffectState::default();
    let unit = EffectUnit::Item(hir.items.iter().next().unwrap().0);
    state
        .local_latent_values
        .record_value_sources(receiver, [LatentSource::Unit(unit)]);
    let sources = |types: &TypeOutput| {
        EffectSemantics::new(&hir, types, &std, &registry, &[], &[])
            .definition_contract_sources(&state, expr)
    };
    assert_eq!(sources(&types), None);
    std::sync::Arc::make_mut(&mut types.facts)
        .external_execution_roles
        .insert(method(1), etas_std::StdExecutionRole::AgentWithBody);
    assert_eq!(sources(&types), None);
    std::sync::Arc::make_mut(&mut types.facts)
        .external_execution_roles
        .insert(method(1), etas_std::StdExecutionRole::CallableWithBody);
    assert_eq!(
        sources(&types),
        Some(vec![LatentSource::FrozenContract {
            unit,
            reference: None,
            environment: None
        }])
    );
}
