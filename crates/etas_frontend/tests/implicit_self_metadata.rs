use etas_frontend::{Frontend, ProjectInput, SourceInput};

#[test]
fn source_generic_spec_method_evidence_survives_real_metadata_projection_and_binary_codec() {
    let output = Frontend.check_project(ProjectInput::single_source(SourceInput::anonymous(
        r#"
module api;
public spec Encoder {
    flow encode(self) -> i32;
    flow encode_with(self, amount: i32) -> i32;
    flow update(var self, amount: i32) -> unit ![];
}
public flow encode<T ~ Encoder>(value: T) -> i32 { return value::Encoder::encode(); }
public flow captured<T ~ Encoder>(value: T) -> (() -> i32 ![]) ![] {
    return () => value::Encoder::encode();
}
public flow choose(value: i32) -> i32 ![] { return value; }
public flow choose(first: i32, second: i32) -> i32 ![] { return first + second; }
flow main() -> unit { return; }
"#,
    )));
    assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
    let checked = output.checked.expect("checked producer");
    let update = checked
        .types
        .methods
        .entries()
        .find(|method| method.name == "update")
        .unwrap();
    assert_eq!(
        update.receiver,
        etas_types::method::MethodReceiver::Updating { slot: 0 }
    );
    let artifact = etas_frontend::build_package_metadata_artifact_from_checked(
        etas_frontend::PackageMetadataBuildInput {
            definition_origin: Some(etas_code::PackageKey::from_canonical_fingerprint(
                etas_code::CodeFingerprint::of_bytes("spec-evidence-producer", b"source"),
            )),
            package_id: "spec-evidence-producer".into(), package_version: "0.1.0".into(),
            package_edition: "2026".into(), compiler_version: etas_frontend::FRONTEND_COMPILER_VERSION.into(),
            source_payload_hash: "blake3:source".into(), manifest_hash: "blake3:manifest".into(),
            dependency_lock_hash: "blake3:lock".into(), bins: Vec::new(), dependencies: Vec::new(), tool_bindings: Vec::new(),
        }, &checked,
    ).expect("checked generic spec invocation must be exportable, not erased or replaced with a row-only summary");
    let (_, metadata) = etas_package_metadata::package_metadata_from_artifact(
        std::path::Path::new("producer.etasmeta"),
        &artifact.bytes,
    )
    .expect("binary evidence replay");
    let overloads = metadata
        .public_metadata
        .flows
        .iter()
        .filter(|flow| flow.path == ["api", "choose"])
        .collect::<Vec<_>>();
    assert_eq!(overloads.len(), 2);
    for flow in overloads {
        let definition = flow
            .definition
            .as_ref()
            .expect("canonical overload identity");
        assert_eq!(
            metadata
                .public_metadata
                .effect_summaries
                .iter()
                .filter(|summary| {
                    summary.item == flow.path && summary.definition.as_ref() == Some(definition)
                })
                .count(),
            1,
            "every overload must publish its own checked effect contract"
        );
    }
    let declaration = &metadata.public_metadata.spec_signatures[0];
    let update = declaration
        .methods
        .iter()
        .find(|method| method.name == "update")
        .unwrap();
    assert!(update.updating_receiver);
    assert_eq!(update.receiver_param, Some(0));
    for (name, parameters) in [
        ("encode", vec!["self"]),
        ("encode_with", vec!["self", "amount"]),
    ] {
        let method = declaration
            .methods
            .iter()
            .find(|method| method.name == name)
            .unwrap();
        assert!(!method.updating_receiver);
        let signature = method.signature.as_ref().unwrap();
        assert_eq!(signature.param_names, parameters);
    }
    let summary = metadata
        .public_metadata
        .effect_summaries
        .iter()
        .find(|summary| summary.item == ["api", "encode"])
        .expect("exported generic wrapper summary");
    let etas_package_metadata::ActionTrace::ParameterCall { parameter } = &summary.action_trace
    else {
        panic!(
            "the method invocation must remain explicit: {:?}",
            summary.action_trace
        );
    };
    let etas_package_metadata::CallableRequestTarget::SpecMethod(method) = parameter else {
        panic!("a spec method is not a positional callable parameter");
    };
    assert_eq!(method.spec, ["api", "Encoder"]);
    assert_eq!(method.method, "encode");
    assert_eq!(method.arity, 1);
    assert_eq!(method.receiver.kind, etas_package_metadata::TypeKind::Var);
    assert_eq!(method.receiver.name, "T");
    assert!(method.generic_arguments.is_empty());
    assert_eq!(method.callable_arguments.len(), 1);
    assert_eq!(method.callable_arguments[0].position, 0);
    assert_eq!(
        method.callable_arguments[0].sources.sources,
        [etas_package_metadata::CallableValueSource::Parameter(
            etas_package_metadata::CallableValueParameter {
                projection: None,
                scope: etas_package_metadata::CallableValueScope::Root,
                position: 0,
            },
        )],
    );
    assert!(method.callable_arguments[0].sources.values.is_empty());
    let requests = summary
        .handler_requests
        .as_ref()
        .expect("checked request template");
    assert!(requests.actions.is_empty());
    assert_eq!(requests.parameters.len(), 1);
    assert_eq!(&requests.parameters[0].parameter, parameter);
    let graph = metadata
        .public_metadata
        .effect_summaries
        .iter()
        .find(|summary| summary.item == ["api", "captured"])
        .and_then(|summary| summary.returned_callables.as_ref())
        .expect("returned method keeps its lexical receiver binding");
    assert!(
        graph
            .values
            .iter()
            .any(|node| node
                .parameter_bindings
                .iter()
                .any(|binding| binding.parameter
                    == etas_package_metadata::CallableValueParameter {
                        projection: None,
                        scope: etas_package_metadata::CallableValueScope::Root,
                        position: 0,
                    })),
        "method receiver capture was omitted from the lexical interface: {graph:?}"
    );
}
