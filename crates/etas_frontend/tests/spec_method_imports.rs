use etas_frontend::{Frontend, ModulePath, ProjectInput, SourceInput};

#[test]
fn generic_spec_method_and_handler_share_reexported_sandbox_identity() {
    use etas_frontend::code::identity::{standard_definition_key, standard_package_key};
    use etas_frontend::{CheckRequest, FrontendSession};
    let registry = etas_std::standard_registry();
    let sandbox = registry
        .lookup_qualified(&["std", "host", "sandbox", "DefaultCommandSandbox"])
        .unwrap();
    let key = standard_definition_key(&registry, standard_package_key(&registry).unwrap(), sandbox)
        .unwrap()
        .unwrap();
    let sandbox = sandbox.id;
    let mut builder = etas_std::StdRegistryBuilder::from_registry(registry);
    builder.bind_declaration(sandbox, key);
    let command = builder.module(&["std", "command"], "Command facade");
    builder
        .re_export(command, "DefaultCommandSandbox", sandbox)
        .unwrap();
    let mut session = FrontendSession::with_std_registry(builder.finish().into());
    let project = session.open_project(ProjectInput::single_source(SourceInput::anonymous(
        r#"
module app.main;
import std.command.DefaultCommandSandbox;
public effect Query { action execute() -> i32; }
public spec Runner {
    flow run(self) -> i32 ![Command::run<DefaultCommandSandbox>];
}
public flow bind<R ~ Runner>(runner: R) -> ![Query => Command::run<DefaultCommandSandbox>] ![] {
    return handler { Query::execute() => runner.run(); };
}
public flow main(args: Array<string>) -> i32 { return 0; }
"#,
    )));
    let output = session
        .check(project, CheckRequest::one_shot())
        .unwrap()
        .output;
    assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
}

#[test]
fn unused_grouped_imports_do_not_change_generic_spec_method_summaries() {
    let helper = include_str!("fixtures/method_resolution/import_layout/helper.es");
    let library = include_str!("fixtures/method_resolution/import_layout/library.es");
    let main = include_str!("fixtures/method_resolution/import_layout/main.es");
    for effectful in [false, true] {
        for grouped in [false, true] {
            for selected in [false, true] {
                for order in [
                    [0, 1, 2],
                    [2, 0, 1],
                    [1, 2, 0],
                    [0, 2, 1],
                    [1, 0, 2],
                    [2, 1, 0],
                ] {
                    let library = if grouped {
                        library.to_owned()
                    } else {
                        library.replace("helper.{First, Second}", "helper.First")
                    };
                    let main = if selected {
                        main.replace("value.read()", "value::Reader::read()")
                    } else {
                        main.to_owned()
                    };
                    let (library, main) = if effectful {
                        (
                            library.replace("![]", "![Console::stdout_write]").replace(
                                "return 21;",
                                "perform Console::stdout_write(\"read\"); return 21;",
                            ),
                            main.replace("![]", "![Console::stdout_write]"),
                        )
                    } else {
                        (library, main)
                    };
                    let mut input = ProjectInput::single_source(SourceInput::anonymous(&main));
                    input.entry.module = Some(ModulePath {
                        segments: vec!["app".into(), "main".into()],
                    });
                    let sources = [
                        ("src/helper.es", helper),
                        ("src/library.es", library.as_str()),
                        ("src/app/main.es", main.as_str()),
                    ];
                    input.sources = order
                        .into_iter()
                        .enumerate()
                        .map(|(index, source)| {
                            let (path, text) = sources[source];
                            let mut source = SourceInput::anonymous(text);
                            source.id = etas_core::SourceId(index as u32);
                            source.path = Some(path.into());
                            source
                        })
                        .collect();
                    let output = Frontend.check_project(input);
                    assert!(
                        output.diagnostics.is_empty(),
                        "effectful={effectful}, grouped={grouped}, selected={selected}, order={order:?}: {:?}",
                        output.diagnostics
                    );
                    let checked = output.checked.unwrap();
                    let summary = &checked.effects.item_effects[&checked.entry.unwrap()];
                    let expected = checked
                        .effects
                        .performed_actions
                        .values()
                        .map(|fact| fact.invocation.clone())
                        .collect();
                    assert_eq!(summary.escaping_effects.effects, expected);
                    assert_eq!(summary.requested_actions.effects, expected);
                    assert_eq!(
                        summary.escaping_effects.effects.iter().count(),
                        usize::from(effectful)
                    );
                    assert!(
                        if effectful {
                            matches!(
                                summary.action_trace,
                                etas_effects::ActionTraceDomain::Event(_)
                            )
                        } else {
                            matches!(summary.action_trace, etas_effects::ActionTraceDomain::Empty)
                        },
                        "{:?}",
                        summary.action_trace
                    );
                    assert_eq!(checked.types.checked_method_calls.len(), 1);
                }
            }
        }
    }
}
