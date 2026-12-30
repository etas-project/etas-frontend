use super::{Frontend, SourcePackage, fs};

fn check(body: &str) -> etas_frontend::ProjectOutput {
    let package = SourcePackage::new();
    package.copy_maintained_library();
    fs::write(
        package.0.join("library/std/text/ui_ownership.es"),
        format!("module std.text;\n{body}"),
    )
    .unwrap();
    let mut input = package.load().input;
    input.environment.local_source_package =
        Some(etas_code::PackageKey::from_name_and_version("std", "0.11.0").unwrap());
    Frontend.check_standard_library_source(input)
}

#[test]
fn ui_owner_allows_local_aliases_and_child_wakers() {
    let output = check(
        r#"
import std.ui.{run, App, WindowOptions};
import std.task.{start, await};
flow main() -> unit {
    run((app: App) => {
        let alias = app;
        let wake = alias.waker();
        let task = start(() => wake.wake());
        let copy = app.waker();
        await(task);
        let w = app.open_window(WindowOptions { title= "test", width= 32.0, height= 32.0, min= None, max= None, fullscreen= false });
        let identity = w.id();
        let child = start(() => identity);
        let returned = await(child);
    });
}
"#,
    );
    assert!(output.diagnostics.is_empty(), "{:#?}", output.diagnostics);
    assert!(output.checked.is_some());
}

#[test]
fn resource_scope_rejects_waker_and_indirect_closure_escape() {
    let output = check(
        r#"
import std.ui.{run, App};
flow main() -> unit {
    let wake = run((app: App) => app.waker());
    let callback = run((app: App) => {
        let alias = app;
        return () => alias.waker();
    });
}
"#,
    );
    assert_eq!(
        output
            .diagnostics
            .iter()
            .filter(|d| d
                .message
                .contains("cannot escape its owning resource scope"))
            .count(),
        2,
        "{:#?}",
        output.diagnostics
    );
}

#[test]
fn owner_transfer_follows_closure_captures_and_frame_updates() {
    let output = check(
        r#"
import std.ui.{run, App, Frame, Size, Mesh};
import std.task.{start, await};
flow main() -> unit {
    run((app: App) => {
        let alias = app;
        let job = () => alias.waker();
        let child = start(job);
        let wake = await(child);
        let size = Size { width= 1.0, height= 1.0 };
        let frame = Frame::new(size);
        let plain = start(() => frame);
        let copy = await(plain);
        let image = app.create_image(std.ui.ImageData { size= std.ui.PixelSize { width= 1, height= 1 }, rgba= std.codec.text.utf8_encode("rgba") });
        var updated = frame;
        updated.draw_mesh(Mesh { vertices= [], indices= [], texture= Some(image) });
        let frozen = updated;
        let textured = start(() => frozen);
        let result = await(textured);
    });
}
"#,
    );
    assert_eq!(
        output
            .diagnostics
            .iter()
            .filter(|d| d.message.contains("cannot cross a task boundary"))
            .count(),
        2,
        "{:#?}",
        output.diagnostics
    );
}

#[test]
fn outer_storage_and_channel_aliases_do_not_extend_handle_lifetimes() {
    let output = check(
        r#"
import std.ui.{run, App, Waker};
import std.task.channel.Sender;

flow forward_wake(output: Sender<Waker>, owner: App) -> unit {
    let sent = output.try_send(owner.waker());
}

flow pass_to_channel(apps: Sender<App>, wakes: Sender<Waker>) -> unit {
    var escaped: Option<Waker> = None;
    run((app: App) => {
        let alias = wakes;
        let sent = alias.try_send(app.waker());
        forward_wake(alias, app);
        let crossing = apps.try_send(app);
        escaped = Some(app.waker());
    });
}
"#,
    );
    let messages = output
        .diagnostics
        .iter()
        .map(|d| d.message.as_str())
        .collect::<Vec<_>>();
    assert_eq!(
        messages
            .iter()
            .filter(|msg| msg.contains("cannot escape its owning resource scope"))
            .count(),
        4,
        "{messages:?}"
    );
    assert_eq!(
        messages
            .iter()
            .filter(|msg| msg.contains("cannot cross a task boundary"))
            .count(),
        1,
        "{messages:?}"
    );
}

#[test]
fn helper_returns_keep_borrows_through_match_arms_and_nested_scopes() {
    let output = check(
        r#"
import std.ui.{run, App, Waker};
flow maybe(app: App, enabled: bool) -> Option<Waker> ![] {
    return match enabled {
        true => Some(app.waker()),
        false => None,
    };
}
flow nested(app: App) -> Option<Waker> {
    return std.resource.scope(() => Some(app.waker()));
}
flow main(enabled: bool) -> unit {
    let first = run((app: App) => maybe(app, enabled));
    let second = run((app: App) => nested(app));
}
"#,
    );
    assert_eq!(
        output
            .diagnostics
            .iter()
            .filter(|d| d
                .message
                .contains("cannot escape its owning resource scope"))
            .count(),
        2,
        "{:#?}",
        output.diagnostics
    );
}

#[test]
fn method_local_borrow_does_not_taint_returned_plain_frame() {
    let output = check(
        r#"
import std.ui.{run, App, Frame, Size};
type Maker = { size: Size };
impl Maker {
    flow paint(self, app: App) -> Frame ![] {
        let wake = app.waker();
        return Frame::new(self.size);
    }
}
flow main() -> unit {
    let frame = run((app: App) => {
        let maker = Maker { size= Size { width= 20.0, height= 20.0 } };
        return maker.paint(app);
    });
}
"#,
    );
    assert!(output.diagnostics.is_empty(), "{:#?}", output.diagnostics);
    assert!(output.checked.is_some());
}
