module app.main;
spec Rows { flow text(self, index: usize) -> string ![]; }
type NativeRows = { rows: Array<string> };
impl NativeRows ~ Rows {
    flow text(self, index: usize) -> string { return self.rows.get(index).unwrap_or(""); }
}
type Viewport = { source: ? ~ Rows };
type Frame = { body: Option<Viewport> };
impl Frame {
    flow text(self, index: usize) -> string {
        let view = match self.body { Some(value) => value, None() => { return ""; } };
        return view.source.text(index);
    }
}
type Scene = { frame: Frame };
type SavedScene = { key: string, scene: Scene };
agent Scenes = { saved: Array<SavedScene> };
impl Scenes {
    flow publish(var self, key: string, scene: Scene) -> unit {
        self.saved = self.saved.retain(item => item.key != key).push(SavedScene { key, scene });
    }
}
spec SceneSource { flow lookup(self, key: string) -> Option<Scene> ![]; }
impl Scenes ~ SceneSource { flow lookup(self, key: string) -> Option<Scene> { return self.saved.iter().find(item => item.key == key).map(item => item.scene); } }
flow display<S ~ SceneSource>(source: S, key: string) -> string {
    return match source.lookup(key) { Some(scene) => scene.frame.text(0), None() => "" };
}
flow main(args: Array<string>) -> i32 {
    let frame = Frame { body = Some(Viewport { source = NativeRows { rows = ["synthetic"] } }) };
    let scenes = Scenes { saved = [] };
    scenes.publish("one", Scene { frame });
    if display(scenes, "one") != "synthetic" { abort("forwarded surface failed"); }
    return 0;
}
