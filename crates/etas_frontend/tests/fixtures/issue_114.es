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
type Pointer = { frame: Option<Frame> };
impl Pointer {
    flow text(self, index: usize) -> string { return self.frame.unwrap().text(index); }
}
type Scene = { frame: Frame };
type SavedScene = { key: string, scene: Scene };
agent Scenes = { saved: Array<SavedScene> };
impl Scenes {
    flow lookup(self, key: string) -> Option<Scene> {
        return self.saved.iter().find(item => item.key == key).map(item => item.scene);
    }
    flow publish(var self, key: string, scene: Scene) -> unit {
        self.saved = self.saved.retain(item => item.key != key).push(SavedScene { key, scene });
    }
}
flow main(args: Array<string>) -> i32 {
    let frame = Frame { body = Some(Viewport { source = NativeRows { rows = ["synthetic"] } }) };
    let pointer = Pointer { frame = Some(frame) };
    let scenes = Scenes { saved = [] };
    scenes.publish("one", Scene { frame });
    if pointer.text(0) != "synthetic" || scenes.lookup("one").unwrap().frame.text(0) != "synthetic" {
        abort("surface routing failed");
    }
    return 0;
}
