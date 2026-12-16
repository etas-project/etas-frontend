module app.main;
spec Rows { flow text(self, index: usize) -> string ![]; }
type NativeRows = {};
impl NativeRows ~ Rows { flow text(self, index: usize) -> string { return "synthetic"; } }
type Viewport = { source: ? ~ Rows };
type Frame = { body: Option<Viewport>, layers: Array<usize> };
impl Frame {
    flow empty() -> Frame { return Frame { body = None(), layers = [] }; }
    flow text(self, index: usize) -> string {
        let view = match self.body { Some(value) => value, None() => { return ""; } };
        return view.source.text(index);
    }
    flow with_layers(self, overlay: Frame, status: Frame) -> Frame {
        return self { layers = self.layers.extend(overlay.layers).extend(status.layers) };
    }
}
type Screen = { base: Frame, editor: Frame, status: Frame };
impl Screen {
    flow new(base: Frame) -> Screen { return Screen { base, editor = Frame::empty(), status = Frame::empty() }; }
    flow snapshot(self) -> Frame { return self.base.with_layers(self.editor, self.status); }
}
type Range = { indices: Array<usize> };
impl Range {
    flow overlay(self, frame: Frame) -> string {
        var text = "";
        for index in self.indices { text = text + frame.text(index); }
        return text;
    }
}
type Selection = { retained: Option<Range> };
impl Selection {
    flow present(self, screen: Screen) -> string {
        return match self.retained { Some(range) => range.overlay(screen.snapshot()), None() => "" };
    }
}
flow main(args: Array<string>) -> i32 {
    let base = Frame { body = Some(Viewport { source = NativeRows {} }), layers = [] };
    let screen = Screen::new(base);
    let selection = Selection { retained = Some(Range { indices = [0] }) };
    if selection.present(screen) != "synthetic" { abort("screen source forwarding failed"); }
    return 0;
}
