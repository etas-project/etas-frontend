module app.main;
spec Rows { flow text(self) -> string ![]; }
type Native = {};
impl Native ~ Rows { flow text(self) -> string { return "checked"; } }
type View = { source: ? ~ Rows };
type Frame = { body: Option<View>, layer: i32 };
impl Frame {
    flow empty() -> Frame { return Frame { body = None(), layer = 0 }; }
    flow text(self) -> string {
        return match self.body { Some(view) => view.source.text(), None() => "" };
    }
}
type Screen = { base: Frame, editor: Frame, status: Frame };
type Presentation = { background: Frame, current: Screen };
flow update(presentation: Presentation) -> Presentation {
    var screen = presentation.current;
    screen = screen { editor = Frame::empty() };
    var background = presentation.background;
    background = background { layer = 1 };
    let current = screen;
    return Presentation { background, current };
}
flow main(args: Array<string>) -> i32 {
    let base = Frame { body = Some(View { source = Native {} }), layer = 0 };
    let result = update(Presentation { background = base, current = Screen { base, editor = Frame::empty(), status = Frame::empty() } });
    if result.current.base.text() != "checked" || result.background.text() != "checked" { abort("retained witness lost"); }
    return 0;
}
