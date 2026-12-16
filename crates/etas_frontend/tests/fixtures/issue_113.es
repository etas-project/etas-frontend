module app.main;
effect Request { action work() -> i32; }
spec Runner { flow run(self) -> i32 ![Request]; }
spec Reader { flow read(self) -> i32 ![]; }
type Native = {};
impl Native ~ Runner { flow run(self) -> i32 { return perform Request::work(); } }
type History = {};
impl History ~ Reader { flow read(self) -> i32 { return 1; } }
type Bindings = { output: ![Request => []] };
spec HandlerSource { flow handlers(self, cb: () -> i32 ![]) -> Bindings ![]; }
type Source<R ~ Reader> = { history: R };
impl Source<R ~ Reader> ~ HandlerSource {
    flow handlers(self, cb: () -> i32 ![]) -> Bindings {
        let h: ![Request => []] = handler { Request::work() => self.history.read() + cb(); };
        return Bindings { output = h };
    }
}
spec SessionWorker { flow run(self) -> i32 ![]; }
type Runtime<R ~ Reader, E ~ Runner, B ~ HandlerSource> = { history: R, entry: E, bridge: B };
impl Runtime<R ~ Reader, E ~ Runner, B ~ HandlerSource> ~ SessionWorker {
    flow run(self) -> i32 {
        let history = self.history;
        let entry = self.entry;
        let bridge = self.bridge;
        let application: () -> i32 ![Request] = () => entry.run();
        let cb: () -> i32 ![] = () => history.read();
        let handlers: Bindings = bridge.handlers(cb);
        return application() with handlers.output;
    }
}
flow work<B ~ SessionWorker>(body: B) -> i32 { return body.run(); }
flow run<B ~ SessionWorker>(body: B) -> i32 {
    return std.task.run((scheduler: std.task.Scheduler) => {
        let launch = () => { let pending = std.task.start(() => work(body)); };
        launch();
        return 0;
    });
}
flow launch<R ~ Reader, E ~ Runner>(history: R, entry: E) -> i32 {
    let runtime = Runtime { history, entry, bridge = Source { history } };
    return run(runtime);
}
flow main(args: Array<string>) -> i32 { return launch(History {}, Native {}); }
