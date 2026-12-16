module app.main;
spec Rows { flow text(self) -> string ![Console::stdout_write]; }
type Native = {};
impl Native ~ Rows {
    flow text(self) -> string {
        perform Console::stdout_write("observed queued implementation");
        return "checked";
    }
}
type View = { source: ? ~ Rows };
enum Job { Empty(i32), Data(View) }
spec Feed { flow send(self, job: Job) -> unit ![]; }
agent Queue = { pending: Job };
impl Queue {
    flow enqueue(var self, job: Job) -> unit { self.pending = job; }
    flow take(self) -> Job { return self.pending; }
}
impl Queue ~ Feed { flow send(self, job: Job) -> unit { self.enqueue(job); } }
flow submit<F ~ Feed>(queue: F, job: Job) -> unit { queue.send(job); }
flow next(queue: Queue) -> Job { return queue.take(); }
flow show(job: Job) -> string {
    return match job { Job::Empty(_) => "empty", Job::Data(view) => view.source.text() };
}
flow main(args: Array<string>) -> i32 {
    let empty = Job::Empty(0);
    if show(empty) != "empty" { abort("data variant changed"); }
    return std.task.run((scheduler: std.task.Scheduler) => {
        let queue = Queue { pending = Job::Empty(0) };
        submit(queue, Job::Data(View { source = Native {} }));
        let task = std.task.start(() => {
            let text = handle show(next(queue)) with { Console::stdout_write(text) => (); };
            if text != "checked" { abort("queued witness lost"); }
        });
        std.task.await(task);
        return 0;
    });
}
