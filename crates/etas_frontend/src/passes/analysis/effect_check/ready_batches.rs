use crate::{Frontend, ProjectInput, SourceInput};
use etas_effects::pipeline::with_effect_workers;

#[test]
fn shared_sink_releases_callers_and_preserves_serial_facts() {
    for (count, branches) in [(64, 12), (256, 16)] {
        let mut source = String::from("module ready;\nflow sink(x: i32) -> i32 { return x; }\n");
        let mut main = String::from("flow main() -> i32 { var x: i32 = 0;");
        for index in 0..count {
            source.push_str(&format!("flow f{index}(x: i32) -> i32 {{"));
            for n in 0..branches {
                source.push_str(&format!("if x > {n} {{ return x - {n}; }}"));
            }
            source.push_str("return sink(x); }\n");
            main.push_str(&format!("x = f{index}(x);"));
        }
        source.push_str(&main);
        source.push_str("return x; }");
        let check =
            || Frontend.check_project(ProjectInput::single_source(SourceInput::anonymous(&source)));
        let serial = with_effect_workers(1, check);
        let parallel = with_effect_workers(8, check);
        assert_eq!(serial.diagnostics, parallel.diagnostics);
        assert!(serial.checked.is_some(), "{:?}", serial.diagnostics);
        let reference = &serial.effects.unwrap().facts;
        let actual = &parallel.effects.unwrap().facts;
        assert_eq!(actual.unit_effects, reference.unit_effects);
        assert_eq!(actual.expr_effects, reference.expr_effects);
        assert_eq!(actual.stmt_effects, reference.stmt_effects);
        assert_eq!(actual.native_call_targets, reference.native_call_targets);
        assert_eq!(
            actual.source_call_arguments,
            reference.source_call_arguments
        );
        let round = &parallel.effect_pipeline_artifacts.unwrap().rounds[0];
        if count == 64 {
            assert_eq!(round.parallel_attempted, 0);
        } else if std::thread::available_parallelism().is_ok_and(|n| n.get() >= 2) {
            assert_eq!(round.serial_ready_components, 1, "{round:?}");
            assert_eq!(round.parallel_pending_after_narrow, count + 1);
            assert_eq!(round.parallel_attempted, count + 1);
            assert_eq!(round.parallel_components, count);
            assert_eq!(round.parallel_rejected_isolation, 0);
            assert_eq!(round.parallel_rejected_dependency, 0);
        }
    }
}
