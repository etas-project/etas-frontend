use std::sync::Arc;

use etas_cache::{ArtifactStore, ProjectRevision, TypedArtifactStore};
use etas_core::SourceId;

use super::FrontendSession;
use crate::{
    BODY_UNIT_KIND, CheckRequest, FrontendArtifactKey, FrontendArtifactKind, ProjectChangeSet,
    ProjectInput, SnapshotDetailLevel, SourceChange, SourceInput, SourceVersion,
};

const SOURCE: &str = "module main; flow helper(x: i32) -> i32 { return x + 1; } flow main() -> i32 { return helper(2); }";

#[test]
fn source_identity_is_replaced_and_does_not_survive_remove_and_readd() {
    use etas_code::{CodeFingerprint, StableSourceKey, StableSourceOrigin};
    let key = |byte| {
        StableSourceKey::new(
            StableSourceOrigin::Project(CodeFingerprint::from_bytes([byte; 32])),
            &["main.es".into()],
        )
        .unwrap()
    };
    let mut input = ProjectInput::single_source(SourceInput::anonymous(SOURCE));
    input
        .environment
        .stable_source_keys
        .push(crate::ProjectStableSourceKeyInput {
            source: SourceId(0),
            key: key(1),
        });
    let mut session = FrontendSession::new();
    let project = session.open_project(input);
    let mut replacement = session.projects[&project].input.environment.clone();
    replacement.stable_source_keys[0].key = key(2);
    session
        .apply_changes(
            project,
            ProjectChangeSet {
                revision: ProjectRevision(1),
                source_changes: vec![],
                dependency_overlay_changes: vec![],
                environment_change: Some(crate::EnvironmentChange::Replace(Box::new(replacement))),
                option_changes: vec![],
            },
        )
        .unwrap();
    let state = &session.projects[&project];
    assert_eq!(
        state
            .sources
            .to_source_bundle()
            .stable_source_key(SourceId(0)),
        Ok(key(2))
    );
    session
        .apply_changes(
            project,
            ProjectChangeSet {
                revision: ProjectRevision(2),
                source_changes: vec![
                    SourceChange::Remove(SourceId(0)),
                    SourceChange::Add(SourceInput::anonymous(SOURCE)),
                ],
                dependency_overlay_changes: vec![],
                environment_change: None,
                option_changes: vec![],
            },
        )
        .unwrap();
    let state = &session.projects[&project];
    assert_eq!(
        state.input.environment.stable_source_key(SourceId(0)),
        Err(crate::SourcePackageOriginError::Missing)
    );
    assert_eq!(
        state
            .sources
            .to_source_bundle()
            .stable_source_key(SourceId(0)),
        Err(crate::SourcePackageOriginError::Missing)
    );
}

#[test]
fn overlay_source_keys_are_incremental_and_cannot_rebind_existing_sources() {
    use etas_code::{CodeFingerprint, StableSourceKey, StableSourceOrigin};
    let key = |byte| {
        StableSourceKey::new(
            StableSourceOrigin::Project(CodeFingerprint::from_bytes([byte; 32])),
            &["main.es".into()],
        )
        .unwrap()
    };
    let mut input = ProjectInput::single_source(SourceInput::anonymous(SOURCE));
    input
        .environment
        .stable_source_keys
        .push(crate::ProjectStableSourceKeyInput {
            source: SourceId(0),
            key: key(1),
        });
    let mut session = FrontendSession::new();
    let project = session.open_project(input);
    let package = crate::ExternalPackageId(7);
    let overlay = crate::DependencyOverlayChange {
        package,
        import_root: "dep".into(),
        added_sources: vec![SourceInput {
            id: SourceId(1),
            path: None,
            text: "module dep;".into(),
            kind: crate::SourceKind::DependencySourceOverlay {
                package,
                import_root: "dep".into(),
            },
        }],
    };
    let change = |identity| ProjectChangeSet {
        revision: ProjectRevision(1),
        source_changes: vec![],
        dependency_overlay_changes: vec![overlay.clone()],
        environment_change: Some(crate::EnvironmentChange::AddOverlaySourceKeys(vec![
            identity,
        ])),
        option_changes: vec![],
    };
    let invalid = crate::ProjectStableSourceKeyInput {
        source: SourceId(0),
        key: key(2),
    };
    assert!(matches!(
        session.apply_changes(project, change(invalid)),
        Err(super::FrontendSessionError::InvalidOverlaySourceIdentity(
            SourceId(0)
        ))
    ));
    let duplicate = crate::ProjectStableSourceKeyInput {
        source: SourceId(1),
        key: key(1),
    };
    assert!(matches!(
        session.apply_changes(project, change(duplicate)),
        Err(super::FrontendSessionError::InvalidOverlaySourceIdentity(
            SourceId(1)
        ))
    ));
    let valid = crate::ProjectStableSourceKeyInput {
        source: SourceId(1),
        key: key(2),
    };
    session.apply_changes(project, change(valid)).unwrap();
    let state = &session.projects[&project];
    assert!(!state.pending_project_wide_change);
    let sources = state.sources.to_source_bundle();
    assert_eq!(sources.stable_source_key(SourceId(0)), Ok(key(1)));
    assert_eq!(sources.stable_source_key(SourceId(1)), Ok(key(2)));
}

#[test]
fn output_snapshot_and_cache_share_the_same_semantic_allocations() {
    let mut session = FrontendSession::new();
    let project = session.open_project(ProjectInput::single_source(SourceInput::anonymous(SOURCE)));
    let response = session.check(project, CheckRequest::default()).unwrap();
    let output = &response.output;
    let checked = output.checked.as_ref().unwrap();
    let snapshot = response.snapshot.as_ref().unwrap();
    let last_good = session.snapshot(project).unwrap();
    assert!(std::ptr::eq(&**snapshot, &*last_good));
    assert!(Arc::ptr_eq(&snapshot.checked, checked));
    assert!(Arc::ptr_eq(
        checked.hir.shared_program(),
        output.hir.as_ref().unwrap().hir.shared_program()
    ));
    assert!(Arc::ptr_eq(
        checked.hir.shared_index(),
        output.hir.as_ref().unwrap().hir.shared_index()
    ));
    assert!(std::ptr::eq(&checked.symbols, &checked.hir.symbols));
    assert!(std::ptr::eq(&checked.source_map, &checked.hir.source_map));
    assert!(std::ptr::eq(&checked.scopes, &checked.hir.scopes));
    assert!(Arc::ptr_eq(
        &checked.types,
        &output.types.as_ref().unwrap().facts
    ));
    assert!(Arc::ptr_eq(
        &checked.type_store,
        &output.types.as_ref().unwrap().store
    ));
    assert!(Arc::ptr_eq(
        &checked.effects,
        &output.effects.as_ref().unwrap().facts
    ));
    assert!(Arc::ptr_eq(
        &checked.effect_registry,
        &output.effect_pipeline_artifacts.as_ref().unwrap().registry
    ));
    assert!(Arc::ptr_eq(
        &snapshot.sources,
        output.sources.as_ref().unwrap()
    ));
    assert!(Arc::ptr_eq(
        &snapshot.modules,
        output.modules.as_ref().unwrap()
    ));
    assert!(Arc::ptr_eq(&snapshot.modules, &checked.module_index));
    assert!(Arc::ptr_eq(&snapshot.units, output.units.as_ref().unwrap()));
    assert!(Arc::ptr_eq(
        &snapshot.resolved_paths,
        output.resolved_paths.as_ref().unwrap()
    ));

    let store = &session.projects[&project].store;
    let cached = store
        .get::<crate::CheckedProject>(
            &FrontendArtifactKey::project(FrontendArtifactKind::CheckedProject).to_cache_key(),
        )
        .unwrap()
        .unwrap();
    assert!(Arc::ptr_eq(&cached.value, checked));
    let types = store
        .get::<etas_types::TypeOutput>(
            &FrontendArtifactKey::project(FrontendArtifactKind::TypeFacts).to_cache_key(),
        )
        .unwrap()
        .unwrap();
    assert!(Arc::ptr_eq(&types.value.facts, &checked.types));
    assert!(Arc::ptr_eq(&types.value.store, &checked.type_store));
    let effects = store
        .get::<crate::SharedEffectOutput>(
            &FrontendArtifactKey::project(FrontendArtifactKind::EffectFacts).to_cache_key(),
        )
        .unwrap()
        .unwrap();
    assert!(Arc::ptr_eq(&effects.value.facts, &checked.effects));
    for (unit, body) in &output.type_body_outputs {
        let key = FrontendArtifactKey::unit(
            FrontendArtifactKind::TypeFacts,
            etas_utils::UnitKey::new(BODY_UNIT_KIND, unit.0 as u64),
        )
        .to_cache_key();
        let cached = store
            .get::<Arc<etas_types::BodyTypeOutput>>(&key)
            .unwrap()
            .unwrap();
        assert!(Arc::ptr_eq(&cached.value, body));
    }
    for (unit, body) in &output.effect_body_outputs {
        let key = FrontendArtifactKey::unit(
            FrontendArtifactKind::EffectFacts,
            etas_utils::UnitKey::new(BODY_UNIT_KIND, unit.0 as u64),
        )
        .to_cache_key();
        let cached = store
            .get::<Arc<etas_effects::BodyEffectOutput>>(&key)
            .unwrap()
            .unwrap();
        assert!(Arc::ptr_eq(&cached.value, body));
    }
    let parsed = store
        .get::<crate::ParsedSource>(
            &FrontendArtifactKey::source(FrontendArtifactKind::ParsedSource, SourceId(0))
                .to_cache_key(),
        )
        .unwrap()
        .unwrap();
    assert!(Arc::ptr_eq(
        &parsed.value.parse,
        &output.parsed_sources[0].parse
    ));
}

#[test]
fn warm_reuse_failed_edit_and_project_close_preserve_then_release_last_good() {
    let mut session = FrontendSession::new();
    let project = session.open_project(ProjectInput::single_source(SourceInput::anonymous(SOURCE)));
    let first = session.check(project, CheckRequest::default()).unwrap();
    let second = session.check(project, CheckRequest::incremental()).unwrap();
    assert!(second.output.checked.is_some(), "{:?}", second.diagnostics);
    for (unit, body) in &first.output.type_body_outputs {
        assert!(Arc::ptr_eq(body, &second.output.type_body_outputs[unit]));
    }
    let good = second.snapshot.as_ref().unwrap();
    let weak = Arc::downgrade(&good.checked);
    let old_source = good.sources.files[0].text.clone();
    session
        .apply_changes(
            project,
            ProjectChangeSet {
                revision: ProjectRevision(1),
                source_changes: vec![SourceChange::Replace {
                    source: SourceId(0),
                    version: SourceVersion(1),
                    text: SOURCE.replace("helper(2)", "helper(true)"),
                }],
                dependency_overlay_changes: vec![],
                environment_change: None,
                option_changes: vec![],
            },
        )
        .unwrap();
    let failed = session.check(project, CheckRequest::incremental()).unwrap();
    assert!(failed.output.checked.is_none());
    assert!(
        failed
            .diagnostics
            .diagnostics
            .iter()
            .any(|d| d.severity == etas_core::Severity::Error)
    );
    let retained = session.snapshot(project).unwrap();
    assert!(Arc::ptr_eq(&retained.checked, &good.checked));
    assert_eq!(retained.sources.files[0].text, old_source);
    let symbol = retained
        .symbols
        .iter()
        .find(|s| s.name == "helper")
        .unwrap()
        .id;
    assert!(retained.definition_target_for_symbol(symbol).is_some());
    assert_eq!(retained.revision, ProjectRevision(0));
    drop((first, second, failed, retained));
    assert!(weak.upgrade().is_some());
    session.close_project(project).unwrap();
    assert!(weak.upgrade().is_none());
    assert!(session.snapshot(project).is_none());
    assert!(session.close_project(project).is_err());
}

#[test]
fn unchanged_check_refreshes_graph_and_shares_only_immutable_effect_views() {
    let mut session = FrontendSession::new();
    let project = session.open_project(ProjectInput::single_source(SourceInput::anonymous(SOURCE)));
    let first = session.check(project, CheckRequest::default()).unwrap();
    let old_checked = Arc::downgrade(first.output.checked.as_ref().unwrap());
    let old_hir = Arc::downgrade(first.output.hir.as_ref().unwrap().hir.shared_program());
    let old_types = Arc::downgrade(&first.output.types.as_ref().unwrap().facts);
    let old_effects = Arc::downgrade(&first.output.effects.as_ref().unwrap().facts);
    let old_registry = Arc::downgrade(
        &first
            .output
            .effect_pipeline_artifacts
            .as_ref()
            .unwrap()
            .registry,
    );
    let second = session.check(project, CheckRequest::incremental()).unwrap();
    assert!(second.output.checked.is_some());
    for (unit, body) in &first.output.type_body_outputs {
        assert!(Arc::ptr_eq(body, &second.output.type_body_outputs[unit]));
    }
    assert!(!first.output.effect_body_outputs.is_empty());
    for (unit, body) in &first.output.effect_body_outputs {
        assert!(Arc::ptr_eq(body, &second.output.effect_body_outputs[unit]));
    }
    drop(first);
    assert!(old_checked.upgrade().is_none());
    assert!(old_hir.upgrade().is_none());
    assert!(old_types.upgrade().is_none());
    assert!(Arc::ptr_eq(
        &old_effects.upgrade().unwrap(),
        &second.output.effects.as_ref().unwrap().facts
    ));
    assert!(Arc::ptr_eq(
        &old_registry.upgrade().unwrap(),
        &second
            .output
            .effect_pipeline_artifacts
            .as_ref()
            .unwrap()
            .registry
    ));
    let cached = session.projects[&project]
        .store
        .get::<crate::CheckedProject>(
            &FrontendArtifactKey::project(FrontendArtifactKind::CheckedProject).to_cache_key(),
        )
        .unwrap()
        .unwrap();
    assert!(Arc::ptr_eq(
        &cached.value,
        second.output.checked.as_ref().unwrap()
    ));
    drop(cached);
    drop(second);
    session.close_project(project).unwrap();
    assert!(old_effects.upgrade().is_none());
    assert!(old_registry.upgrade().is_none());
}

#[test]
fn one_shot_retention_is_independent_of_response_snapshot_detail() {
    for detail in [SnapshotDetailLevel::None, SnapshotDetailLevel::Full] {
        let mut session = FrontendSession::new();
        let project =
            session.open_project(ProjectInput::single_source(SourceInput::anonymous(SOURCE)));
        let response = session
            .check(
                project,
                CheckRequest::one_shot().with_snapshot_detail(detail),
            )
            .unwrap();
        assert!(response.output.checked.is_some());
        assert_eq!(
            response.snapshot.is_some(),
            detail == SnapshotDetailLevel::Full
        );
        assert!(session.snapshot(project).is_none());
        let key = FrontendArtifactKey::project(FrontendArtifactKind::CheckedProject).to_cache_key();
        assert!(!session.projects[&project].store.contains(&key).unwrap());
        let weak = Arc::downgrade(response.output.checked.as_ref().unwrap());
        drop(response);
        assert!(weak.upgrade().is_none());
    }
}

#[test]
fn memory_instrumentation_observes_real_passes_without_changing_retention() {
    // A deterministic sampling backend verifies hook wiring, not heap consumption.
    fn sample() -> super::AllocationSnapshot {
        use std::sync::atomic::{AtomicU64, Ordering};
        static SAMPLES: AtomicU64 = AtomicU64::new(0);
        super::AllocationSnapshot {
            allocations: SAMPLES.fetch_add(1, Ordering::Relaxed),
            ..Default::default()
        }
    }
    let mut session = FrontendSession::new();
    session.set_memory_probe(Some(super::FrontendMemoryProbe(sample)));
    let project = session.open_project(ProjectInput::single_source(SourceInput::anonymous(SOURCE)));
    let result = session.check(project, CheckRequest::one_shot()).unwrap();
    assert!(result.output.checked.is_some());
    assert!(result.memory.retained_revision.is_none());
    assert!(result.memory.before.unwrap().allocations < result.memory.after.unwrap().allocations);
    assert!(result.memory.hir_index_builds > 0);
    assert!(
        result
            .memory
            .passes
            .iter()
            .any(|p| p.pass == "TypeCheckBodyPass" && p.unit.is_some())
    );
    let effects = result
        .memory
        .passes
        .iter()
        .find(|p| p.pass == "RunEffectPipelinePass")
        .unwrap();
    assert_eq!(effects.hir_index_builds, 0);
    assert!(
        result
            .memory
            .passes
            .iter()
            .all(|p| p.after.allocations > p.before.allocations)
    );
    session.set_memory_probe(None);
    let plain = session.check(project, CheckRequest::default()).unwrap();
    assert!(plain.output.checked.is_some());
    assert!(plain.memory.passes.is_empty());
    assert!(plain.memory.before.is_none());
    assert!(plain.memory.after.is_none());
    assert_eq!(plain.memory.retained_revision, Some(ProjectRevision(0)));
}

#[test]
fn fir_handoff_retires_syntax_and_solver_indexes_without_changing_reachability() {
    let session = FrontendSession::new();
    let input = ProjectInput::single_source(SourceInput::anonymous(SOURCE));
    let full = session
        .check_entry_once(input.clone(), false)
        .unwrap()
        .output;
    let fir = session.check_entry_for_fir(input, false).unwrap().output;
    assert!(full.hir.is_some() && full.effects.is_some());
    assert!(fir.hir.is_none() && fir.effects.is_none());
    assert_eq!(full.diagnostics, fir.diagnostics);
    let full = full.checked.unwrap();
    let fir = fir.checked.unwrap();
    let original = full.definition_sources.source(SourceId(0)).unwrap();
    let restored = fir.definition_sources.source(SourceId(0)).unwrap();
    assert_eq!(original.program.value, restored.program.value);
    assert_eq!(original.program.tokens, restored.program.tokens);
    assert!(!full.hir.source_map.syntax_nodes.is_empty());
    assert!(!full.effects.stmt_effects.is_empty());
    assert!(fir.hir.source_map.syntax_nodes.is_empty());
    assert!(fir.hir.source_map.syntax_to_hir.is_empty());
    assert!(fir.effects.stmt_effects.is_empty());
    assert_eq!(
        full.hir.source_map.expr_sources,
        fir.hir.source_map.expr_sources
    );
    let root = crate::CheckedCallableRoot::Item(full.entry.unwrap());
    let reachable = full.checked_execution_reachability(root).unwrap();
    assert_eq!(reachable.items.len(), 2);
    assert_eq!(fir.checked_execution_reachability(root).unwrap(), reachable);
}

#[test]
fn fir_entry_cache_rechecks_only_the_edited_body_across_sessions() {
    let source = |id, name: &str, text: &str| SourceInput {
        id: SourceId(id),
        path: Some(format!("app/{name}.es").into()),
        text: text.to_owned(),
        kind: crate::SourceKind::SourceProjectFile,
    };
    let mut input = ProjectInput::single_source(source(
        0,
        "main",
        "module app.main; import app.ops.{pick}; public flow main() -> i32 { return pick(); }",
    ));
    input.project_root = ".".into();
    input.entry.module = Some(crate::ModulePath {
        segments: vec!["app".into(), "main".into()],
    });
    input.options.execution_target = crate::ExecutionTarget::Abc;
    input.sources.push(source(1, "ops",
        "module app.ops; flow value() -> i32 { return 1; } public flow pick() -> i32 { return value(); }"));
    let (first, snapshot) = FrontendSession::new()
        .check_entry_for_fir_incremental(input.clone(), false, None, true)
        .unwrap();
    assert!(
        first.output.checked.is_some(),
        "{:?}",
        first.output.diagnostics
    );
    let snapshot = snapshot.unwrap();
    input.sources[1].text = input.sources[1].text.replace("return 1", "return 2");
    let full = FrontendSession::new()
        .check_entry_for_fir(input.clone(), false)
        .unwrap();
    let (next, _) = FrontendSession::new()
        .check_entry_for_fir_incremental(input, false, Some(&snapshot), false)
        .unwrap();
    assert!(
        next.output.checked.is_some(),
        "{:?}",
        next.output.diagnostics
    );
    assert_eq!(next.output.reused_parsed_sources, 1);
    assert_eq!(next.cache.reused_artifacts.len(), 2);
    assert_eq!(first.body_counts.type_checked, 3);
    assert_eq!(next.body_counts.type_checked, 1);
    assert_eq!(next.body_counts.type_reused, 2);
    assert_eq!(next.body_counts.effect_checked, 1);
    assert_eq!(next.body_counts.effect_reused, 2);
    assert_same_effects(&full, &next);
    assert_eq!(
        next.pipeline_records
            .iter()
            .filter(|record| record.pass == "TypeCheckBodyPass")
            .map(|record| record.occurrences as usize)
            .sum::<usize>(),
        1
    );
    assert!(next.output.type_body_outputs.is_empty());
    assert!(next.output.parsed_sources.is_empty());
}

fn assert_same_effects(full: &crate::CheckResponse, incremental: &crate::CheckResponse) {
    let encode = |r: &crate::CheckResponse| {
        let checked = r.output.checked.as_ref().unwrap();
        bincode::serde::encode_to_vec(
            (&checked.effects, &r.output.diagnostics),
            bincode::config::standard(),
        )
        .unwrap()
    };
    assert!(
        encode(full) == encode(incremental),
        "incremental Effect facts or diagnostics differ from full analysis"
    );
}

#[test]
fn incremental_project_reuses_callers_after_a_scalar_edit() {
    let source = "flow value() -> i32 { return 10; } flow main() -> i32 { return value(); }";
    let mut session = FrontendSession::new();
    let project = session.open_project(ProjectInput::single_source(SourceInput::anonymous(source)));
    let original = session.check(project, CheckRequest::incremental()).unwrap();
    for (index, value) in ["11", "12", "112", "16 + 1", "16 + 1 // comment\n"]
        .iter()
        .enumerate()
    {
        let revision = index as u64 + 1;
        let text = source.replace("10", value);
        session
            .apply_changes(
                project,
                ProjectChangeSet {
                    revision: ProjectRevision(revision),
                    source_changes: vec![SourceChange::Replace {
                        source: SourceId(0),
                        version: SourceVersion(revision),
                        text: text.clone(),
                    }],
                    dependency_overlay_changes: vec![],
                    environment_change: None,
                    option_changes: vec![],
                },
            )
            .unwrap();
        let next = session.check(project, CheckRequest::incremental()).unwrap();
        let mut fresh = FrontendSession::new();
        let other = fresh.open_project(ProjectInput::single_source(SourceInput::anonymous(&text)));
        let full = fresh.check(other, CheckRequest::one_shot()).unwrap();
        assert_same_effects(&full, &next);
        if index < 2 {
            assert_eq!(next.output.effect_body_outputs.len(), 2);
            for (unit, body) in &original.output.effect_body_outputs {
                assert!(Arc::ptr_eq(body, &next.output.effect_body_outputs[unit]));
            }
            assert!(std::sync::Arc::ptr_eq(
                &original.output.checked.as_ref().unwrap().effects,
                &next.output.checked.as_ref().unwrap().effects
            ));
        }
        assert_eq!(
            (
                next.body_counts.effect_checked,
                next.body_counts.effect_reused
            ),
            match index {
                4 => (0, 2),
                3 => (2, 0),
                _ => (1, 1),
            },
            "edit {index}"
        );
    }
}

#[test]
fn fir_entry_cache_reuses_impl_methods_when_typed_reachability_expands() {
    let mut source = String::from("type Row = { value:i32 }; impl Row {");
    for i in 0..32 {
        source.push_str(&format!(
            "flow read{i}(self) -> i32 {{ return self.value + {i}; }}"
        ));
    }
    source.push_str(
        "} flow sharedHelper(a:i32) -> i32 { return a + 4; }
        flow main() -> i32 { let v = Row { value = VALUE };
        var sum:i32 = sharedHelper(0);",
    );
    for i in 0..32 {
        source.push_str(&format!("sum = sum + v.read{i}();"));
    }
    source.push_str("return sum; }");
    let mut previous = None;
    for revision in ["0", "1", "2"] {
        let mut input =
            ProjectInput::single_source(SourceInput::anonymous(source.replace("VALUE", revision)));
        input.options.execution_target = crate::ExecutionTarget::Abc;
        let (response, snapshot) = FrontendSession::new()
            .check_entry_for_fir_incremental(input.clone(), false, previous.as_deref(), true)
            .unwrap();
        let checked = response
            .output
            .checked
            .as_ref()
            .unwrap_or_else(|| panic!("{:?}", response.output.diagnostics));
        let expected = if previous.is_some() { 1 } else { 34 };
        assert_eq!(response.body_counts.type_checked, expected);
        assert_eq!(response.body_counts.type_reused, 34 - expected);
        assert_eq!(
            response
                .pipeline_records
                .iter()
                .filter(|record| record.pass == "TypeCheckBodyPass")
                .map(|record| record.occurrences as usize)
                .sum::<usize>(),
            expected
        );
        let cold = FrontendSession::new()
            .check_entry_for_fir(input, false)
            .unwrap();
        let cold = cold.output.checked.as_ref().unwrap();
        let serialize = |program: &crate::CheckedProgram| {
            bincode::serde::encode_to_vec(
                (&program.types, &program.type_store),
                bincode::config::standard(),
            )
            .unwrap()
        };
        assert_eq!(serialize(checked), serialize(cold));
        previous = Some(snapshot.unwrap());
    }
}

#[test]
fn editing_an_impl_signature_rechecks_its_callers_on_the_matching_receiver() {
    let mut source = String::from(
        "type Row = { value:i32 }; type Other = { value:i32 };
        impl Row { flow read(self, PARAMS) -> i32 { return x; }",
    );
    for i in 0..30 {
        source.push_str(&format!(
            "flow next{i}(self) -> i32 {{return self.value + {i};}}"
        ));
    }
    source.push_str(
        "} impl Other { flow read(self, x:i32, y:i32) -> i32 { return y; } }
        flow keep(r:Other) -> i32 { return r.read(x=1, y=2); }
        flow main() -> i32 { let r = Row { value=0 }; let o = Other { value=0 };
        var sum:i32 = keep(o) + r.read(x=5, y=7);",
    );
    for i in 0..30 {
        source.push_str(&format!("sum = sum + r.next{i}();"));
    }
    source.push_str("return sum; }");
    let input = |params| {
        let mut input =
            ProjectInput::single_source(SourceInput::anonymous(source.replace("PARAMS", params)));
        input.options.execution_target = crate::ExecutionTarget::Abc;
        input
    };
    let initial = input("x:i32,y:i32");
    let edited = input("y:i32,x:i32");
    let (first, previous) = FrontendSession::new()
        .check_entry_for_fir_incremental(initial.clone(), false, None, true)
        .unwrap();
    assert_eq!(
        first.body_counts.type_checked, 34,
        "{:?}",
        first.output.diagnostics
    );
    let (warm, _) = FrontendSession::new()
        .check_entry_for_fir_incremental(edited.clone(), false, Some(&previous.unwrap()), false)
        .unwrap();
    let cold = FrontendSession::new()
        .check_entry_for_fir(edited.clone(), false)
        .unwrap();
    let compare = |warm: &crate::CheckResponse, cold: &crate::CheckResponse| {
        assert_eq!(
            warm.body_counts.type_checked, 2,
            "{:?}",
            warm.output.diagnostics
        );
        assert_eq!(warm.body_counts.type_reused, 32);
        let facts = |result: &crate::CheckResponse| {
            let program = result.output.checked.as_ref().expect("checked");
            bincode::serde::encode_to_vec(
                (&program.types, &program.type_store),
                bincode::config::standard(),
            )
            .unwrap()
        };
        assert_eq!(facts(warm), facts(cold));
    };
    compare(&warm, &cold);

    let mut session = FrontendSession::new();
    let project = session.open_project(initial);
    session
        .check(project, CheckRequest::full_project())
        .unwrap();
    session
        .apply_changes(
            project,
            ProjectChangeSet {
                revision: ProjectRevision(1),
                source_changes: vec![SourceChange::Replace {
                    source: SourceId(0),
                    version: SourceVersion(1),
                    text: edited.sources[0].text.clone(),
                }],
                dependency_overlay_changes: vec![],
                environment_change: None,
                option_changes: vec![],
            },
        )
        .unwrap();
    let warm = session.check(project, CheckRequest::incremental()).unwrap();
    let mut clean = FrontendSession::new();
    let project = clean.open_project(edited);
    compare(
        &warm,
        &clean.check(project, CheckRequest::full_project()).unwrap(),
    );
}

#[test]
fn lowering_query_releases_the_body_page_before_the_next_instance() {
    use crate::{CheckedCompilation, CheckedCompilationSession};
    use std::borrow::Cow;

    let input = ProjectInput::single_source(SourceInput::anonymous(SOURCE));
    let program = FrontendSession::new()
        .check_entry_for_fir(input, false)
        .unwrap()
        .output
        .checked
        .unwrap();
    etas_utils::CompilerExecutor::with_memory_budget(1, 1024).scope(|| {
        let program = CheckedCompilation::prepare_owned(program).unwrap();
        let mut session = CheckedCompilationSession::new(Cow::Owned(program));
        let first = {
            let view = session.view(false).unwrap();
            let hir = &view.program().hir;
            let (id, expr) = hir.exprs.iter().next().unwrap();
            let _ = view.at(id).unwrap();
            assert!(hir.body_page_bytes() > 0);
            (id, expr.clone())
        };
        assert!(session.needs_release());
        session.release_pages(true, false);
        let view = session.view(false).unwrap();
        let hir = &view.program().hir;
        assert_eq!(hir.body_page_bytes(), 0);
        let encode = |expr: &etas_hir::HirExpr| {
            bincode::serde::encode_to_vec(expr, bincode::config::standard()).unwrap()
        };
        assert_eq!(encode(&hir.exprs[first.0]), encode(&first.1));
        assert!(hir.body_page_bytes() > 0);
    });
}
