//! Cross-process reuse for a one-shot FIR check. Keep the revision-sized
//! session, full project manifest and per-expression unit tree out of this path.

use std::collections::HashMap;
use std::sync::{Arc, OnceLock};

use etas_core::SourceId;
use etas_effects::infer::domain::trace_codec::TraceCodecScope;
use etas_types::BodyTypeOutput;
use etas_utils::{ArtifactRef, ArtifactSet, UnitKey};

use crate::artifact::{FrontendArtifactKey, FrontendArtifactKind, frontend_std_version};
use crate::passes::artifacts::TYPE_OUTPUT;
use crate::{BODY_UNIT_KIND, ParsedSource, ProjectContext, ProjectInput, SourceFile, UnitId};

// Keep the low-memory streaming path for large applications. Charge the
// source before decoding anything, and cap the emitted image independently.
const SOURCE_BUDGET: usize = 128 * 1024;
const SNAPSHOT_BUDGET: usize = 8 * 1024 * 1024;
type Fingerprint = [u8; 32];
type SavedBody = (UnitId, Fingerprint, Arc<BodyTypeOutput>);
type SavedParse = (
    Fingerprint,
    Arc<etas_syntax::Parse<etas_syntax::ast::Program>>,
);

struct SnapshotBytes(Vec<u8>);

impl bincode::enc::write::Writer for SnapshotBytes {
    fn write(&mut self, bytes: &[u8]) -> Result<(), bincode::error::EncodeError> {
        if bytes.len() > SNAPSHOT_BUDGET - self.0.len() {
            return Err(bincode::error::EncodeError::UnexpectedEnd);
        }
        self.0.extend_from_slice(bytes);
        Ok(())
    }
}

#[derive(serde::Serialize, serde::Deserialize)]
struct Snapshot {
    key: Fingerprint,
    sources: Vec<SavedParse>,
    bodies: Vec<SavedBody>,
}

pub(crate) struct EntryCache {
    key: Fingerprint,
    pub(super) parsed: HashMap<SourceId, ParsedSource>,
    pub(super) previous: Vec<SavedBody>,
    fingerprints: HashMap<UnitId, Fingerprint>,
    pub(super) writer: Option<Arc<OnceLock<Vec<u8>>>>,
}

fn read(bytes: &[u8], key: Fingerprint) -> Option<Snapshot> {
    if bytes.len() > SNAPSHOT_BUDGET {
        return None;
    }
    let _scope = TraceCodecScope::enter();
    let (snapshot, used): (Snapshot, _) = bincode::serde::decode_from_slice(
        bytes,
        bincode::config::standard().with_limit::<{ 64 * 1024 * 1024 }>(),
    )
    .ok()?;
    (used == bytes.len() && snapshot.key == key).then_some(snapshot)
}

impl EntryCache {
    pub(super) fn prepare(
        input: &ProjectInput,
        registry: &etas_std::StdRegistry,
        previous: Option<&[u8]>,
        persist: bool,
    ) -> Option<Self> {
        if (!persist && previous.is_none())
            || input
                .sources
                .iter()
                .map(|source| source.text.len())
                .sum::<usize>()
                > SOURCE_BUDGET
        {
            return None;
        }
        let identity = (
            "etas.frontend.fir-entry.v1",
            crate::artifact::FRONTEND_COMPILER_VERSION,
            frontend_std_version(registry),
            input.options.canonical_options_fingerprint(),
            input.environment.canonical_environment_fingerprint(),
            input.environment.canonical_external_modules_fingerprint(),
            &input.project_root,
            &input.source_root,
            &input.entry,
            input
                .sources
                .iter()
                .map(|source| (source.id, &source.path, &source.kind))
                .collect::<Vec<_>>(),
        );
        let key = *blake3::hash(
            &bincode::serde::encode_to_vec(identity, bincode::config::standard()).ok()?,
        )
        .as_bytes();
        let mut cache = Self {
            key,
            parsed: HashMap::new(),
            previous: Vec::new(),
            fingerprints: HashMap::new(),
            writer: persist.then(Arc::default),
        };
        if let Some(snapshot) = previous.and_then(|bytes| read(bytes, key)) {
            let sources = input
                .sources
                .iter()
                .map(|source| (source.id, source))
                .collect::<HashMap<_, _>>();
            for (fingerprint, parse) in snapshot.sources {
                let id = parse.tokens.source;
                if let Some(source) = sources.get(&id)
                    && blake3::hash(source.text.as_bytes()).as_bytes() == &fingerprint
                {
                    let source = SourceFile::from_input(source).to_core_source_file();
                    cache
                        .parsed
                        .insert(id, ParsedSource::from_parse(source, parse));
                }
            }
            cache.previous = snapshot.bodies;
        }
        (persist || !cache.parsed.is_empty() || !cache.previous.is_empty()).then_some(cache)
    }

    /// Deltas still refer to the original signature base here. Capture them
    /// before the Effect pass retires the type workspace and links the SDK.
    pub(crate) fn capture(self, context: &ProjectContext) {
        let Some(writer) = self.writer else { return };
        let sources = context
            .parsed_sources
            .iter()
            .map(|source| {
                (
                    *blake3::hash(source.source_file.text.as_bytes()).as_bytes(),
                    source.parse.clone(),
                )
            })
            .collect();
        let mut bodies: Vec<_> = context
            .type_body_outputs
            .iter()
            .filter_map(|(unit, body)| Some((*unit, *self.fingerprints.get(unit)?, body.clone())))
            .collect();
        bodies.sort_unstable_by_key(|(unit, ..)| *unit);
        let snapshot = Snapshot {
            key: self.key,
            sources,
            bodies,
        };
        let _scope = TraceCodecScope::enter();
        let mut bytes = SnapshotBytes(Vec::new());
        if bincode::serde::encode_into_writer(snapshot, &mut bytes, bincode::config::standard())
            .is_ok()
        {
            let _ = writer.set(bytes.0);
        }
    }
}

pub(crate) fn restore_type_bodies(context: &mut ProjectContext) -> ArtifactSet {
    let mut produced = ArtifactSet::new();
    let Ok(fingerprints) = super::snapshot::fir_body_fingerprints(context) else {
        return produced;
    };
    let Some(base) = &context.type_environment else {
        return produced;
    };
    let cache = context.fir_cache.as_mut().expect("active FIR cache");
    cache.fingerprints = fingerprints;
    for (unit, key, body) in std::mem::take(&mut cache.previous) {
        if cache.fingerprints.get(&unit) != Some(&key) || !base.accepts(&body) {
            continue;
        }
        let unit_key = UnitKey::new(BODY_UNIT_KIND, unit.0 as u64);
        let key = FrontendArtifactKey::unit(FrontendArtifactKind::TypeFacts, unit_key);
        context.reused_cache_artifacts.push(key.to_cache_key());
        context.diagnostics.extend(body.diagnostics.iter().cloned());
        context.body_counts.type_reused += 1;
        context.type_body_outputs.insert(unit, body);
        produced.insert_ref(ArtifactRef::unit(TYPE_OUTPUT, unit_key));
    }
    produced
}
