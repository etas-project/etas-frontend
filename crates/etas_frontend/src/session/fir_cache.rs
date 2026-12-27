//! Cross-process reuse for a one-shot FIR check. Keep the revision-sized
//! session, full project manifest and per-expression unit tree out of this path.

use std::collections::HashMap;
use std::sync::{Arc, OnceLock};
use std::time::Instant;

use etas_core::SourceId;
use etas_effects::infer::domain::trace_codec::TraceCodecScope;
use etas_types::BodyTypeOutput;
use etas_utils::{ArtifactRef, ArtifactSet, ProfileHandle, UnitKey};
use serde::{Deserialize, Serialize};

use crate::artifact::{FrontendArtifactKey, FrontendArtifactKind, frontend_std_version};
use crate::passes::artifacts::TYPE_OUTPUT;
use crate::{BODY_UNIT_KIND, ParsedSource, ProjectContext, ProjectInput, SourceFile, UnitId};

// Keep the low-memory streaming path for large applications. Charge the
// source before decoding anything, and cap the emitted image independently.
const SOURCE_BUDGET: usize = 128 * 1024;
pub(super) const SNAPSHOT_BUDGET: usize = 8 * 1024 * 1024;
type Fingerprint = [u8; 32];

// Parse trees and type deltas have separate reference namespaces. A hit can
// copy its encoded bytes verbatim, even if earlier records have changed.
#[derive(Serialize, Deserialize)]
struct Snapshot<Bytes> {
    key: Fingerprint,
    effects: Option<Bytes>,
    sources: Vec<(SourceId, Fingerprint, Bytes)>,
    bodies: Vec<(UnitId, Fingerprint, Bytes)>,
}

struct Record(Vec<u8>);
pub(super) struct RecordRef<'a>(pub &'a [u8]);
impl Serialize for RecordRef<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_bytes(self.0)
    }
}

impl Serialize for Record {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_bytes(&self.0)
    }
}

struct SnapshotBytes {
    bytes: Vec<u8>,
    limit: usize,
}

impl bincode::enc::write::Writer for SnapshotBytes {
    fn write(&mut self, bytes: &[u8]) -> Result<(), bincode::error::EncodeError> {
        if bytes.len() > self.limit - self.bytes.len() {
            return Err(bincode::error::EncodeError::UnexpectedEnd);
        }
        self.bytes.extend_from_slice(bytes);
        Ok(())
    }
}

pub(super) fn encode(value: impl Serialize, limit: usize) -> Option<Vec<u8>> {
    let _scope = TraceCodecScope::enter();
    let mut buffer = SnapshotBytes {
        bytes: Vec::new(),
        limit,
    };
    bincode::serde::encode_into_writer(value, &mut buffer, bincode::config::standard()).ok()?;
    Some(buffer.bytes)
}

fn record(value: impl Serialize, cached: Option<Record>, remaining: &mut usize) -> Option<Record> {
    let record = match cached {
        Some(bytes) => bytes,
        None => Record(encode(value, *remaining)?),
    };
    *remaining = remaining.checked_sub(record.0.len())?;
    Some(record)
}

#[derive(Default)]
struct Timings {
    profile: ProfileHandle,
    fingerprint_ns: u64,
    decode_ns: u64,
    restore_ns: u64,
    encode_ns: u64,
}

fn elapsed(start: Option<Instant>) -> u64 {
    start.map_or(0, |start| start.elapsed().as_nanos() as u64)
}

pub(super) fn decode<'a, T: Deserialize<'a>>(bytes: &'a [u8]) -> Option<T> {
    let _scope = TraceCodecScope::enter();
    let (value, used) = bincode::serde::borrow_decode_from_slice(
        bytes,
        bincode::config::standard().with_limit::<{ 64 * 1024 * 1024 }>(),
    )
    .ok()?;
    (used == bytes.len()).then_some(value)
}

impl Timings {
    fn start(&self) -> Option<Instant> {
        self.profile.is_enabled().then(Instant::now)
    }

    fn decode<'a, T: Deserialize<'a>>(&mut self, bytes: &'a [u8]) -> Option<T> {
        let start = self.start();
        let result = decode(bytes);
        self.decode_ns += elapsed(start);
        result
    }
}

impl Drop for Timings {
    fn drop(&mut self) {
        if self.profile.is_enabled() {
            // Record decodes are nested in the restore intervals.
            self.profile
                .counter("frontend.cache.fingerprint_ns", self.fingerprint_ns);
            self.profile
                .counter("frontend.cache.decode_ns", self.decode_ns);
            self.profile.counter(
                "frontend.cache.replay_ns",
                self.restore_ns.saturating_sub(self.decode_ns),
            );
            self.profile
                .counter("frontend.cache.encode_ns", self.encode_ns);
        }
    }
}

pub(crate) struct EntryCache {
    key: Fingerprint,
    timings: Timings,
    sources: HashMap<SourceId, Fingerprint>,
    pub(super) parsed: HashMap<SourceId, ParsedSource>,
    previous: HashMap<UnitId, (Fingerprint, Record)>,
    fingerprints: HashMap<UnitId, Fingerprint>,
    reused_sources: HashMap<SourceId, Record>,
    reused_bodies: HashMap<UnitId, Record>,
    pub(crate) effects: Option<Vec<u8>>,
    pub(crate) writer: Option<Arc<OnceLock<Vec<u8>>>>,
}

impl ProjectInput {
    /// Check before prefetching a previous snapshot, using the same source
    /// budget as the one-shot FIR entry checker.
    pub fn supports_fir_snapshot(&self) -> bool {
        self.sources.iter().map(|s| s.text.len()).sum::<usize>() <= SOURCE_BUDGET
    }
}

/// Both IDE and disk revisions depend on the complete project and SDK identity.
pub(super) fn revision_environment(
    input: &ProjectInput,
    registry: &etas_std::StdRegistry,
) -> Option<Fingerprint> {
    let identity = (
        "etas.frontend.fir-entry.v5",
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
    let key =
        *blake3::hash(&bincode::serde::encode_to_vec(identity, bincode::config::standard()).ok()?)
            .as_bytes();
    Some(key)
}

impl EntryCache {
    pub(super) fn has_previous_bodies(&self) -> bool {
        !self.previous.is_empty()
    }

    pub(super) fn prepare(
        input: &ProjectInput,
        registry: &etas_std::StdRegistry,
        previous: Option<&[u8]>,
        persist: bool,
        profile: &ProfileHandle,
    ) -> Option<Self> {
        if (!persist && previous.is_none()) || !input.supports_fir_snapshot() {
            return None;
        }
        let mut timings = Timings {
            profile: profile.clone(),
            ..Timings::default()
        };
        let start = timings.start();
        let key = revision_environment(input, registry)?;
        let sources = input
            .sources
            .iter()
            .map(|source| (source.id, *blake3::hash(source.text.as_bytes()).as_bytes()))
            .collect();
        timings.fingerprint_ns += elapsed(start);
        let mut cache = Self {
            key,
            timings,
            sources,
            parsed: HashMap::new(),
            previous: HashMap::new(),
            fingerprints: HashMap::new(),
            reused_sources: HashMap::new(),
            reused_bodies: HashMap::new(),
            effects: None,
            writer: persist.then(Arc::default),
        };
        if let Some(bytes) = previous.filter(|bytes| bytes.len() <= SNAPSHOT_BUDGET) {
            let start = cache.timings.start();
            cache.read(input, bytes);
            cache.timings.restore_ns += elapsed(start);
        }
        (persist || !cache.parsed.is_empty() || cache.has_previous_bodies()).then_some(cache)
    }

    fn read(&mut self, input: &ProjectInput, bytes: &[u8]) {
        let Some(snapshot) = self.timings.decode::<Snapshot<&[u8]>>(bytes) else {
            return;
        };
        if snapshot.key != self.key {
            return;
        }
        let sources = input
            .sources
            .iter()
            .map(|source| (source.id, source))
            .collect::<HashMap<_, _>>();
        for (id, digest, bytes) in snapshot.sources {
            if self.sources.get(&id) == Some(&digest)
                && let Some(parse) = self
                    .timings
                    .decode::<Arc<etas_syntax::Parse<etas_syntax::ast::Program>>>(bytes)
                && parse.tokens.source == id
            {
                let source = SourceFile::from_input(sources[&id]).to_core_source_file();
                self.parsed
                    .insert(id, ParsedSource::from_parse(source, parse));
                if self.writer.is_some() {
                    self.reused_sources.insert(id, Record(bytes.to_vec()));
                }
            }
        }
        self.effects = snapshot.effects.map(<[u8]>::to_vec);
        self.previous = snapshot
            .bodies
            .into_iter()
            .map(|(unit, digest, bytes)| (unit, (digest, Record(bytes.to_vec()))))
            .collect();
    }

    /// Deltas still refer to the original signature base here. Capture them
    /// before the Effect pass retires the type workspace and links the SDK.
    pub(crate) fn capture(mut self, context: &ProjectContext, effects: Option<Vec<u8>>) {
        let Some(writer) = self.writer.take() else {
            return;
        };
        let start = self.timings.start();
        if let Some(bytes) = self.snapshot(context, effects) {
            let _ = writer.set(bytes);
        }
        self.timings.encode_ns += elapsed(start);
    }

    fn snapshot(&mut self, context: &ProjectContext, effects: Option<Vec<u8>>) -> Option<Vec<u8>> {
        let mut remaining = SNAPSHOT_BUDGET;
        let mut sources = Vec::with_capacity(context.parsed_sources.len());
        for source in &context.parsed_sources {
            let id = source.source_file.id;
            let digest = *self.sources.get(&id)?;
            let bytes = record(
                &source.parse,
                self.reused_sources.remove(&id),
                &mut remaining,
            )?;
            sources.push((id, digest, bytes));
        }
        let mut bodies = Vec::with_capacity(context.type_body_outputs.len());
        for (unit, body) in &context.type_body_outputs {
            let Some(&digest) = self.fingerprints.get(unit) else {
                continue;
            };
            let bytes = record(body, self.reused_bodies.remove(unit), &mut remaining)?;
            bodies.push((*unit, digest, bytes));
        }
        bodies.sort_unstable_by_key(|(unit, ..)| *unit);
        let mut snapshot = Snapshot {
            key: self.key,
            sources,
            bodies,
            effects: effects.filter(|v| v.len() <= remaining).map(Record),
        };
        encode(&snapshot, SNAPSHOT_BUDGET).or_else(|| {
            snapshot.effects.take()?;
            encode(&snapshot, SNAPSHOT_BUDGET)
        })
    }

    fn take_body(&mut self, context: &ProjectContext, unit: UnitId) -> Option<Arc<BodyTypeOutput>> {
        let (digest, bytes) = self.previous.remove(&unit)?;
        if self.fingerprints.get(&unit) != Some(&digest) {
            return None;
        }
        let body = self.timings.decode::<Arc<BodyTypeOutput>>(&bytes.0)?;
        if !context.type_environment.as_ref()?.can_reuse(&body) {
            return None;
        }
        if self.writer.is_some() {
            self.reused_bodies.insert(unit, bytes);
        }
        Some(body)
    }
}

pub(crate) fn restore_type_bodies(context: &mut ProjectContext) -> ArtifactSet {
    let mut produced = ArtifactSet::new();
    let Some(mut cache) = context.fir_cache.take() else {
        return produced;
    };
    // Compute keys before type checking can reify HIR. Method targets
    // discovered from inferred receiver types only become reachable later.
    let start = cache.timings.start();
    cache.fingerprints = super::snapshot::fir_body_fingerprints(context).unwrap_or_default();
    cache.timings.fingerprint_ns += elapsed(start);
    let start = cache.timings.start();
    let mut units = cache
        .previous
        .keys()
        .copied()
        .filter(|unit| {
            context
                .reachability
                .as_ref()
                .is_none_or(|r| r.analysis_bodies.contains(unit))
        })
        .collect::<Vec<_>>();
    units.sort_unstable();
    for unit in units {
        if let Some(body) = cache.take_body(context, unit) {
            produced.insert_ref(publish(context, unit, body));
        }
    }
    cache.timings.restore_ns += elapsed(start);
    context.fir_cache = Some(cache);
    produced
}

pub(crate) fn restore_newly_reachable(
    context: &mut ProjectContext,
    unit: UnitId,
) -> Option<ArtifactRef> {
    let mut cache = context.fir_cache.take()?;
    let start = cache.timings.start();
    let result = cache
        .take_body(context, unit)
        .map(|body| publish(context, unit, body));
    cache.timings.restore_ns += elapsed(start);
    context.fir_cache = Some(cache);
    result
}

fn publish(context: &mut ProjectContext, unit: UnitId, body: Arc<BodyTypeOutput>) -> ArtifactRef {
    let unit_key = UnitKey::new(BODY_UNIT_KIND, unit.0 as u64);
    let key = FrontendArtifactKey::unit(FrontendArtifactKind::TypeFacts, unit_key);
    context.reused_cache_artifacts.push(key.to_cache_key());
    context.diagnostics.extend(body.diagnostics.iter().cloned());
    context.body_counts.type_reused += 1;
    context.type_body_outputs.insert(unit, body);
    ArtifactRef::unit(TYPE_OUTPUT, unit_key)
}
