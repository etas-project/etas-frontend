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

mod positions;
mod slots;
mod snapshot;
pub(super) use positions::Positions;
pub(super) use slots::Slot;
pub(super) use snapshot::EFFECT_BUDGET;
pub use snapshot::FirSnapshot;
use snapshot::{Block, PARSE_BUDGET, Segment, TYPE_BUDGET};

pub(super) const SNAPSHOT_BUDGET: usize = 8 << 20;
type Fingerprint = [u8; 32];

#[derive(Clone, Copy)]
pub(crate) struct EffectRecord<'a> {
    key: &'a [u8],
    facts: &'a [u8],
    positions: &'a snapshot::Layer,
    slots: &'a snapshot::Layer,
    profile: &'a ProfileHandle,
}

impl<'a> EffectRecord<'a> {
    pub fn decode_key<T: Deserialize<'a>>(&self) -> Option<T> {
        self.read("key", self.key, decode)
    }

    pub fn decode_agent_facts<T>(&self, decode: impl FnOnce(&[u8]) -> Option<T>) -> Option<T> {
        self.read("facts", self.facts, decode)
    }

    pub fn decode_facts<T: Deserialize<'a>>(&self) -> Option<T> {
        self.read("facts", self.facts, decode)
    }

    fn read<T>(
        &self,
        kind: &str,
        bytes: &'a [u8],
        decode: impl FnOnce(&'a [u8]) -> Option<T>,
    ) -> Option<T> {
        let Some(start) = self.profile.is_enabled().then(Instant::now) else {
            return decode(bytes);
        };
        let value = decode(bytes);
        self.profile.counter(
            format!("frontend.cache.effect.{kind}.decode_ns"),
            elapsed(Some(start)),
        );
        self.profile.counter(
            format!("frontend.cache.effect.{kind}.decode_bytes"),
            bytes.len() as u64,
        );
        value
    }
}

pub(crate) struct EffectUpdate {
    pub key: Vec<u8>,
    pub positions: Option<Positions>,
    pub(super) slots: Vec<Slot>,
    /// A proof of replay keeps the previous immutable facts segment.
    pub facts: Option<Vec<u8>>,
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

fn encode_into(value: impl Serialize, buffer: &mut SnapshotBytes) -> bool {
    let _scope = TraceCodecScope::enter();
    bincode::serde::encode_into_writer(value, buffer, bincode::config::standard()).is_ok()
}

pub(super) fn encode(value: impl Serialize, limit: usize) -> Option<Vec<u8>> {
    let mut buffer = SnapshotBytes {
        bytes: Vec::new(),
        limit,
    };
    encode_into(value, &mut buffer).then_some(buffer.bytes)
}

#[derive(Default)]
struct Timings {
    profile: ProfileHandle,
    fingerprint_ns: u64,
    decode_ns: u64,
    parse_bytes: u64,
    type_bytes: u64,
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
            self.profile
                .counter("frontend.cache.parse.decode_bytes", self.parse_bytes);
            self.profile
                .counter("frontend.cache.type.decode_bytes", self.type_bytes);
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
    previous: HashMap<UnitId, Block>,
    fingerprints: HashMap<UnitId, Fingerprint>,
    reused_sources: HashMap<SourceId, Block>,
    reused_bodies: HashMap<UnitId, Block>,
    staged_bodies: Option<snapshot::Update>,
    snapshot: FirSnapshot,
    pub(crate) writer: Option<Arc<OnceLock<FirSnapshot>>>,
}

impl ProjectInput {
    /// An entry with sources can use the revision cache. Individual encoded
    /// records are admitted against their own layer's byte budget.
    pub fn supports_fir_snapshot(&self) -> bool {
        !self.sources.is_empty()
    }
}

/// Both IDE and disk revisions depend on the complete project and SDK identity.
pub(super) fn revision_environment(
    input: &ProjectInput,
    registry: &etas_std::StdRegistry,
) -> Option<Fingerprint> {
    let identity = (
        "etas.frontend.fir-entry.v8",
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
        previous: Option<FirSnapshot>,
        persist: bool,
        keep_parses: bool,
        profile: &ProfileHandle,
    ) -> Option<Self> {
        if !input.supports_fir_snapshot() || (!persist && previous.is_none()) {
            return None;
        }
        let mut timings = Timings {
            profile: profile.clone(),
            ..Timings::default()
        };
        let start = timings.start();
        let key = revision_environment(input, registry)?;
        let sources = if keep_parses {
            input
                .sources
                .iter()
                .map(|source| (source.id, blake3::hash(source.text.as_bytes()).into()))
                .collect()
        } else {
            HashMap::new()
        };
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
            staged_bodies: None,
            snapshot: previous
                .filter(|snapshot| snapshot.key == key)
                .unwrap_or_default(),
            writer: persist.then(Arc::default),
        };
        let start = cache.timings.start();
        cache.read(input);
        cache.timings.restore_ns += elapsed(start);
        (persist
            || !cache.parsed.is_empty()
            || cache.has_previous_bodies()
            || cache.snapshot.effects.is_some())
        .then_some(cache)
    }

    fn read(&mut self, input: &ProjectInput) {
        if !self.snapshot.sources.entries.is_empty() {
            let sources = input
                .sources
                .iter()
                .map(|source| (source.id, source))
                .collect::<HashMap<_, _>>();
            for (id, block) in std::mem::take(&mut self.snapshot.sources.entries) {
                let id = SourceId(id);
                let Some((digest, bytes)) = self.snapshot.sources.get(block) else {
                    continue;
                };
                if self.sources.get(&id) != Some(&digest) {
                    continue;
                }
                self.timings.parse_bytes += bytes.len() as u64;
                if let Some(parse) = self
                    .timings
                    .decode::<Arc<etas_syntax::Parse<etas_syntax::ast::Program>>>(bytes)
                    && parse.tokens.source == id
                {
                    let source = SourceFile::from_input(sources[&id]).to_core_source_file();
                    self.parsed
                        .insert(id, ParsedSource::from_parse(source, parse));
                    if self.writer.is_some() {
                        self.reused_sources.insert(id, block);
                    }
                }
            }
        }
        self.previous = std::mem::take(&mut self.snapshot.bodies.entries)
            .into_iter()
            .map(|(unit, block)| (UnitId(unit), block))
            .collect();
    }

    pub(crate) fn effects(&self) -> Option<EffectRecord<'_>> {
        let (key, facts) = self.snapshot.effects.as_ref()?;
        Some(EffectRecord {
            key: &key.bytes,
            facts: &facts.bytes,
            positions: &self.snapshot.positions,
            slots: &self.snapshot.slots,
            profile: &self.timings.profile,
        })
    }

    /// Encode syntax while the parse trees are still available. Staging a
    /// layer here does not publish it. Only the final checked revision can
    /// hand the complete snapshot back to the driver.
    pub(crate) fn capture_sources(&mut self, parsed: &[ParsedSource]) {
        let old = std::mem::take(&mut self.snapshot.sources);
        let fingerprints = std::mem::take(&mut self.sources);
        let mut reused = std::mem::take(&mut self.reused_sources);
        if self.writer.is_none() {
            return;
        }
        let start = self.timings.start();
        let mut sources = old.update(PARSE_BUDGET);
        for source in parsed {
            let id = source.source_file.id;
            if let Some(&digest) = fingerprints.get(&id) {
                sources.record(id.0, digest, reused.remove(&id), &source.parse);
            }
        }
        self.snapshot.sources = sources.finish(&self.timings.profile, "parse");
        self.timings.encode_ns += elapsed(start);
    }

    /// Stage the local IDs before the type commit remaps them. Existing
    /// revision segments stay readable until reachability has converged.
    pub(crate) fn stage_body(&mut self, unit: UnitId, body: &BodyTypeOutput) {
        if self.writer.is_none() {
            return;
        }
        let Some(digest) = self.fingerprints.remove(&unit) else {
            return;
        };
        let start = self.timings.start();
        let staged = self
            .staged_bodies
            .get_or_insert_with(|| std::mem::take(&mut self.snapshot.bodies).update(TYPE_BUDGET));
        staged.record(unit.0, digest, self.reused_bodies.remove(&unit), body);
        self.timings.encode_ns += elapsed(start);
    }

    /// Typed reachability has converged. These deltas still refer to the
    /// original signature base, not to subsequent Effect refinements.
    pub(crate) fn capture_types(&mut self, outputs: &HashMap<UnitId, Arc<BodyTypeOutput>>) {
        let old = std::mem::take(&mut self.snapshot.bodies);
        let fingerprints = std::mem::take(&mut self.fingerprints);
        let mut reused = std::mem::take(&mut self.reused_bodies);
        self.previous = HashMap::new();
        if self.writer.is_none() {
            return;
        }
        let start = self.timings.start();
        let mut bodies = self
            .staged_bodies
            .take()
            .unwrap_or_else(|| old.update(TYPE_BUDGET));
        let mut ordered = outputs.iter().collect::<Vec<_>>();
        ordered.sort_unstable_by_key(|(unit, _)| **unit);
        for (unit, body) in ordered {
            if let Some(&digest) = fingerprints.get(unit) {
                bodies.record(unit.0, digest, reused.remove(unit), body);
            }
        }
        self.snapshot.bodies = bodies.finish(&self.timings.profile, "type");
        self.timings.encode_ns += elapsed(start);
    }

    pub(crate) fn finish(mut self, effects: Option<EffectUpdate>) {
        let Some(writer) = self.writer.take() else {
            return;
        };
        let start = self.timings.start();
        let profile = &self.timings.profile;
        let (effects, slots, positions) = effects
            .and_then(|update| {
                let encoded = update.key.len() + update.facts.as_ref().map_or(0, Vec::len);
                let allocated =
                    update.key.capacity() + update.facts.as_ref().map_or(0, Vec::capacity);
                let (old_key, old_facts) = self.snapshot.effects.unzip();
                let facts = match update.facts {
                    Some(bytes) => Segment::new(bytes),
                    None => old_facts?,
                };
                let remaining = EFFECT_BUDGET.checked_sub(update.key.len() + facts.bytes.len())?;
                let slots = self.snapshot.slots.save_table(
                    slots::pages(&update.slots),
                    remaining,
                    profile,
                    "slots",
                )?;
                let remaining = remaining.checked_sub(slots.size())?;
                let positions =
                    self.snapshot
                        .positions
                        .save_positions(update.positions, remaining, profile)?;
                profile.counter("frontend.cache.effect.encode_bytes", encoded as u64);
                profile.counter(
                    "frontend.cache.effect.reuse_bytes",
                    (update.key.len() + facts.bytes.len() - encoded) as u64,
                );
                profile.counter(
                    "frontend.cache.effect.buffer_capacity_bytes",
                    allocated as u64,
                );
                let key = old_key
                    .filter(|key| key.bytes == update.key)
                    .unwrap_or_else(|| Segment::new(update.key));
                Some((Some((key, facts)), slots, positions))
            })
            .unwrap_or_default();
        let _ = writer.set(FirSnapshot {
            key: self.key,
            sources: self.snapshot.sources,
            bodies: self.snapshot.bodies,
            slots,
            positions,
            effects,
        });
        self.timings.encode_ns += elapsed(start);
    }

    fn take_body(&mut self, context: &ProjectContext, unit: UnitId) -> Option<Arc<BodyTypeOutput>> {
        let block = self.previous.remove(&unit)?;
        let layer = self
            .staged_bodies
            .as_ref()
            .map_or(&self.snapshot.bodies, snapshot::Update::previous);
        let (digest, bytes) = layer.get(block)?;
        if self.fingerprints.get(&unit) != Some(&digest) {
            return None;
        }
        self.timings.type_bytes += bytes.len() as u64;
        let body = self.timings.decode::<Arc<BodyTypeOutput>>(bytes)?;
        if let Some(index) = &context.body_index
            && index.item(unit) != Some(body.owner)
        {
            return None;
        }
        if !context.type_environment.as_ref()?.can_reuse(&body) {
            return None;
        }
        if self.writer.is_some() {
            self.reused_bodies.insert(unit, block);
        }
        Some(body)
    }
}

pub(crate) fn restore_type_bodies(context: &mut ProjectContext) -> ArtifactSet {
    let mut produced = ArtifactSet::new();
    let stream = context.streams_type_bodies();
    let Some(mut cache) = context.fir_cache.take() else {
        return produced;
    };
    // Compute keys before type checking can reify HIR. Method targets
    // discovered from inferred receiver types only become reachable later.
    let start = cache.timings.start();
    cache.fingerprints = super::snapshot::fir_body_fingerprints(context).unwrap_or_default();
    cache.timings.fingerprint_ns += elapsed(start);
    if stream {
        // The stable body pass visits every selected unit, so decoding here
        // would keep every hit alive until the first missing unit was checked.
        context.type_stream.reused_cursor = Some(context.diagnostics.len());
        context.fir_cache = Some(cache);
        return produced;
    }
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

pub(crate) fn restore_at_commit(
    context: &mut ProjectContext,
    unit: UnitId,
) -> Option<Arc<BodyTypeOutput>> {
    let mut cache = context.fir_cache.take()?;
    let start = cache.timings.start();
    let body = cache.take_body(context, unit);
    cache.timings.restore_ns += elapsed(start);
    context.fir_cache = Some(cache);
    if body.is_some() {
        let unit_key = UnitKey::new(BODY_UNIT_KIND, unit.0 as u64);
        let key = FrontendArtifactKey::unit(FrontendArtifactKind::TypeFacts, unit_key);
        context.reused_cache_artifacts.push(key.to_cache_key());
        context.body_counts.type_reused += 1;
    }
    body
}

pub(crate) fn restore_newly_reachable(
    context: &mut ProjectContext,
    unit: UnitId,
) -> Option<ArtifactRef> {
    if context.streams_type_bodies() {
        // Defer the restore until this unit's ordinal in the new round.
        return None;
    }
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
