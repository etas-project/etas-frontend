//! An index names complete immutable segments by content. File and type
//! records are ranges in a segment, so a one-body edit needs one new segment
//! even when thousands of bodies are still reachable. Segment numbers are
//! local to the layer. Compact only the layer that runs out of space.

use bincode::{Decode, Encode};
use etas_utils::ProfileHandle;
use serde::Serialize;
use std::time::Instant;

use super::{Fingerprint, Positions, SNAPSHOT_BUDGET, SnapshotBytes, elapsed, encode_into};

// Only four varint u32 fields per index entry. Keep the input digest in
// the immutable record so a hit never rewrites it in the manifest.
const ENTRY_BYTES: usize = 4 * 5;
const MAX_SEGMENTS: usize = 16;
// Four segmented tables, two Effect blobs and a fixed header.
const MANIFEST_RESERVE: usize = (4 * MAX_SEGMENTS + 2) * (32 + 5) + 128;
pub(super) const PARSE_BUDGET: usize = 2 << 20;
pub(super) const TYPE_BUDGET: usize = 3 << 20;
pub(in crate::session) const EFFECT_BUDGET: usize =
    SNAPSHOT_BUDGET - PARSE_BUDGET - TYPE_BUDGET - MANIFEST_RESERVE;

#[derive(Clone, Copy, Encode, Decode)]
pub(super) struct Block {
    segment: u32,
    start: u32,
    len: u32,
}

type Entry = (u32, Block);

type Descriptor = (Fingerprint, u32);

#[derive(Encode, Decode)]
struct Table<Entries> {
    entries: Entries,
    segments: Vec<Descriptor>,
}

#[derive(Encode, Decode)]
struct Manifest<Entries> {
    key: Fingerprint,
    sources: Table<Entries>,
    bodies: Table<Entries>,
    positions: Table<Entries>,
    slots: Table<Entries>,
    effects: Option<(Descriptor, Descriptor)>,
}

pub(super) struct Segment {
    digest: Fingerprint,
    pub bytes: Vec<u8>,
    fresh: bool,
}

impl Segment {
    fn descriptor(&self) -> Descriptor {
        (self.digest, self.bytes.len() as u32)
    }

    pub fn new(bytes: Vec<u8>) -> Self {
        Self {
            digest: blake3::hash(&bytes).into(),
            bytes,
            fresh: true,
        }
    }
}

/// A bounded entry revision. Authenticate the manifest against the project
/// and toolchain before loading it. The manifest pins each segment digest.
#[derive(Default)]
pub struct FirSnapshot {
    pub(super) key: Fingerprint,
    pub(super) sources: Layer,
    pub(super) bodies: Layer,
    pub(super) positions: Layer,
    pub(super) slots: Layer,
    pub(super) effects: Option<(Segment, Segment)>,
}

impl FirSnapshot {
    fn segments(&self) -> impl Iterator<Item = &Segment> {
        self.sources
            .segments
            .iter()
            .chain(&self.bodies.segments)
            .chain(&self.positions.segments)
            .chain(&self.slots.segments)
            .chain(self.effects.iter().flat_map(|(key, facts)| [key, facts]))
    }

    /// The caller can retain unchanged segments already in its store.
    pub fn blocks(&self) -> impl Iterator<Item = (Fingerprint, &[u8], bool)> {
        self.segments()
            .map(|s| (s.digest, s.bytes.as_slice(), s.fresh))
    }

    pub fn manifest(&self, profile: &ProfileHandle) -> Option<Vec<u8>> {
        let index = Manifest {
            key: self.key,
            sources: self.sources.table(),
            bodies: self.bodies.table(),
            positions: self.positions.table(),
            slots: self.slots.table(),
            effects: self
                .effects
                .as_ref()
                .map(|(key, facts)| (key.descriptor(), facts.descriptor())),
        };
        let bytes = bincode::encode_to_vec(index, bincode::config::standard()).ok()?;
        let total = bytes.len() + self.segments().map(|s| s.bytes.len()).sum::<usize>();
        profile.counter("frontend.cache.manifest.encode_bytes", bytes.len() as u64);
        profile.counter(
            "frontend.cache.manifest.buffer_capacity_bytes",
            bytes.capacity() as u64,
        );
        profile.counter("frontend.cache.snapshot_bytes", total as u64);
        (total <= SNAPSHOT_BUDGET).then_some(bytes)
    }

    /// Read from a verified manifest. Missing or damaged segments are cache
    /// misses for only the records that referred to them.
    pub fn load(
        manifest: &[u8],
        profile: &ProfileHandle,
        mut read: impl FnMut(Fingerprint, usize) -> Option<Vec<u8>>,
    ) -> Option<Self> {
        profile.counter(
            "frontend.cache.manifest.decode_bytes",
            manifest.len() as u64,
        );
        let start = profile.is_enabled().then(Instant::now);
        let (index, used): (Manifest<Vec<Entry>>, _) = bincode::decode_from_slice(
            manifest,
            bincode::config::standard().with_limit::<{ 64 << 20 }>(),
        )
        .ok()?;
        profile.counter("frontend.cache.manifest.decode_ns", elapsed(start));
        if used != manifest.len() {
            return None;
        }
        let mut remaining = SNAPSHOT_BUDGET.checked_sub(used)?;
        let mut verification = 0;
        let mut segment = |(digest, len): Descriptor| {
            remaining = remaining.checked_sub(len as usize)?;
            let bytes = read(digest, len as usize)
                .filter(|bytes| {
                    let start = profile.is_enabled().then(Instant::now);
                    let valid =
                        bytes.len() == len as usize && blake3::hash(bytes).as_bytes() == &digest;
                    verification += elapsed(start);
                    valid
                })
                .unwrap_or_default();
            Some(Segment {
                digest,
                bytes,
                fresh: false,
            })
        };
        let mut layer = |table: Table<Vec<Entry>>| {
            if table.segments.len() > MAX_SEGMENTS {
                return None;
            }
            Some(Layer {
                entries: table.entries,
                segments: table
                    .segments
                    .into_iter()
                    .map(&mut segment)
                    .collect::<Option<_>>()?,
            })
        };
        let snapshot = Self {
            key: index.key,
            sources: layer(index.sources)?,
            bodies: layer(index.bodies)?,
            positions: layer(index.positions)?,
            slots: layer(index.slots)?,
            effects: index
                .effects
                .and_then(|(key, facts)| Some((segment(key)?, segment(facts)?)))
                .filter(|(key, facts)| !key.bytes.is_empty() && !facts.bytes.is_empty()),
        };
        profile.counter("frontend.cache.segments.verify_ns", verification);
        Some(snapshot)
    }

    // The single-buffer API keeps its self-contained transport. Disk clients
    // publish the manifest and changed segments directly.
    pub(in crate::session) fn unpack(bytes: &[u8], profile: &ProfileHandle) -> Option<Self> {
        if bytes.len() > SNAPSHOT_BUDGET {
            return None;
        }
        let (header, bytes) = bytes.split_at_checked(4)?;
        let len = u32::from_le_bytes(header.try_into().ok()?) as usize;
        let (manifest, mut data) = bytes.split_at_checked(len)?;
        let snapshot = Self::load(manifest, profile, |_, len| {
            let (head, tail) = data.split_at_checked(len)?;
            data = tail;
            Some(head.to_vec())
        })?;
        data.is_empty().then_some(snapshot)
    }

    pub(in crate::session) fn pack(self, profile: &ProfileHandle) -> Option<Vec<u8>> {
        let manifest = self.manifest(profile)?;
        let total = 4 + manifest.len() + self.segments().map(|s| s.bytes.len()).sum::<usize>();
        if total > SNAPSHOT_BUDGET {
            return None;
        }
        let mut bytes = Vec::with_capacity(total);
        bytes.extend_from_slice(&(manifest.len() as u32).to_le_bytes());
        bytes.extend_from_slice(&manifest);
        for s in self.segments() {
            bytes.extend_from_slice(&s.bytes);
        }
        Some(bytes)
    }
}

#[derive(Default)]
pub(super) struct Layer {
    pub entries: Vec<Entry>,
    segments: Vec<Segment>,
}

impl Layer {
    fn table(&self) -> Table<&[Entry]> {
        Table {
            entries: &self.entries,
            segments: self.segments.iter().map(Segment::descriptor).collect(),
        }
    }

    pub fn get(&self, block: Block) -> Option<(Fingerprint, &[u8])> {
        let segment = self.segments.get(block.segment as usize)?;
        let record = segment
            .bytes
            .get(block.start as usize..)?
            .get(..block.len as usize)?;
        let (digest, bytes) = record.split_at_checked(32)?;
        Some((digest.try_into().ok()?, bytes))
    }

    pub fn size(&self) -> usize {
        self.segments.iter().map(|s| s.bytes.len()).sum::<usize>()
            + self.entries.len() * ENTRY_BYTES
    }

    pub fn save_positions(
        self,
        positions: Option<Positions>,
        budget: usize,
        profile: &ProfileHandle,
    ) -> Option<Self> {
        let Some(positions) = positions else {
            let reused = self.entries.iter().map(|(_, block)| block.len as u64).sum();
            profile.counter("frontend.cache.positions.reuse_bytes", reused);
            profile.counter("frontend.cache.positions.encode_bytes", 0);
            return (self.size() <= budget).then_some(self);
        };
        let records = positions.iter().map(|(id, ranges)| {
            (
                *id,
                super::positions::fingerprint(ranges),
                super::positions::Deltas(ranges),
            )
        });
        self.save_table(records, budget, profile, "positions")
    }

    // Every record in these tables is needed for the Effect proof.
    pub fn save_table<T: Serialize>(
        mut self,
        records: impl ExactSizeIterator<Item = (u32, Fingerprint, T)>,
        budget: usize,
        profile: &ProfileHandle,
        name: &str,
    ) -> Option<Self> {
        let previous = std::mem::take(&mut self.entries);
        let mut update = self.update(budget);
        update.entries.reserve(records.len());
        for (i, (id, digest, record)) in records.enumerate() {
            let block = previous
                .get(i)
                .filter(|(source, block)| {
                    *source == id
                        && update
                            .previous
                            .get(*block)
                            .is_some_and(|(old, _)| old == digest)
                })
                .map(|(_, block)| *block);
            update.record(id, digest, block, record);
            if update.entries.len() != i + 1 {
                return None;
            }
        }
        Some(update.finish(profile, name))
    }

    pub fn update(self, budget: usize) -> Update {
        Update {
            previous: self,
            budget,
            remaining: budget,
            entries: Vec::new(),
            pending: SnapshotBytes {
                bytes: Vec::new(),
                limit: budget,
            },
        }
    }
}

pub(super) struct Update {
    previous: Layer,
    budget: usize,
    remaining: usize,
    entries: Vec<Entry>,
    pending: SnapshotBytes,
}

impl Update {
    /// Later reachability rounds may still request a body from the input.
    pub fn previous(&self) -> &Layer {
        &self.previous
    }

    pub fn record(
        &mut self,
        id: u32,
        digest: Fingerprint,
        reused: Option<Block>,
        value: impl Serialize,
    ) {
        let Some(limit) = self.remaining.checked_sub(ENTRY_BYTES) else {
            return;
        };
        let block = if let Some(block) = reused {
            if block.len as usize > limit {
                return;
            }
            block
        } else {
            if limit < digest.len() {
                return;
            }
            let start = self.pending.bytes.len();
            self.pending.limit = start + limit;
            self.pending.bytes.extend_from_slice(&digest);
            if !encode_into(value, &mut self.pending) {
                self.pending.bytes.truncate(start);
                return;
            }
            Block {
                segment: self.previous.segments.len() as u32,
                start: start as u32,
                len: (self.pending.bytes.len() - start) as u32,
            }
        };
        self.remaining = limit - block.len as usize;
        self.entries.push((id, block));
    }

    pub fn finish(mut self, profile: &ProfileHandle, name: &str) -> Layer {
        let added = self.pending.bytes.len();
        let allocated = self.pending.bytes.capacity();
        if added != 0 {
            self.previous
                .segments
                .push(Segment::new(self.pending.bytes));
        }
        // Retire superseded segments. Renumber only the small manifest.
        let mut live = vec![false; self.previous.segments.len()];
        for (_, block) in &self.entries {
            live[block.segment as usize] = true;
        }
        let mut positions = Vec::with_capacity(live.len());
        let mut segments = Vec::new();
        for (segment, live) in self.previous.segments.into_iter().zip(live) {
            positions.push(segments.len() as u32);
            if live {
                segments.push(segment);
            }
        }
        for (_, block) in &mut self.entries {
            block.segment = positions[block.segment as usize];
        }
        let payload = self.budget - self.remaining - self.entries.len() * ENTRY_BYTES;
        let mut compacted = 0;
        if segments.len() > MAX_SEGMENTS
            || segments.iter().map(|s| s.bytes.len()).sum::<usize>()
                + self.entries.len() * ENTRY_BYTES
                > self.budget
        {
            let mut data = Vec::with_capacity(payload);
            for (_, block) in &mut self.entries {
                let segment = &segments[block.segment as usize].bytes;
                let start = block.start as usize;
                block.segment = 0;
                block.start = data.len() as u32;
                data.extend_from_slice(&segment[start..start + block.len as usize]);
            }
            compacted = data.len();
            segments = vec![Segment::new(data)];
        }
        if profile.is_enabled() {
            for (metric, value) in [
                ("encode_bytes", added),
                ("reuse_bytes", payload - added),
                ("compact_bytes", compacted),
                ("buffer_capacity_bytes", allocated + compacted),
            ] {
                profile.counter(format!("frontend.cache.{name}.{metric}"), value as u64);
            }
        }
        Layer {
            entries: self.entries,
            segments,
        }
    }
}
