//! A source's significant token boundaries are ordered and disjoint. Store
//! the gap and width of each range. Most token pairs take two bytes.
use serde::Serialize;
use std::sync::Arc;

use super::{EffectRecord, Fingerprint, decode, elapsed};

pub(in crate::session) type Positions = Vec<(u32, Arc<Vec<(u32, u32)>>)>;

pub(super) struct Deltas<'a>(pub &'a [(u32, u32)]);

impl Serialize for Deltas<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut last = 0;
        serializer.collect_seq(self.0.iter().map(|&(start, end)| {
            let pair = (start - last, end - start);
            last = end;
            pair
        }))
    }
}

pub(super) fn fingerprint(ranges: &[(u32, u32)]) -> Fingerprint {
    // Feed whole chunks to the hasher without allocating a second table.
    let mut hash = blake3::Hasher::new();
    let mut bytes = [0; 2048];
    for chunk in ranges.chunks(bytes.len() / 8) {
        for (out, (start, end)) in bytes.chunks_exact_mut(8).zip(chunk) {
            out[..4].copy_from_slice(&start.to_le_bytes());
            out[4..].copy_from_slice(&end.to_le_bytes());
        }
        hash.update(&bytes[..chunk.len() * 8]);
    }
    hash.finalize().into()
}

impl EffectRecord<'_> {
    pub fn decode_positions(&self, current: &Positions) -> Option<Positions> {
        let start = self.profile.is_enabled().then(std::time::Instant::now);
        let mut decoded = 0;
        let mut positions = Vec::with_capacity(current.len());
        if current.len() != self.positions.entries.len() {
            return None;
        }
        for (&(source, block), (id, ranges)) in self.positions.entries.iter().zip(current) {
            let (digest, bytes) = self.positions.get(block)?;
            let ranges = if source == *id && fingerprint(ranges) == digest {
                ranges.clone()
            } else {
                decoded += bytes.len();
                let mut old: Vec<(u32, u32)> = decode(bytes)?;
                let mut end = 0u32;
                for pair in &mut old {
                    let start = end.checked_add(pair.0)?;
                    end = start.checked_add(pair.1)?;
                    *pair = (start, end);
                }
                Arc::new(old)
            };
            positions.push((source, ranges));
        }
        self.profile
            .counter("frontend.cache.positions.decode_bytes", decoded as u64);
        self.profile
            .counter("frontend.cache.positions.lookup_ns", elapsed(start));
        Some(positions)
    }
}
