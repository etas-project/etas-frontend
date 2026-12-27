//! Compare the current typed slots against small pages of the previous key.
//! A matching page can use the current rows directly. Only the changed pages
//! need deserialization, comparison against the prior values and encoding.

use etas_hir::{HirExprId, HirItemId};
use serde::{Deserialize, Serialize};

use super::{EffectRecord, Fingerprint, decode, elapsed};

#[derive(Clone, Debug, Serialize, Deserialize, etas_core::RetainedSize)]
pub(in crate::session) struct Slot {
    pub owner: HirItemId,
    pub first: u32,
    pub root: HirExprId,
    pub scalar: u8,
    pub digest: Fingerprint,
}

const PAGE: usize = 64;

pub(super) fn pages(slots: &[Slot]) -> impl ExactSizeIterator<Item = (u32, Fingerprint, &[Slot])> {
    slots.chunks(PAGE).enumerate().map(|(i, slots)| {
        // Fixed-width hash input. Include all fields used by the comparison.
        const ROW: usize = 4 + 4 + 4 + 1 + 32;
        let mut bytes = [0; PAGE * ROW];
        for (out, slot) in bytes.chunks_exact_mut(ROW).zip(slots) {
            out[..4].copy_from_slice(&slot.owner.0.to_le_bytes());
            out[4..8].copy_from_slice(&slot.first.to_le_bytes());
            out[8..12].copy_from_slice(&slot.root.0.to_le_bytes());
            out[12] = slot.scalar;
            out[13..].copy_from_slice(&slot.digest);
        }
        (
            i as u32,
            blake3::hash(&bytes[..slots.len() * ROW]).into(),
            slots,
        )
    })
}

impl EffectRecord<'_> {
    pub(in crate::session) fn decode_slots(&self, current: &[Slot]) -> Option<Vec<Slot>> {
        let start = self.profile.is_enabled().then(std::time::Instant::now);
        let mut decoded = 0;
        let mut slots = Vec::with_capacity(current.len());
        let pages = pages(current);
        if pages.len() != self.slots.entries.len() {
            return None;
        }
        for (&(page, block), (i, expected, rows)) in self.slots.entries.iter().zip(pages) {
            let (digest, bytes) = self.slots.get(block)?;
            if page == i && digest == expected {
                slots.extend_from_slice(rows);
            } else {
                decoded += bytes.len();
                slots.extend(decode::<Vec<Slot>>(bytes)?);
            }
        }
        self.profile
            .counter("frontend.cache.slots.decode_bytes", decoded as u64);
        self.profile
            .counter("frontend.cache.slots.lookup_ns", elapsed(start));
        Some(slots)
    }
}
