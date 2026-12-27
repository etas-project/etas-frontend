//! Local sites with the default summary are very dense, but linked HIR IDs
//! can have large holes. Keep only populated pages. Joining finished workers
//! touches one machine word per 64 sites and never copies an EffectSummary.
use etas_core::Idx;
use std::{collections::BTreeMap, marker::PhantomData};

const WORDS: usize = 32;
const PAGE: usize = 64 * WORDS;
type Bits = [u64; WORDS];

#[derive(Clone)]
pub(super) struct PureSites<I>(BTreeMap<usize, Box<Bits>>, PhantomData<I>);

impl<I> Default for PureSites<I> {
    fn default() -> Self {
        Self(BTreeMap::new(), PhantomData)
    }
}

impl<I: Idx> PureSites<I> {
    pub(super) fn insert(&mut self, id: I) {
        let index = id.into_usize();
        self.0.entry(index / PAGE).or_default()[index % PAGE / 64] |= 1 << (index % 64);
    }

    pub(super) fn remove(&mut self, id: &I) -> bool {
        let index = id.into_usize();
        let Some(bits) = self.0.get_mut(&(index / PAGE)) else {
            return false;
        };
        let word = &mut bits[index % PAGE / 64];
        let mask = 1 << (index % 64);
        let found = *word & mask != 0;
        *word &= !mask;
        found
    }

    pub(super) fn extend(&mut self, other: Self) {
        for (page, bits) in other.0 {
            self.0
                .entry(page)
                .and_modify(|existing| {
                    for (word, new) in existing.iter_mut().zip(bits.iter()) {
                        *word |= *new;
                    }
                })
                .or_insert(bits);
        }
    }

    pub(super) fn len(&self) -> usize {
        self.0
            .values()
            .flat_map(|bits| bits.iter())
            .map(|word| word.count_ones() as usize)
            .sum()
    }

    fn ids(base: usize, mut word: u64) -> impl Iterator<Item = I> {
        std::iter::from_fn(move || {
            if word == 0 {
                return None;
            }
            let offset = word.trailing_zeros();
            word &= word - 1;
            Some(I::from_u32(base as u32 + offset))
        })
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = I> + '_ {
        self.0.iter().flat_map(|(&page, bits)| {
            bits.iter()
                .enumerate()
                .flat_map(move |(index, &word)| Self::ids(page * PAGE + index * 64, word))
        })
    }

    pub(super) fn retain(&mut self, keep: impl Fn(&I) -> bool) {
        self.0.retain(|page, bits| {
            for (index, word) in bits.iter_mut().enumerate() {
                for id in Self::ids(*page * PAGE + index * 64, *word) {
                    if !keep(&id) {
                        *word &= !(1 << (id.into_usize() % 64));
                    }
                }
            }
            bits.iter().any(|word| *word != 0)
        });
    }
}
