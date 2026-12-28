//! Sparse HIR pages shared by the solver, validation, and published facts.
//! Only a known site without detail denotes the canonical pure summary.
//! An empty effect row on its own says nothing about exits or evidence.
use crate::EffectSummary;
use crate::infer::domain::revision_codec::shared;
use etas_core::Idx;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::marker::PhantomData;
use std::sync::Arc;

type Summary = Arc<EffectSummary>;

#[derive(Clone, Debug, Default, PartialEq, Eq, etas_core::RetainedSize)]
struct Page {
    known: u64,
    has_detail: u64,
    // The immutable pool handles are in ascending set-bit order.
    details: Vec<Summary>,
}

impl Page {
    fn rank(&self, bit: u64) -> usize {
        (self.has_detail & (bit - 1)).count_ones() as usize
    }

    fn at(&self, bit: u64) -> &Summary {
        if self.has_detail & bit == 0 {
            EffectSummary::shared_default()
        } else {
            &self.details[self.rank(bit)]
        }
    }

    fn write(&mut self, bit: u64, value: Option<Summary>) {
        self.known |= bit;
        let rank = self.rank(bit);
        match (self.has_detail & bit != 0, value) {
            (false, None) => (),
            (true, Some(value)) => self.details[rank] = value,
            (false, Some(value)) => {
                self.details.insert(rank, value);
                self.has_detail |= bit;
            }
            (true, None) => {
                self.details.remove(rank);
                self.has_detail &= !bit;
            }
        }
    }

    fn remove(&mut self, removed: u64) {
        self.known &= !removed;
        if self.has_detail & removed != 0 {
            let mut remaining = self.has_detail;
            self.details.retain(|_| {
                let bit = low_bit(remaining);
                remaining ^= bit;
                bit & removed == 0
            });
            self.has_detail &= !removed;
        }
    }
}

fn low_bit(bits: u64) -> u64 {
    bits & bits.wrapping_neg()
}

fn bits(mut word: u64) -> impl Iterator<Item = u64> {
    std::iter::from_fn(move || {
        let bit = low_bit(word);
        word ^= bit;
        (bit != 0).then_some(bit)
    })
}

fn key<I: Idx>(page: u32, bit: u64) -> I {
    I::from_u32(page * 64 + bit.trailing_zeros())
}

fn address(id: impl Idx) -> (u32, u64) {
    let index = id.into_usize();
    ((index / 64) as u32, 1 << (index % 64))
}

#[derive(Clone, Debug, PartialEq, Eq, etas_core::RetainedSize)]
pub struct SiteEffects<I> {
    pages: BTreeMap<u32, Arc<Page>>,
    marker: PhantomData<I>,
}

impl<I> Default for SiteEffects<I> {
    fn default() -> Self {
        Self {
            pages: BTreeMap::new(),
            marker: PhantomData,
        }
    }
}

impl<I: Idx> SiteEffects<I> {
    pub fn len(&self) -> usize {
        self.pages
            .values()
            .map(|page| page.known.count_ones() as usize)
            .sum()
    }

    pub fn is_empty(&self) -> bool {
        self.pages.is_empty()
    }

    pub fn detail_capacity(&self) -> usize {
        self.pages
            .values()
            .map(|page| page.details.capacity())
            .sum()
    }

    // Trace closure may have replaced a detail with the exact default.
    // Compact only after equations converge, when no mutable slot remains.
    pub(crate) fn publish(&mut self, pool: &mut shared::Tables) {
        for page in self.pages.values_mut() {
            let Some(page) = Arc::get_mut(page) else {
                // A retry owns another reference to this already shared page.
                continue;
            };
            let mut mask = page.has_detail;
            page.details.retain_mut(|row| {
                let bit = low_bit(mask);
                mask ^= bit;
                if row == EffectSummary::shared_default() {
                    page.has_detail &= !bit;
                    return false;
                }
                pool.intern(row);
                true
            });
        }
    }

    pub fn shrink_to_fit(&mut self) {
        for page in self.pages.values_mut().filter_map(Arc::get_mut) {
            page.details.shrink_to_fit();
        }
    }

    pub fn get(&self, id: &I) -> Option<&Summary> {
        let (number, bit) = address(*id);
        let page = self.pages.get(&number)?;
        (page.known & bit != 0).then(|| page.at(bit))
    }

    pub(crate) fn has_detail(&self, id: I) -> bool {
        let (number, bit) = address(id);
        self.pages
            .get(&number)
            .is_some_and(|page| page.has_detail & bit != 0)
    }

    pub fn contains_key(&self, id: &I) -> bool {
        self.get(id).is_some()
    }

    // A trace equation can revisit a previously pure expression. Give only
    // that slot private storage, keeping all other sites on the shared page.
    pub(crate) fn get_mut(&mut self, id: &I) -> Option<&mut Summary> {
        let (number, bit) = address(*id);
        let page = self.pages.get_mut(&number)?;
        if page.known & bit == 0 {
            return None;
        }
        let page = Arc::make_mut(page);
        if page.has_detail & bit == 0 {
            page.write(bit, Some(EffectSummary::shared_default().clone()));
        }
        let index = page.rank(bit);
        Some(&mut page.details[index])
    }

    pub(crate) fn record(&mut self, id: I, detail: Option<Summary>) {
        let (number, bit) = address(id);
        let page = self.pages.entry(number).or_default();
        Arc::make_mut(page).write(bit, detail);
    }

    pub fn insert(&mut self, id: I, summary: Summary) {
        let pure = EffectSummary::shared_default();
        if Arc::ptr_eq(&summary, pure) || summary == *pure {
            self.record(id, None);
        } else {
            self.record(id, Some(summary));
        }
    }

    pub fn iter(&self) -> impl Iterator<Item = (I, &Summary)> {
        self.pages.iter().flat_map(|(&number, page)| {
            bits(page.known).map(move |bit| (key(number, bit), page.at(bit)))
        })
    }

    pub fn keys(&self) -> impl Iterator<Item = I> + '_ {
        self.pages
            .iter()
            .flat_map(|(&number, page)| bits(page.known).map(move |bit| key(number, bit)))
    }

    pub fn retain(&mut self, mut keep: impl FnMut(&I, &Summary) -> bool) {
        self.pages.retain(|&number, page| {
            let mut removed = 0;
            for bit in bits(page.known) {
                if !keep(&key(number, bit), page.at(bit)) {
                    removed |= bit;
                }
            }
            if removed == page.known {
                return false;
            }
            if removed != 0 {
                Arc::make_mut(page).remove(removed);
            }
            true
        });
    }

    pub fn extend(&mut self, incoming: Self) {
        use std::collections::btree_map::Entry;
        for (number, page) in incoming.pages {
            match self.pages.entry(number) {
                Entry::Vacant(entry) => {
                    entry.insert(page);
                }
                Entry::Occupied(mut entry) => {
                    let target = Arc::make_mut(entry.get_mut());
                    target.remove(page.known);
                    target.known |= page.known;
                    for (bit, value) in
                        bits(page.has_detail).zip(Arc::unwrap_or_clone(page).details)
                    {
                        target.write(bit, Some(value));
                    }
                }
            }
        }
    }
}

impl<I: Idx> std::ops::Index<&I> for SiteEffects<I> {
    type Output = Summary;

    fn index(&self, key: &I) -> &Summary {
        self.get(key).expect("missing HIR effect fact")
    }
}

impl<I: Idx> FromIterator<(I, Summary)> for SiteEffects<I> {
    fn from_iter<T: IntoIterator<Item = (I, Summary)>>(sites: T) -> Self {
        let mut result = Self::default();
        for (id, summary) in sites {
            result.insert(id, summary);
        }
        result
    }
}

impl<I: Idx> IntoIterator for SiteEffects<I> {
    type Item = (I, Summary);
    type IntoIter = Box<dyn Iterator<Item = (I, Summary)>>;

    fn into_iter(self) -> Self::IntoIter {
        Box::new(self.pages.into_iter().flat_map(|(number, page)| {
            let Page {
                known,
                has_detail,
                details,
            } = Arc::unwrap_or_clone(page);
            let mut values = details.into_iter();
            bits(known).map(move |bit| {
                let summary = if bit & has_detail != 0 {
                    values.next().expect("effect detail")
                } else {
                    EffectSummary::shared_default().clone()
                };
                (key(number, bit), summary)
            })
        }))
    }
}

// Both portable SDKs and ETASeff2 retain the original ordered map encoding.
// The private codec additionally interns repeated rows for one snapshot.
impl<I: Idx + Serialize> Serialize for SiteEffects<I> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        struct Row<'a>(&'a Summary);
        impl Serialize for Row<'_> {
            fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
                shared::serialize(self.0, serializer)
            }
        }
        let mut output = serializer.serialize_map(Some(self.len()))?;
        for (id, summary) in self.iter() {
            output.serialize_entry(&id, &Row(summary))?;
        }
        output.end()
    }
}

impl<'de, I: Idx + Deserialize<'de>> Deserialize<'de> for SiteEffects<I> {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        struct Nodes<I>(PhantomData<I>);
        impl<'de, I: Idx + Deserialize<'de>> serde::de::Visitor<'de> for Nodes<I> {
            type Value = SiteEffects<I>;

            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("effect summaries keyed by HIR node")
            }

            fn visit_map<A: serde::de::MapAccess<'de>>(
                self,
                mut map: A,
            ) -> Result<Self::Value, A::Error> {
                let mut nodes = SiteEffects::default();
                if shared::active() {
                    let _stage = etas_utils::compiler_memory::stage("effects.cache.restore_nodes");
                    #[derive(Deserialize)]
                    struct Row(#[serde(with = "shared")] Summary);
                    while let Some((key, Row(value))) = map.next_entry::<I, Row>()? {
                        nodes.insert(key, value);
                    }
                } else {
                    let pure = EffectSummary::shared_default();
                    let mut pool = shared::Tables::default();
                    while let Some((key, value)) = map.next_entry::<I, EffectSummary>()? {
                        let row = (&value != pure.as_ref()).then(|| {
                            let mut row = Arc::new(value);
                            pool.intern(&mut row);
                            row
                        });
                        nodes.record(key, row);
                    }
                }
                Ok(nodes)
            }
        }
        d.deserialize_map(Nodes(PhantomData))
    }
}

impl super::EffectFacts {
    pub(crate) fn report_sites(&self, hir: &etas_hir::HirRevision) {
        use etas_utils::compiler_memory as memory;
        let pages = || {
            self.expr_effects
                .pages
                .values()
                .chain(self.stmt_effects.pages.values())
        };
        let details = || pages().flat_map(|page| &page.details);
        if memory::enabled() {
            let known = self.expr_effects.len() + self.stmt_effects.len();
            let exceptions = pages().map(|page| page.details.len()).sum::<usize>();
            let evidence = details()
                .filter(|row| {
                    row.escaping_effects.is_empty()
                        && row.requested_actions.is_empty()
                        && row.default_actions.is_empty()
                        && row.handled_actions.is_empty()
                        && row.support == crate::InterpreterSupport::LocalOnly
                        && !matches!(
                            row.handler_requests,
                            crate::RequestInstantiationSummary::Unavailable
                        )
                })
                .count();
            memory::count("effects.sites.known_pure", known - exceptions);
            memory::count("effects.sites.pure_with_evidence", evidence);
            memory::count(
                "effects.sites.unknown",
                (hir.exprs.len() + hir.stmts.len()).saturating_sub(known),
            );
            memory::count("effects.sites.exceptions", exceptions);
        }
        // A capacity lower bound for the published pages and unique pool
        // slots. Nested shared graphs and allocation headers are excluded.
        let estimate = || {
            let rows = details()
                .chain(self.unit_effects.shared().values())
                .chain(self.symbol_effects.shared().values())
                .chain(self.item_effects.shared().values())
                .map(Arc::as_ptr)
                .collect::<std::collections::HashSet<_>>();
            let pool = rows.len() * size_of::<EffectSummary>();
            memory::count("effects.summary_pool.rows", rows.len());
            memory::count("effects.summary_pool.bytes", pool);
            pool + pages()
                .map(|p| size_of::<Page>() + p.details.capacity() * size_of::<Summary>())
                .sum::<usize>()
                + self.unit_effects.capacity() * size_of::<(crate::EffectUnit, Summary)>()
                + self.item_effects.capacity() * size_of::<(etas_hir::HirItemId, Summary)>()
                + self.symbol_effects.capacity() * size_of::<(etas_hir::SymbolId, Summary)>()
        };
        let sample = memory::enabled().then(estimate);
        memory::retained(memory::Owner::Effects, || sample.unwrap_or_else(estimate));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use etas_hir::HirExprId;

    #[test]
    fn site_patch_preserves_sparse_evidence_and_ordered_revision_wire() {
        let mut sites = SiteEffects::default();
        let pure = EffectSummary::shared_default().clone();
        let evidence = Arc::new(EffectSummary {
            exits: Some(Default::default()),
            ..Default::default()
        });
        for id in [65, 127, 2, 0, 63, 4096] {
            sites.insert(
                HirExprId(id),
                if id % 2 == 0 {
                    pure.clone()
                } else {
                    evidence.clone()
                },
            );
        }
        let original = sites.clone();
        sites.retain(|id, _| id.0 != 63 && id.0 != 127);
        let mut patch = SiteEffects::default();
        patch.insert(HirExprId(63), pure.clone());
        patch.insert(HirExprId(64), evidence.clone());
        sites.extend(patch);
        assert_eq!(original[&HirExprId(63)], evidence);
        assert!(sites.get(&HirExprId(127)).is_none());
        assert_eq!(sites[&HirExprId(63)], pure);
        let reference = BTreeMap::from([
            (HirExprId(0), pure.clone()),
            (HirExprId(2), pure.clone()),
            (HirExprId(63), pure.clone()),
            (HirExprId(64), evidence.clone()),
            (HirExprId(65), evidence),
            (HirExprId(4096), pure),
        ]);
        let config = bincode::config::standard();
        let bytes = bincode::serde::encode_to_vec(&sites, config).unwrap();
        assert_eq!(
            bytes,
            bincode::serde::encode_to_vec(reference, config).unwrap()
        );
        let (restored, used): (SiteEffects<HirExprId>, _) =
            bincode::serde::decode_from_slice(&bytes, config).unwrap();
        assert_eq!(used, bytes.len());
        assert_eq!(restored, sites);
        assert!(Arc::ptr_eq(
            &restored[&HirExprId(64)],
            &restored[&HirExprId(65)]
        ));
    }
}
