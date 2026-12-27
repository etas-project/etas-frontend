//! A portable proof that the previous fixed point still solves this revision.
//!
//! An SCC can be reused without solving it when all its transfer functions,
//! seeds and edges are identical. Check this simultaneously for every SCC,
//! including late edges (generic substitutions, calls through values, handlers).
//! A changed scalar leaf is checked against its *use*, not just its type.
//! Anything outside this equivalence relation goes through the normal solver.
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::{Arc, OnceLock};

use etas_effects::{EffectOutput, EffectSummary};
use etas_hir::{HirExpr, HirItemId, HirLiteral, HirStmt};
use serde::{Deserialize, Serialize};

use super::fir_cache::{SNAPSHOT_BUDGET, decode, encode};
use crate::{CheckScope, ProjectContext};

type Digest = [u8; 32];

#[derive(Clone, Debug, Serialize, Deserialize, etas_core::RetainedSize)]
pub(crate) struct Key {
    inputs: Digest,
    owners: BTreeMap<HirItemId, Digest>,
}

/// In-process sessions retain the prepared snapshot, never the mutable solver
/// or the verified executable plans. The FIR path stores a bounded byte record.
#[derive(Clone, etas_core::RetainedSize)]
pub(crate) struct Revision {
    key: Key,
    facts: Arc<EffectOutput>,
}

#[derive(Default)]
pub(crate) struct Session {
    pub previous: Option<Revision>,
    pub next: OnceLock<Revision>,
}

pub(crate) struct Match {
    pub facts: std::sync::Mutex<Option<Arc<EffectOutput>>>,
    pub checked: usize,
}

/// The portable snapshot and the current dependency metadata are independent.
/// Prepare both on the request's existing team, keeping their timings separate.
pub(crate) struct Lookup<'a> {
    pub key: Option<Key>,
    pub record: Option<&'a [u8]>,
    pub hit: Option<Match>,
}

impl Lookup<'_> {
    pub fn prepare<T: Send + Sync>(
        &mut self,
        control: Option<&dyn etas_utils::PipelineExecutionControl>,
        prepare: impl Fn() -> T + Sync,
    ) -> Result<(T, u64), etas_utils::PipelineInterruption> {
        let Some((key, bytes)) = self.key.as_ref().zip(self.record.take()) else {
            return Ok((prepare(), 0));
        };
        let metadata = OnceLock::new();
        let revision = OnceLock::new();
        let executor = etas_utils::CompilerExecutor::for_request(2);
        executor.try_map([false, true], control, |lookup| {
            if lookup {
                let started = std::time::Instant::now();
                let hit = key.restore(None, Some(bytes));
                let _ = revision.set((hit, started.elapsed().as_nanos() as u64));
            } else {
                let _ = metadata.set(prepare());
            }
            Ok(())
        })?;
        let (hit, elapsed) = revision.into_inner().expect("completed revision lookup");
        self.hit = hit;
        Ok((
            metadata.into_inner().expect("completed external metadata"),
            elapsed,
        ))
    }
}

impl Key {
    pub fn new(context: &ProjectContext, in_memory: bool) -> Option<Self> {
        if context.candidate.is_some()
            || context.library_effect_analysis.is_some()
            || (context.standard_method_loader.is_some()
                && context.input.options.standard_library_artifact.is_none())
            || !context.diagnostics.is_empty()
        {
            return None;
        }
        let types = context.types.as_ref()?;
        let hir = &context.hir.as_ref()?.hir;
        // Agent exit summaries can contain session-local receiver projections.
        // They do not travel in the portable EffectFacts codec.
        if !in_memory
            && hir
                .items
                .iter()
                .any(|(_, item)| matches!(item, etas_hir::HirItem::Agent(_)))
        {
            return None;
        }
        let mut leaves = BTreeMap::new();
        let mut owners = BTreeMap::new();
        // Check the transfer at the use, including the exact integer
        // identities observed by checked_total_integer_identity. No call,
        // index, limit, default or pattern operands are erased.
        let mut visit = |expr, arithmetic: bool| {
            let Some(HirExpr::Literal(HirLiteral::Int { text, span })) = hir.exprs.get(expr) else {
                return Some(());
            };
            let Some(&ty) = types.facts.expr_types.get(&expr) else {
                return Some(());
            };
            let Some(etas_types::Type::Primitive(p)) = types.store.get(ty) else {
                return Some(());
            };
            let value = etas_types::checked_integer_literal(text, *p).ok()?;
            let observation = if arithmetic {
                value.magnitude.min(2) as u8
            } else {
                0
            };
            let owner = *hir.index().expr_item.get(&expr)?;
            let start = span.range.start.0 as usize;
            let end = span.range.end.0 as usize;
            leaves.insert(
                (span.source.0, start),
                (end, expr, owner, ty, observation, text),
            );
            Some(())
        };
        for (_, stmt) in hir.stmts.iter() {
            // Integer returns have the Any return observation. Local stores
            // transfer only the value's type and provenance.
            match stmt {
                HirStmt::Return {
                    value: Some(id), ..
                }
                | HirStmt::Assign { value: id, .. }
                | HirStmt::Var { value: id, .. }
                | HirStmt::Let { value: id, .. } => visit(*id, false)?,
                _ => {}
            }
        }
        for (_, node) in hir.exprs.iter() {
            match node {
                HirExpr::Binary { lhs, rhs, .. } => {
                    visit(*lhs, true)?;
                    visit(*rhs, true)?;
                }
                HirExpr::Record(record) => {
                    for field in &record.fields {
                        if let etas_hir::HirFieldInit::Named { value, .. } = field {
                            visit(*value, false)?;
                        }
                    }
                }
                _ => {}
            }
        }
        let mut hash = blake3::Hasher::new();
        let input = &context.input;
        let reachable = (context.check_scope == CheckScope::EntryReachable)
            .then_some(&context.reachability.as_ref()?.analysis_items);
        let layout = (
            reachable,
            hir.items.len(),
            hir.stmts.len(),
            hir.exprs.len(),
            types.store.len(),
            types.store.base().map(|base| base.identity()),
            types.store.local_types(),
            // Only typed application sites can vary with the edited scalar.
            // The declaration base and SDK are pinned by the revision. Avoid
            // re-encoding all installed signatures and method bodies here.
            hir.exprs
                .iter()
                .map(|(id, _)| {
                    (
                        types.facts.expr_types.get(&id),
                        types.facts.generic_instantiations.get(&id),
                        types.facts.source_flow_calls.get(&id),
                        types.facts.checked_method_calls.get(&id),
                    )
                })
                .collect::<Vec<_>>(),
        );
        let bytes = encode(layout, SNAPSHOT_BUDGET)?;
        hash.update(blake3::hash(&bytes).as_bytes());
        if in_memory {
            hash.update(&super::fir_cache::revision_environment(
                input,
                &context.std_registry,
            )?);
        }
        for source in &input.sources {
            let mut cursor = 0;
            let bytes = source.text.as_bytes();
            hash.update(&source.id.0.to_le_bytes());
            hash.update(&(bytes.len() as u64).to_le_bytes());
            for (&(_, start), &(end, expr, owner, ty, observation, text)) in
                leaves.range((source.id.0, 0)..=(source.id.0, usize::MAX))
            {
                if bytes.get(start..end)? != text.as_bytes() {
                    return None;
                }
                let fixed = bytes.get(cursor..start)?;
                hash.update(&fixed.len().to_le_bytes());
                hash.update(fixed);
                hash.update(&encode((start, end, expr, owner, ty, observation), 128)?);
                cursor = end;
                owners
                    .entry(owner)
                    .or_insert_with(|| blake3::Hasher::new())
                    .update(text.as_bytes());
            }
            let tail = bytes.get(cursor..)?;
            hash.update(&tail.len().to_le_bytes());
            hash.update(tail);
        }
        Some(Self {
            inputs: *hash.finalize().as_bytes(),
            owners: owners
                .into_iter()
                .map(|(id, h)| (id, *h.finalize().as_bytes()))
                .collect(),
        })
    }

    fn compare(&self, old: &Self, facts: Arc<EffectOutput>) -> Option<Match> {
        if self.inputs != old.inputs || !self.owners.keys().eq(old.owners.keys()) {
            return None;
        }
        let dirty: BTreeSet<_> = self
            .owners
            .iter()
            .filter_map(|(id, hash)| (old.owners.get(id) != Some(hash)).then_some(*id))
            .collect();
        let checked = facts
            .facts
            .unit_effects
            .keys()
            .filter_map(|unit| unit.owner())
            .filter(|id| dirty.contains(id))
            .collect::<BTreeSet<_>>()
            .len();
        Some(Match {
            facts: std::sync::Mutex::new(Some(facts)),
            checked,
        })
    }

    pub fn restore(&self, session: Option<&Session>, record: Option<&[u8]>) -> Option<Match> {
        if let Some(previous) = session.and_then(|s| s.previous.as_ref()) {
            return self.compare(&previous.key, previous.facts.clone());
        }
        let (key, bytes): (Key, &[u8]) = decode(record?)?;
        if key.inputs != self.inputs {
            return None;
        }
        let (mut output, nodes): (EffectOutput, NodeFacts) = decode(bytes)?;
        nodes.restore(&mut output)?;
        self.compare(&key, Arc::new(output))
    }

    pub fn save(
        self,
        session: Option<&Session>,
        reuse: Option<&Match>,
        facts: Option<EffectOutput>,
        old: Option<&[u8]>,
    ) -> Option<Vec<u8>> {
        if let Some(session) = session {
            let facts = if reuse.is_some() {
                session.previous.as_ref()?.facts.clone()
            } else {
                Arc::new(facts?)
            };
            let _ = session.next.set(Revision { key: self, facts });
            return None;
        }
        let encoded;
        let bytes = if let (Some(_), Some(old)) = (reuse, old) {
            decode::<(Key, &[u8])>(old)?.1
        } else {
            let mut facts = facts?;
            // The validated external summaries already supply exactly these
            // graphs. Never persist a second copy of the SDK in this cache.
            facts.facts.external_descriptor_graphs.clear();
            let nodes = NodeFacts::extract(&mut facts);
            encoded = encode((facts, nodes), SNAPSHOT_BUDGET)?;
            &encoded
        };
        encode((self, super::fir_cache::RecordRef(bytes)), SNAPSHOT_BUDGET)
    }
}

/// Keep repeated immutable summaries shared across the wire. Number in HIR
/// order, independent of allocation addresses and worker scheduling. Retain
/// full traces and exits, comparing only against the pure and last entry.
#[derive(Serialize, Deserialize)]
struct NodeFacts {
    rows: Vec<Arc<EffectSummary>>,
    expressions: Vec<(etas_hir::HirExprId, usize)>,
    statements: Vec<(etas_hir::HirStmtId, usize)>,
}

impl NodeFacts {
    fn extract(output: &mut EffectOutput) -> Self {
        fn intern<K: Ord>(
            nodes: &mut HashMap<K, Arc<EffectSummary>>,
            rows: &mut Vec<Arc<EffectSummary>>,
        ) -> Vec<(K, usize)> {
            let mut ordered = nodes.drain().collect::<Vec<_>>();
            ordered.sort_unstable_by(|a, b| a.0.cmp(&b.0));
            ordered
                .into_iter()
                .map(|(id, value)| {
                    if value == rows[0] {
                        return (id, 0);
                    }
                    if rows.last() != Some(&value) {
                        rows.push(value);
                    }
                    (id, rows.len() - 1)
                })
                .collect()
        }
        let mut rows = vec![Arc::new(EffectSummary::default())];
        let expressions = intern(&mut output.facts.expr_effects, &mut rows);
        let statements = intern(&mut output.facts.stmt_effects, &mut rows);
        Self {
            rows,
            expressions,
            statements,
        }
    }

    fn restore(self, output: &mut EffectOutput) -> Option<()> {
        output.facts.expr_effects.reserve(self.expressions.len());
        for (id, row) in self.expressions {
            output
                .facts
                .expr_effects
                .insert(id, self.rows.get(row)?.clone());
        }
        output.facts.stmt_effects.reserve(self.statements.len());
        for (id, row) in self.statements {
            output
                .facts
                .stmt_effects
                .insert(id, self.rows.get(row)?.clone());
        }
        Some(())
    }
}
