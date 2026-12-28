//! A revision binds a stable declaration and typed operand layout to local
//! expression slots. A matching scalar use can reuse its facts directly.
//! Changed equations restart their owning SCCs. Unproven layout, frame
//! or dependency mappings use the ordinary whole-project solver.
use std::collections::{BTreeSet, HashMap};
use std::sync::{Arc, OnceLock};

use etas_effects::{
    EffectSummary,
    pipeline::{RevisionAnalysis, RevisionCapture},
};
use etas_hir::{HirExpr, HirItemId, HirLiteral, HirStmt};
use etas_hir::{HirExprId, RevisionRelocation};
use serde::{Deserialize, Serialize};

use super::fir_cache::{
    EFFECT_BUDGET, EffectRecord, EffectUpdate, Positions, SNAPSHOT_BUDGET, Slot, decode, encode,
};
use crate::{CheckScope, ProjectContext};

mod agents;
mod pages;
pub(crate) use agents::{Refinements, capture_agent};

type Digest = [u8; 32];

#[derive(Clone, Debug, etas_core::RetainedSize)]
pub(crate) struct Key {
    inputs: Digest,
    type_layout: Digest,
    types: etas_types::RevisionTypeMap,
    slots: Vec<Slot>,
    positions: Positions,
    expr_count: u32,
    pub has_agents: bool,
}

/// In-process sessions retain the prepared snapshot, never the mutable solver
/// or the verified executable plans. The FIR path stores a bounded byte record.
#[derive(Clone, etas_core::RetainedSize)]
pub(crate) struct Revision {
    key: Key,
    analysis: Arc<RevisionAnalysis>,
    verified: Option<Verified>,
}

#[derive(Default)]
pub(crate) struct Session {
    pub previous: Option<Revision>,
    pub next: OnceLock<Revision>,
}

pub(crate) struct Match {
    pub analysis: Option<RevisionAnalysis>,
    pub refinements: Option<Refinements>,
    pub dirty: BTreeSet<HirItemId>,
    pub relocated: bool,
    types_changed: bool,
    pub verified: Option<Verified>,
    pub equivalents: BTreeSet<HirItemId>,
}

/// The portable snapshot and the current dependency metadata are independent.
/// Prepare both on the request's existing team, keeping their timings separate.
pub(crate) struct Lookup<'a> {
    pub key: Option<Key>,
    pub record: Option<EffectRecord<'a>>,
    pub capture: bool,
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
            || context
                .diagnostics
                .iter()
                .any(|d| d.severity == etas_core::Severity::Error)
        {
            return None;
        }
        let types = context.types.as_ref()?;
        let hir = &context.hir.as_ref()?.hir;
        // Agent exit summaries can contain session-local receiver projections.
        // They do not travel in the portable EffectFacts codec.
        let has_agents = hir
            .items
            .iter()
            .any(|(_, item)| matches!(item, etas_hir::HirItem::Agent(_)));
        let private = has_agents && !in_memory;
        // Identity includes the declaration image and all typed call-site
        // witnesses. Only closed scalar trees in value positions get slots.
        // Limits, patterns, selectors and arguments retain their exact tokens.
        let mut sites = vec![false; hir.exprs.len()];
        for (_, stmt) in hir.stmts.iter() {
            match stmt {
                HirStmt::Return {
                    value: Some(id), ..
                }
                | HirStmt::Assign { value: id, .. }
                | HirStmt::Var { value: id, .. }
                | HirStmt::Let { value: id, .. } => {
                    sites[id.0 as usize] = true;
                }
                _ => {}
            }
        }
        if private {
            // Only ordinary string-valued block results and local values.
            // Injection keys and other direct arguments retain their bytes.
            for (_, block) in hir.blocks.iter() {
                if let Some(id) = block.final_expr
                    && matches!(hir.exprs[id], HirExpr::Literal(HirLiteral::String { .. }))
                {
                    sites[id.0 as usize] = true;
                }
            }
        }
        let mut operands = vec![false; hir.exprs.len()];
        for (id, node) in hir.exprs.iter() {
            match node {
                HirExpr::Binary { lhs, rhs, .. } => {
                    for &id in [lhs, rhs] {
                        if matches!(hir.exprs[id], HirExpr::Literal(HirLiteral::Int { .. })) {
                            operands[id.0 as usize] = true;
                        }
                    }
                }
                HirExpr::Record(record) if !private => {
                    for field in &record.fields {
                        if let etas_hir::HirFieldInit::Named { value, .. } = field {
                            sites[value.0 as usize] = true;
                        }
                    }
                }
                HirExpr::Perform {
                    args, generic_args, ..
                } if args.is_empty() && generic_args.is_empty() => {
                    sites[id.0 as usize] = true;
                }
                _ => {}
            }
        }
        for (_, e) in hir.exprs.iter() {
            if let HirExpr::Lambda {
                body: etas_hir::HirLambdaBody::Expr(id),
                ..
            } = e
                && matches!(hir.exprs[*id], HirExpr::Literal(HirLiteral::Int { .. }))
            {
                sites[id.0 as usize] = true;
            }
        }
        let mut slots = Vec::new();
        let mut nested = vec![false; hir.exprs.len()];
        let mut stack = Vec::new();
        let mut nodes = Vec::new();
        let roots = sites
            .iter()
            .enumerate()
            .filter_map(|(i, &site)| site.then_some(i))
            .chain(
                operands
                    .iter()
                    .enumerate()
                    .filter_map(|(i, &operand)| (operand && !sites[i]).then_some(i)),
            );
        for index in roots {
            let root = HirExprId(index as u32);
            if nested[index] {
                continue;
            }
            let Some(&owner) = hir.index().expr_item.get(&root) else {
                continue;
            };
            let Some(ty) = types.facts.expr_types.get(&root) else {
                continue;
            };
            let span = hir.exprs[root].span(&hir.blocks);
            stack.clear();
            stack.push(root);
            nodes.clear();
            let mut closed = true;
            while let Some(id) = stack.pop() {
                match &hir.exprs[id] {
                    HirExpr::Literal(_) => {}
                    HirExpr::Binary { lhs, rhs, .. } => stack.extend([*lhs, *rhs]),
                    HirExpr::Perform {
                        args, generic_args, ..
                    } if id == root && args.is_empty() && generic_args.is_empty() => {}
                    _ => {
                        closed = false;
                        break;
                    }
                }
                nodes.push(id);
            }
            if !closed {
                continue;
            }
            let Some(source) = context.input.sources.iter().find(|f| f.id == span.source) else {
                continue;
            };
            let Some(bytes) = source
                .text
                .as_bytes()
                .get(span.range.start.to_usize()..span.range.end.to_usize())
            else {
                continue;
            };
            let scalar = if let HirExpr::Literal(HirLiteral::Int { text, .. }) = &hir.exprs[root]
                && let Some(etas_types::Type::Primitive(p)) = types.store.get(*ty)
                && let Ok(value) = etas_types::checked_integer_literal(text, *p)
                && text.as_bytes() == bytes
            {
                if operands[index] {
                    2 + value.magnitude.min(2) as u8
                } else {
                    1
                }
            } else if private
                && sites[index]
                && matches!(hir.exprs[root], HirExpr::Literal(HirLiteral::String { .. }))
            {
                5
            } else if private {
                continue;
            } else {
                0
            };
            nodes.sort_unstable();
            let first = nodes[0].0;
            // Lowering appends operands before their parent. Absent a compact
            // local interval leave this subtree in the ordinary identity.
            if first + nodes.len() as u32 != root.0 + 1 || nodes.last() != Some(&root) {
                continue;
            }
            for node in &nodes[..nodes.len() - 1] {
                nested[node.0 as usize] = true;
            }
            slots.push(Slot {
                owner,
                first,
                root,
                scalar,
                digest: *blake3::hash(bytes).as_bytes(),
            });
        }
        slots.sort_unstable_by_key(|s| s.root);
        // Both token and slot positions are ordered within each file.
        // Advance a cursor instead of a tree lookup for every token.
        let mut holes = HashMap::<_, Vec<_>>::new();
        for (i, slot) in slots.iter().enumerate() {
            let span = hir.exprs[slot.root].span(&hir.blocks);
            holes
                .entry(span.source)
                .or_default()
                .push((span.range.start.0, span.range.end.0, i));
        }
        let mut hash = blake3::Hasher::new();
        let input = &context.input;
        let reachable = if context.check_scope == CheckScope::EntryReachable {
            Some(&context.reachability.as_ref()?.analysis_items)
        } else {
            None
        };
        let concrete = types
            .store
            .iter_local_types()
            .filter(|ty| private || !matches!(ty, etas_types::Type::Var(_)))
            .collect::<Vec<_>>();
        let layout = (
            reachable,
            hir.items.len(),
            hir.stmts.len(),
            hir.blocks.len(),
            hir.pats.len(),
            hir.handler_arms.len(),
            types.store.base_len(),
            types.store.base().map(|base| base.identity()),
            concrete,
            hir.exprs
                .iter()
                .filter(|(id, _)| !nested[id.0 as usize])
                .map(|(id, _)| {
                    (
                        hir.index().expr_item.get(&id),
                        types.facts.expr_types.get(&id),
                        types.facts.generic_instantiations.get(&id),
                        types.facts.source_flow_calls.get(&id),
                        types.facts.checked_method_calls.get(&id),
                    )
                })
                .collect::<Vec<_>>(),
        );
        let (type_map, layout) = if private {
            hash.update(b"private-agent");
            hash.update(&(types.store.len() as u64).to_le_bytes());
            (
                etas_types::RevisionTypeMap::default(),
                encode(&layout, SNAPSHOT_BUDGET)?,
            )
        } else {
            etas_types::RevisionTypeMap::bind(&types.store, || encode(&layout, SNAPSHOT_BUDGET))?
        };
        hash.update(blake3::hash(&layout).as_bytes());
        if in_memory {
            hash.update(&super::fir_cache::revision_environment(
                input,
                &context.std_registry,
            )?);
        }
        let mut positions = Vec::new();
        let mut found = 0;
        for source in &input.sources {
            hash.update(&source.id.0.to_le_bytes());
            let text = source.text.as_bytes();
            if private {
                let mut spans = holes.remove(&source.id).unwrap_or_default();
                spans.sort_unstable();
                let mut previous = 0;
                hash.update(&(text.len() as u64).to_le_bytes());
                hash.update(&(spans.len() as u64).to_le_bytes());
                for (start, end, _) in spans {
                    hash.update(&start.to_le_bytes());
                    hash.update(&end.to_le_bytes());
                    hash.update(text.get(previous..start as usize)?);
                    previous = end as usize;
                    found += 1;
                }
                hash.update(text.get(previous..)?);
                continue;
            }
            let tokens;
            let stream = if let Some(parse) = context
                .parsed_sources
                .iter()
                .find(|p| p.source == source.id && !p.parse.tokens.tokens.is_empty())
            {
                &parse.parse.tokens
            } else {
                // One-shot checks have retired the ASTs. Reconstruct only the
                // token boundaries needed by this file's relocation proof.
                let file = context
                    .sources
                    .as_ref()?
                    .files
                    .iter()
                    .find(|f| f.id == source.id)?;
                tokens = etas_syntax::lex(&file.to_core_source_file());
                &tokens
            };
            let mut spans = holes.remove(&source.id).unwrap_or_default();
            spans.sort_unstable();
            let mut remaining = spans.into_iter().peekable();
            let mut tokens_for_hash = Vec::with_capacity(text.len());
            let mut ranges = Vec::with_capacity(stream.tokens.len());
            let mut skip = 0;
            for token in stream.significant_tokens() {
                let range = token.span.range;
                let start = range.start.0;
                if start < skip {
                    continue;
                }
                let end = if let Some((_, end, idx)) = remaining.next_if(|s| s.0 == start) {
                    tokens_for_hash.extend_from_slice(&u32::MAX.to_le_bytes());
                    tokens_for_hash.extend_from_slice(&(idx as u32).to_le_bytes());
                    skip = end;
                    found += 1;
                    end
                } else {
                    let bytes = text.get(start as usize..range.end.to_usize())?;
                    tokens_for_hash.extend_from_slice(&(bytes.len() as u32).to_le_bytes());
                    tokens_for_hash.extend_from_slice(bytes);
                    range.end.0
                };
                ranges.push((start, end));
            }
            hash.update(&(tokens_for_hash.len() as u64).to_le_bytes());
            hash.update(&tokens_for_hash);
            positions.push((source.id.0, Arc::new(ranges)));
        }
        if found != slots.len() {
            return None;
        }
        let type_layout = *blake3::hash(&encode(type_map.local_ids(), SNAPSHOT_BUDGET)?).as_bytes();
        Some(Self {
            type_layout,
            types: type_map,
            inputs: *hash.finalize().as_bytes(),
            slots,
            positions,
            expr_count: hir.exprs.len() as u32,
            has_agents,
        })
    }

    fn compare(&self, old: &Self) -> Option<(Match, RevisionRelocation)> {
        if self.inputs != old.inputs
            || self.slots.len() != old.slots.len()
            || self.positions.len() != old.positions.len()
        {
            return None;
        }
        let mut dirty = BTreeSet::new();
        let mut equivalents = BTreeSet::new();
        let mut map = RevisionRelocation {
            types_changed: self.type_layout != old.type_layout,
            ..Default::default()
        };
        let (mut a, mut b) = (0, 0);
        let moved = self.expr_count != old.expr_count
            || self
                .slots
                .iter()
                .zip(&old.slots)
                .any(|(n, o)| n.root != o.root);
        for (n, o) in self.slots.iter().zip(&old.slots) {
            if n.owner != o.owner || n.first.checked_sub(b)? != o.first.checked_sub(a)? {
                return None;
            }
            if n.digest != o.digest {
                if n.scalar > 0 && n.scalar == o.scalar {
                    equivalents.insert(n.owner);
                } else {
                    dirty.insert(n.owner);
                }
            }
            if moved {
                map.expressions.extend((b..n.first).map(HirExprId));
                // Removed operands belong exclusively to the replaced
                // subtree. Its complete local fact table is discarded.
                if o.root.0 - o.first == n.root.0 - n.first {
                    map.expressions.extend((n.first..=n.root.0).map(HirExprId));
                } else {
                    map.expressions.extend((o.first..=o.root.0).map(|_| n.root));
                }
            }
            a = o.root.0 + 1;
            b = n.root.0 + 1;
        }
        if moved {
            map.expressions.extend((b..self.expr_count).map(HirExprId));
            if map.expressions.len() != old.expr_count as usize {
                return None;
            }
        }
        for ((id, after), (source, before)) in self.positions.iter().zip(&old.positions) {
            if source != id || before.len() != after.len() {
                return None;
            }
            if before != after {
                let points = map.anchors.entry(*id).or_default();
                for (&(s, e), &(ns, ne)) in before.iter().zip(after.iter()) {
                    points.insert((s, false), ns);
                    points.insert((e, true), ne);
                }
            }
        }

        Some((
            Match {
                analysis: None,
                refinements: None,
                dirty,
                equivalents,
                types_changed: map.types_changed,
                relocated: map.types_changed || moved || !map.anchors.is_empty(),
                verified: None,
            },
            map,
        ))
    }

    pub fn restore(
        &self,
        session: Option<&Session>,
        record: Option<EffectRecord<'_>>,
    ) -> Option<Match> {
        if let Some(previous) = session.and_then(|s| s.previous.as_ref()) {
            let (mut hit, map) = self.compare(&previous.key)?;
            // Relocation goes through the portable codec, which omits
            // receiver projections. Only an intact in-process proof can
            // preserve these and the shared heap equations they depend on.
            if (self.has_agents || previous.key.has_agents) && !hit.unchanged() {
                return None;
            }
            if hit.unchanged()
                && let Some(verified) = &previous.verified
            {
                hit.verified = Some(verified.clone());
            } else {
                hit.analysis = Some(if hit.relocated {
                    let bytes = previous
                        .key
                        .types
                        .scope(|| encode(previous.analysis.as_ref(), EFFECT_BUDGET))?;
                    self.types.scope(|| map.decode(|| decode(&bytes)))?
                } else {
                    (*previous.analysis).clone()
                });
            }
            return hit.validate();
        }
        let record = record?;
        let (inputs, type_layout, slot_count, expr_count): (Digest, Digest, usize, u32) =
            record.decode_key()?;
        if inputs != self.inputs || slot_count != self.slots.len() {
            return None;
        }
        let key = Key {
            types: self.types.clone(),
            type_layout,
            inputs,
            slots: record.decode_slots(&self.slots)?,
            positions: record.decode_positions(&self.positions)?,
            expr_count,
            has_agents: self.has_agents,
        };
        let (mut hit, map) = self.compare(&key)?;
        let analysis = if self.has_agents {
            if !hit.unchanged() {
                return None;
            }
            let (analysis, refinements) = agents::unpack(record)?;
            hit.refinements = Some(refinements);
            analysis
        } else {
            let (mut analysis, nodes): (RevisionAnalysis, NodeFacts) =
                self.types.scope(|| map.decode(|| record.decode_facts()))?;
            nodes.restore(&mut analysis)?;
            analysis
        };
        hit.analysis = Some(analysis);
        hit.validate()
    }

    pub fn save(
        self,
        session: Option<&Session>,
        reuse: Option<&Match>,
        capture: Option<RevisionCapture>,
        verified: Option<Verified>,
        refinements: Option<Refinements>,
    ) -> Option<EffectUpdate> {
        let unchanged = reuse.is_some_and(Match::unchanged);
        if let Some(session) = session {
            let analysis = if unchanged {
                session.previous.as_ref()?.analysis.clone()
            } else {
                let RevisionCapture::Native(analysis) = capture? else {
                    return None;
                };
                Arc::from(analysis)
            };
            let _ = session.next.set(Revision {
                key: self,
                analysis,
                verified,
            });
            return None;
        }
        let key = encode(
            (
                self.inputs,
                self.type_layout,
                self.slots.len(),
                self.expr_count,
            ),
            EFFECT_BUDGET,
        )?;
        let positions = (!unchanged).then_some(self.positions);
        let facts = if unchanged {
            None
        } else if self.has_agents {
            Some(agents::pack(capture?, refinements?)?)
        } else {
            let RevisionCapture::Native(mut analysis) = capture? else {
                return None;
            };
            let nodes = NodeFacts::extract(&mut analysis);
            Some(
                self.types
                    .scope(|| encode((analysis, nodes), EFFECT_BUDGET - key.len()))?,
            )
        };
        Some(EffectUpdate {
            key,
            slots: self.slots,
            positions,
            facts,
        })
    }
}

impl Match {
    fn validate(self) -> Option<Self> {
        if self.relocated && !self.analysis.as_ref()?.relocatable(self.types_changed) {
            return None;
        }
        Some(self)
    }
    pub fn unchanged(&self) -> bool {
        self.dirty.is_empty() && !self.relocated
    }
}

#[derive(Clone, etas_core::RetainedSize)]
pub(crate) struct Verified {
    pub bodies: Arc<HashMap<crate::UnitId, Arc<etas_effects::BodyEffectOutput>>>,
    pub environment: Option<Arc<crate::ValidatedExternalEnvironment>>,
    pub output: crate::SharedEffectOutput,
    pub artifacts: Arc<etas_effects::EffectPipelineArtifacts>,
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
    fn extract(output: &mut RevisionAnalysis) -> Self {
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
        let _stage = etas_utils::compiler_memory::stage("effects.cache.extract_nodes");
        let mut rows = vec![Arc::new(EffectSummary::default())];
        let expressions = intern(&mut output.analysis.inputs.expr_effects, &mut rows);
        let statements = intern(&mut output.analysis.inputs.stmt_effects, &mut rows);
        Self {
            rows,
            expressions,
            statements,
        }
    }

    fn restore(self, output: &mut RevisionAnalysis) -> Option<()> {
        let _stage = etas_utils::compiler_memory::stage("effects.cache.restore_nodes");
        output
            .analysis
            .inputs
            .expr_effects
            .reserve(self.expressions.len());
        for (id, row) in self.expressions {
            output
                .analysis
                .inputs
                .expr_effects
                .insert(id, self.rows.get(row)?.clone());
        }
        output
            .analysis
            .inputs
            .stmt_effects
            .reserve(self.statements.len());
        for (id, row) in self.statements {
            output
                .analysis
                .inputs
                .stmt_effects
                .insert(id, self.rows.get(row)?.clone());
        }
        Some(())
    }
}
