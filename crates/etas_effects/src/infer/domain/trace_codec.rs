//! Preserve trace DAG edges within one independently encoded artifact.
use super::SharedActionTrace;
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use std::{cell::RefCell, collections::HashMap, sync::Arc};

#[derive(Default)]
struct Nodes {
    // A boundary imported by a re-solved caller may be allocated separately
    // from the very same shared trace in another SCC. Canonicalize by
    // fingerprint and structural equality, independent of Arc addresses.
    encoded: HashMap<Arc<SharedActionTrace>, u32>,
    decoded: HashMap<u32, Arc<SharedActionTrace>>,
}

thread_local! {
    static NODES: RefCell<Option<Nodes>> = const { RefCell::new(None) };
}

/// Start a fresh reference namespace for a single serialized payload. Nested
/// payloads (for example separately selectable library bodies) stay independent.
pub struct TraceCodecScope(Option<Nodes>);

impl TraceCodecScope {
    pub fn enter() -> Self {
        Self(NODES.replace(Some(Nodes::default())))
    }
}

impl Drop for TraceCodecScope {
    fn drop(&mut self) {
        NODES.set(self.0.take());
    }
}

fn root_scope() -> Option<TraceCodecScope> {
    NODES
        .with_borrow(|nodes| nodes.is_none())
        .then(TraceCodecScope::enter)
}

#[derive(Serialize)]
enum EncodedNode<'a> {
    Reference(u32),
    Definition(u32, &'a SharedActionTrace),
}

#[derive(Deserialize)]
enum DecodedNode {
    Reference(u32),
    Definition(u32, SharedActionTrace),
}

pub fn serialize<S: Serializer>(
    node: &Arc<SharedActionTrace>,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    let _root = root_scope();
    let (id, seen) = NODES.with_borrow_mut(|nodes| {
        let nodes = nodes.as_mut().unwrap();
        if let Some(id) = nodes.encoded.get(node) {
            return (*id, true);
        }
        let id = u32::try_from(nodes.encoded.len()).expect("trace node count fits u32");
        nodes.encoded.insert(node.clone(), id);
        (id, false)
    });
    if seen {
        EncodedNode::Reference(id).serialize(serializer)
    } else {
        EncodedNode::Definition(id, node).serialize(serializer)
    }
}

pub fn deserialize<'de, D: Deserializer<'de>>(
    deserializer: D,
) -> Result<Arc<SharedActionTrace>, D::Error> {
    let _root = root_scope();
    match DecodedNode::deserialize(deserializer)? {
        DecodedNode::Reference(id) => NODES
            .with_borrow(|nodes| nodes.as_ref().unwrap().decoded.get(&id).cloned())
            .ok_or_else(|| serde::de::Error::custom("unknown shared trace reference")),
        DecodedNode::Definition(id, mut node) => {
            if etas_hir::RevisionRelocation::changes_identity() {
                // Child definitions are already rebound. Recompute once per
                // DAG node, before publishing the Arc to its other readers.
                let body = std::mem::take(&mut node.body);
                let fingerprint =
                    etas_types::RevisionTypeMap::with_native_ids(|| body.structural_identity());
                node = SharedActionTrace::from_body(body, fingerprint);
            }
            let node = Arc::new(node);
            let previous = NODES
                .with_borrow_mut(|nodes| nodes.as_mut().unwrap().decoded.insert(id, node.clone()));
            if previous.is_some() {
                return Err(serde::de::Error::custom(
                    "duplicate shared trace definition",
                ));
            }
            Ok(node)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::infer::domain::ActionTraceDomain;

    #[test]
    fn relocated_callback_matches_fresh_trace_and_exit_location() {
        use crate::{FrozenSourceLocation, ParameterCallTarget};
        use etas_core::{SourceId, Span, TextRange, TextSize};
        use etas_hir::{HirExprId, RevisionRelocation};
        let facts = |start, end, site| {
            let span = Span::new(SourceId(3), TextRange::new(TextSize(start), TextSize(end)));
            let callback = ActionTraceDomain::ParameterCall {
                target: ParameterCallTarget::Interface(0).into(),
                parameter: "callback".into(),
                span,
            };
            let trace = ActionTraceDomain::TaskStart {
                task_site: HirExprId(site),
                body: Box::new(ActionTraceDomain::Repeat(Box::new(callback)).shared()),
            }
            .shared();
            (trace, FrozenSourceLocation::from(span))
        };
        let bytes =
            bincode::serde::encode_to_vec(facts(10, 20, 0), bincode::config::standard()).unwrap();
        let mut map = RevisionRelocation::default();
        map.anchors
            .insert(3, [((10, false), 18), ((20, true), 28)].into());
        map.expressions.push(HirExprId(2));
        let (rebound, _): ((ActionTraceDomain, FrozenSourceLocation), _) = map.decode(|| {
            bincode::serde::decode_from_slice(&bytes, bincode::config::standard()).unwrap()
        });
        assert_eq!(rebound, facts(18, 28, 2));
    }

    #[test]
    fn trace_roundtrip_preserves_shared_subgraphs() {
        let mut trace = ActionTraceDomain::TaskAwait {
            task_site: etas_hir::HirExprId(1),
        };
        for _ in 0..24 {
            trace = ActionTraceDomain::Parallel(vec![trace.clone(), trace]).shared();
        }
        let bytes = {
            let _scope = TraceCodecScope::enter();
            bincode::serde::encode_to_vec((&trace, &trace), bincode::config::standard()).unwrap()
        };
        assert!(bytes.len() < 16_384);
        let (decoded, consumed): ((ActionTraceDomain, ActionTraceDomain), _) = {
            let _scope = TraceCodecScope::enter();
            bincode::serde::decode_from_slice(&bytes, bincode::config::standard()).unwrap()
        };
        assert_eq!(consumed, bytes.len());
        assert!(decoded.0 == trace);
        let (ActionTraceDomain::Shared(left), ActionTraceDomain::Shared(right)) = decoded else {
            panic!("shared roots");
        };
        assert!(Arc::ptr_eq(&left, &right));
        let mut cursor = &left.body;
        while let ActionTraceDomain::Parallel(children) = cursor {
            if let (ActionTraceDomain::Shared(left), ActionTraceDomain::Shared(right)) =
                (&children[0], &children[1])
            {
                assert!(Arc::ptr_eq(left, right));
                cursor = &left.body;
            } else {
                break;
            }
        }
    }
}
