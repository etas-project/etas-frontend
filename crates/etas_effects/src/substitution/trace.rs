use super::SummaryMapper;
use crate::{ActionTraceDomain, EffectSet};

pub(crate) fn map_trace<M: SummaryMapper>(
    mapper: &mut M,
    root: &ActionTraceDomain,
) -> Result<ActionTraceDomain, M::Error> {
    map_trace_with_shared(mapper, root, &mut Default::default())
}

// Keys identify live nodes in the source summary. Share this table only
// between roots of that summary under the same substitution.
pub(super) fn map_trace_with_shared<M: SummaryMapper>(
    mapper: &mut M,
    root: &ActionTraceDomain,
    mapped_shared: &mut std::collections::HashMap<usize, Option<Box<ActionTraceDomain>>>,
) -> Result<ActionTraceDomain, M::Error> {
    use ActionTraceDomain as Trace;
    // A missing replacement means the input can be reused. A shared node
    // then needs only a memo entry, not a new trace or a copied child buffer.
    // Only leaves, shared references and immediate bodies of shared nodes
    // may be reused. This keeps clone() shallow even on long unshared chains.
    enum Parent<'a> {
        Shared(&'a Trace),
        Children {
            root: &'a Trace,
            items: &'a [Trace],
            index: usize,
            mapped: Vec<Trace>,
        },
        TaskStart(etas_hir::HirExprId, &'a Trace),
        DefaultHandler(EffectSet, &'a Trace),
        Repeat(&'a Trace),
        Recursive(etas_code::CodeFingerprint, &'a Trace),
    }
    let mut parents = Vec::new();
    let mut trace = root;
    'visit: loop {
        mapper.checkpoint()?;
        let mut value = match trace {
            Trace::Shared(body) => {
                if let Some(mapped) = mapped_shared.get(&(std::sync::Arc::as_ptr(body) as usize)) {
                    mapped.as_deref().cloned()
                } else {
                    parents.push(Parent::Shared(trace));
                    trace = &body.body;
                    continue;
                }
            }
            Trace::DefaultHandler { guards, body } => {
                if let Some(guards) = mapper.default_guards(guards)? {
                    parents.push(Parent::DefaultHandler(guards, body));
                    trace = body;
                    continue;
                }
                Some(Trace::Empty)
            }
            Trace::Seq(parts) | Trace::Choice(parts) | Trace::Parallel(parts) => {
                // Charge the same child edges and join as the substitution
                // worklist, including the join of an empty compound.
                for _ in parts {
                    mapper.checkpoint()?;
                }
                if let Some(first) = parts.first() {
                    parents.push(Parent::Children {
                        root: trace,
                        items: parts,
                        index: 0,
                        mapped: Vec::new(),
                    });
                    trace = first;
                    continue;
                }
                mapper.checkpoint()?;
                None
            }
            Trace::TaskStart { task_site, body } => {
                parents.push(Parent::TaskStart(*task_site, body));
                trace = body;
                continue;
            }
            Trace::Recursive {
                id,
                body: Some(body),
            } => {
                parents.push(Parent::Recursive(*id, body));
                trace = body;
                continue;
            }
            Trace::Repeat(body) => {
                parents.push(Parent::Repeat(body));
                trace = body;
                continue;
            }
            Trace::Event(event) => Some(mapper.event(event)?),
            Trace::UnknownOrder(actions) => Some(Trace::UnknownOrder(
                actions
                    .iter()
                    .cloned()
                    .map(|effect| mapper.effect(effect))
                    .collect::<Result<_, _>>()?,
            )),
            Trace::Widened {
                actions,
                parameter_calls,
            } => {
                let mut calls = Vec::with_capacity(parameter_calls.len());
                for parameter in parameter_calls {
                    mapper.checkpoint()?;
                    let mut parameter = parameter.clone();
                    parameter.target = mapper.parameter_target(parameter.target)?;
                    calls.push(parameter);
                }
                Some(Trace::Widened {
                    actions: actions
                        .iter()
                        .cloned()
                        .map(|effect| mapper.effect(effect))
                        .collect::<Result<_, _>>()?,
                    parameter_calls: calls,
                })
            }
            Trace::ParameterCall {
                target,
                parameter,
                span,
            } => {
                let new = mapper.parameter_target(**target)?;
                (new != **target).then(|| Trace::ParameterCall {
                    target: new.into(),
                    parameter: parameter.clone(),
                    span: *span,
                })
            }
            Trace::Recursive { body: None, .. } | Trace::Empty | Trace::TaskAwait { .. } => None,
        };
        while let Some(parent) = parents.last_mut() {
            if let Parent::Children {
                items,
                index,
                mapped,
                ..
            } = parent
            {
                if let Some(child) = value.take() {
                    if mapped.is_empty() {
                        // First rewritten child. Copy the unchanged prefix once.
                        mapped.reserve_exact(items.len());
                        mapped.extend_from_slice(&items[..*index]);
                    }
                    mapped.push(child);
                } else if !mapped.is_empty() {
                    mapped.push(items[*index].clone());
                }
                *index += 1;
                if let Some(next) = items.get(*index) {
                    trace = next;
                    continue 'visit;
                }
            }
            mapper.checkpoint()?;
            let parent = parents.pop().unwrap();
            value = match parent {
                Parent::Children { root, mapped, .. } => {
                    if mapped.is_empty() && matches!(parents.last(), Some(Parent::Shared(_))) {
                        None
                    } else if mapped.is_empty() {
                        Some(root.clone())
                    } else {
                        Some(match root {
                            Trace::Seq(_) => Trace::Seq(mapped),
                            Trace::Choice(_) => Trace::Choice(mapped),
                            Trace::Parallel(_) => Trace::Parallel(mapped),
                            _ => unreachable!(),
                        })
                    }
                }
                Parent::Shared(original) => {
                    let Trace::Shared(shared) = original else {
                        unreachable!()
                    };
                    let key = std::sync::Arc::as_ptr(shared) as usize;
                    if let Some(value) = value
                        && value != shared.body
                    {
                        let mapped = value.shared();
                        mapped_shared.insert(key, Some(Box::new(mapped.clone())));
                        Some(mapped)
                    } else {
                        mapped_shared.insert(key, None);
                        None
                    }
                }
                Parent::Recursive(id, body) => Some(Trace::Recursive {
                    id,
                    body: Some(Box::new(value.unwrap_or_else(|| body.clone()))),
                }),
                Parent::Repeat(body) => Some(Trace::Repeat(Box::new(
                    value.unwrap_or_else(|| body.clone()),
                ))),
                Parent::TaskStart(task_site, body) => Some(Trace::TaskStart {
                    task_site,
                    body: Box::new(value.unwrap_or_else(|| body.clone())),
                }),
                Parent::DefaultHandler(guards, body) => {
                    let body = value.unwrap_or_else(|| body.clone());
                    Some(if matches!(body, Trace::Empty) {
                        Trace::Empty
                    } else {
                        Trace::DefaultHandler {
                            guards,
                            body: Box::new(body),
                        }
                    })
                }
            };
        }
        return Ok(value.unwrap_or_else(|| root.clone()));
    }
}
