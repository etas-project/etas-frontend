use super::EffectSpecializationError;
use crate::{ActionTraceDomain, ParameterCallTarget};
use etas_core::Span;

pub(crate) enum ParameterCallSubstitution {
    Symbolic,
    Trace(ActionTraceDomain),
}

pub(crate) fn substitute_parameter_calls(
    root: &ActionTraceDomain,
    mut resolve: impl FnMut(
        ParameterCallTarget,
        &str,
        Span,
    ) -> Result<ParameterCallSubstitution, EffectSpecializationError>,
) -> Result<ActionTraceDomain, EffectSpecializationError> {
    // These cases are already final. A closed shared trace needs no
    // callback resolution and no temporary traversal buffers.
    match root {
        ActionTraceDomain::Shared(body) if body.parameter_calls.is_empty() => {
            return Ok(root.clone());
        }
        ActionTraceDomain::Empty
        | ActionTraceDomain::Event(_)
        | ActionTraceDomain::TaskAwait { .. }
        | ActionTraceDomain::UnknownOrder(_)
        | ActionTraceDomain::Recursive { body: None, .. } => return Ok(root.clone()),
        _ => {}
    }
    enum Work<'a> {
        Visit(&'a ActionTraceDomain),
        Shared(&'a ActionTraceDomain),
        Seq(usize),
        Choice(usize),
        Parallel(usize),
        TaskStart(etas_hir::HirExprId),
        DefaultHandler(crate::EffectSet),
        Repeat,
        Recursive(etas_code::CodeFingerprint),
    }
    let mut pending = vec![Work::Visit(root)];
    let mut values = Vec::new();
    let mut mapped_shared = std::collections::HashMap::<usize, ActionTraceDomain>::new();
    while let Some(work) = pending.pop() {
        match work {
            Work::Visit(trace) => match trace {
                ActionTraceDomain::Shared(body) if body.parameter_calls.is_empty() => {
                    values.push(trace.clone());
                }
                ActionTraceDomain::Shared(body) => {
                    if let Some(mapped) =
                        mapped_shared.get(&(std::sync::Arc::as_ptr(body) as usize))
                    {
                        values.push(mapped.clone());
                        continue;
                    }
                    pending.push(Work::Shared(trace));
                    pending.push(Work::Visit(&body.body));
                }
                ActionTraceDomain::DefaultHandler { guards, body } => {
                    pending.push(Work::DefaultHandler(guards.clone()));
                    pending.push(Work::Visit(body));
                }
                ActionTraceDomain::ParameterCall {
                    target,
                    parameter,
                    span,
                } => {
                    values.push(match resolve(**target, parameter, *span)? {
                        ParameterCallSubstitution::Symbolic => trace.clone(),
                        ParameterCallSubstitution::Trace(trace) => trace,
                    });
                }
                ActionTraceDomain::Seq(parts)
                | ActionTraceDomain::Choice(parts)
                | ActionTraceDomain::Parallel(parts) => {
                    pending.push(match trace {
                        ActionTraceDomain::Seq(_) => Work::Seq(parts.len()),
                        ActionTraceDomain::Choice(_) => Work::Choice(parts.len()),
                        ActionTraceDomain::Parallel(_) => Work::Parallel(parts.len()),
                        _ => unreachable!("matched compound trace"),
                    });
                    pending.extend(parts.iter().rev().map(Work::Visit));
                }
                ActionTraceDomain::TaskStart { task_site, body } => {
                    pending.push(Work::TaskStart(*task_site));
                    pending.push(Work::Visit(body));
                }
                ActionTraceDomain::Recursive { id, body } => {
                    if let Some(body) = body {
                        pending.push(Work::Recursive(*id));
                        pending.push(Work::Visit(body));
                    } else {
                        values.push(trace.clone());
                    }
                }
                ActionTraceDomain::Repeat(part) => {
                    pending.push(Work::Repeat);
                    pending.push(Work::Visit(part));
                }
                ActionTraceDomain::Widened {
                    actions,
                    parameter_calls,
                } => {
                    let mut result = ActionTraceDomain::UnknownOrder(actions.clone());
                    for call in parameter_calls {
                        result.seq_assign(
                            match resolve(call.target, &call.parameter, call.span)? {
                                ParameterCallSubstitution::Trace(trace) => trace,
                                ParameterCallSubstitution::Symbolic => {
                                    ActionTraceDomain::ParameterCall {
                                        target: call.target.into(),
                                        parameter: call.parameter.clone(),
                                        span: call.span,
                                    }
                                }
                            },
                        );
                    }
                    values.push(result.widened());
                }
                ActionTraceDomain::Empty
                | ActionTraceDomain::Event(_)
                | ActionTraceDomain::TaskAwait { .. }
                | ActionTraceDomain::UnknownOrder(_) => values.push(trace.clone()),
            },
            Work::Seq(count) | Work::Choice(count) | Work::Parallel(count) => {
                let start = values
                    .len()
                    .checked_sub(count)
                    .ok_or(EffectSpecializationError::InvalidCallableReturnSources)?;
                let parts = values.split_off(start);
                let trace = match work {
                    Work::Parallel(_) => ActionTraceDomain::Parallel(parts),
                    Work::Choice(_) => ActionTraceDomain::from_alternatives(parts),
                    Work::Seq(_) => {
                        let mut parts = parts.into_iter();
                        let mut trace = parts.next().unwrap_or_default();
                        for part in parts {
                            trace.seq_assign(part);
                        }
                        trace
                    }
                    _ => unreachable!(),
                };
                values.push(trace);
            }
            Work::Shared(original) => {
                let body = values
                    .pop()
                    .ok_or(EffectSpecializationError::InvalidCallableReturnSources)?;
                let ActionTraceDomain::Shared(shared) = original else {
                    unreachable!()
                };
                let mapped = if body == shared.body {
                    original.clone()
                } else {
                    body.shared()
                };
                mapped_shared.insert(std::sync::Arc::as_ptr(shared) as usize, mapped.clone());
                values.push(mapped);
            }
            Work::Recursive(id) => {
                let body = values
                    .pop()
                    .ok_or(EffectSpecializationError::InvalidCallableReturnSources)?;
                values.push(ActionTraceDomain::Recursive {
                    id,
                    body: Some(Box::new(body)),
                });
            }
            Work::Repeat => {
                let value = values
                    .pop()
                    .ok_or(EffectSpecializationError::InvalidCallableReturnSources)?;
                values.push(value.repeat());
            }
            Work::TaskStart(task_site) => {
                let body = values
                    .pop()
                    .ok_or(EffectSpecializationError::InvalidCallableReturnSources)?;
                values.push(ActionTraceDomain::TaskStart {
                    task_site,
                    body: Box::new(body),
                });
            }
            Work::DefaultHandler(guards) => {
                let body = values
                    .pop()
                    .ok_or(EffectSpecializationError::InvalidCallableReturnSources)?;
                values.push(ActionTraceDomain::DefaultHandler {
                    guards,
                    body: Box::new(body),
                });
            }
        }
    }
    if values.len() != 1 {
        return Err(EffectSpecializationError::InvalidCallableReturnSources);
    }
    values
        .pop()
        .ok_or(EffectSpecializationError::InvalidCallableReturnSources)
}
