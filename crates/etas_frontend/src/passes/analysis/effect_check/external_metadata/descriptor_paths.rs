//! Restrict alias materialization to identities that can appear in descriptor
//! effects. Scan all graph entries, including symbolic callbacks and arm events.
use etas_code::{
    DefinitionKey,
    descriptor::{
        CallableOutcomeInfo, EffectInfo, EffectTargetInfo, ParameterCallInfo,
        ParameterHandlerScopeInfo, StaticEffectArgInfo, TraceInfo,
    },
};
use std::collections::HashSet;

pub(super) fn referenced(environment: &crate::ProjectEnvironmentInput) -> HashSet<&DefinitionKey> {
    let mut identities = HashSet::new();
    for origin in &environment.external_definition_origins {
        let Some(set) = &origin.descriptors else {
            continue;
        };
        for row in &set.graph.rows {
            for entry in &row.effects {
                effect(&mut identities, entry);
            }
        }
        for trace in &set.graph.traces {
            match trace {
                TraceInfo::Event(action) => effect(&mut identities, action),
                TraceInfo::ParameterCall(call)
                | TraceInfo::Outcome(
                    CallableOutcomeInfo::ParameterNonReturn(call)
                    | CallableOutcomeInfo::ParameterNonReturnTemplate(call),
                ) => callback(&mut identities, call),
                TraceInfo::Widened {
                    parameter_calls, ..
                } => {
                    for call in parameter_calls {
                        callback(&mut identities, call);
                    }
                }
                TraceInfo::Empty
                | TraceInfo::Outcome(_)
                | TraceInfo::Seq(_)
                | TraceInfo::Choice(_)
                | TraceInfo::Recursive { .. }
                | TraceInfo::UnknownOrder(_)
                | TraceInfo::Repeat(_) => {}
            }
        }
    }
    identities
}

fn callback<'a>(identities: &mut HashSet<&'a DefinitionKey>, call: &'a ParameterCallInfo) {
    for ParameterHandlerScopeInfo::Handle { arms } in call.handlers.iter().flatten() {
        for arm in arms {
            effect(identities, &arm.action);
        }
    }
}

fn effect<'a>(identities: &mut HashSet<&'a DefinitionKey>, entry: &'a EffectInfo) {
    let key = match &entry.target {
        EffectTargetInfo::Action { effect, .. } | EffectTargetInfo::Effect(effect) => effect,
    };
    identities.insert(key);
    for argument in &entry.arguments {
        match argument {
            StaticEffectArgInfo::Resource(key)
            | StaticEffectArgInfo::ResourceProjection { root: key, .. } => {
                identities.insert(key);
            }
            StaticEffectArgInfo::Callable(id) => identities.extend(id.as_declaration()),
            StaticEffectArgInfo::Type(_)
            | StaticEffectArgInfo::Integer(_)
            | StaticEffectArgInfo::Wildcard
            | StaticEffectArgInfo::String(_) => {}
        }
    }
}
