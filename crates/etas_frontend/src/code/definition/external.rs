use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};

use etas_code::{
    CallableId,
    descriptor::{CallableHeaderInfo, DescriptorGraph, DescriptorLimits},
};
use etas_types::{CheckedReflectionTarget, SymbolTypeFact};

use super::DefinitionCatalog;
use crate::code::descriptor::ProjectionError;

mod agents;
pub(super) use agents::ExternalAgent;

#[derive(serde::Serialize, serde::Deserialize, Clone, PartialEq, Eq, etas_core::RetainedSize)]
pub(super) struct ExternalCallable {
    pub canonical: CallableId,
    pub header: CallableHeaderInfo,
    #[serde(skip)]
    pub graph: DescriptorGraph,
    pub body: Option<Arc<etas_code::descriptor::CallableBodyInfo>>,
    pub snapshot: Option<etas_code::descriptor::DefinitionSnapshotInfo>,
}

impl DefinitionCatalog {
    pub(super) fn bind_external_callables(
        &mut self,
        limits: DescriptorLimits,
        execution: bool,
    ) -> Result<(), ProjectionError> {
        let mut required = BTreeMap::new();
        for fact in self.checked.checked_reflections().values() {
            let CheckedReflectionTarget::Callable { declaration } = fact.target else {
                continue;
            };
            if self.callable_bindings.contains_key(&declaration) || fact.selected_spec.is_some() {
                continue;
            }
            let identity = self
                .identities
                .symbol(declaration)
                .ok_or(ProjectionError::MissingDeclaration(declaration))?;
            let callable = CallableId::declaration(identity.clone())?;
            if self.callables.contains_key(&callable) {
                Arc::make_mut(&mut self.data)
                    .callable_bindings
                    .insert(declaration, callable);
            } else {
                required.insert(declaration, callable);
            }
        }
        let mut bindings = required.clone();
        for (symbol, fact) in self
            .checked
            .compiler_symbol_types()
            .map_err(|reason| ProjectionError::Invalid(reason.into()))?
        {
            if !matches!(
                fact,
                SymbolTypeFact::Flow { .. } | SymbolTypeFact::Tool { .. }
            ) || self.callable_bindings.contains_key(symbol)
            {
                continue;
            }
            if let Some(identity) = self.identities.symbol(*symbol)
                && matches!(
                    identity.kind(),
                    etas_code::DefinitionKind::Flow | etas_code::DefinitionKind::Tool
                )
            {
                let callable = CallableId::declaration(identity.clone())?;
                if self.callables.contains_key(&callable) {
                    Arc::make_mut(&mut self.data)
                        .callable_bindings
                        .insert(*symbol, callable);
                } else {
                    bindings.insert(*symbol, callable);
                }
            }
        }
        let mut pending = bindings.values().cloned().collect::<BTreeSet<_>>();
        let requirements = self.checked.standard_library_requirements();
        pending.extend(
            requirements
                .executable_roots
                .iter()
                .filter(|id| id.as_method().is_none())
                .cloned(),
        );
        pending.extend(self.checked.types.methods.entries().filter_map(
            |method| match &method.target {
                etas_types::method::MethodTarget::External { identity }
                    if !execution || requirements.required_methods.contains(identity) =>
                {
                    Some(CallableId::method(identity.clone()))
                }
                _ => None,
            },
        ));
        let standard = self
            .checked
            .standard_library
            .as_ref()
            .map(|library| library.descriptors.clone())
            .or_else(|| {
                self.checked
                    .standard_library_interface
                    .as_ref()
                    .map(|interface| interface.descriptors.clone())
            });
        for set in self
            .checked
            .external_definition_origins()
            .iter()
            .filter_map(|metadata| metadata.descriptors.as_deref())
            .filter(|set| {
                standard
                    .as_deref()
                    .is_none_or(|sdk| !std::ptr::eq(*set, sdk))
            })
            .chain(standard.as_deref())
        {
            let Some(headers) = &set.headers else {
                continue;
            };
            let selected = headers
                .callables
                .iter()
                .filter(|header| pending.contains(&header.id))
                .collect::<Vec<_>>();
            if selected.is_empty() {
                continue;
            }
            let graph = DescriptorGraph::new(set.graph.clone(), limits)?;
            let snapshots = headers
                .snapshots
                .as_ref()
                .filter(|_| !execution)
                .map(|snapshots| {
                    snapshots
                        .flows
                        .iter()
                        .chain(&snapshots.tools)
                        .map(|snapshot| (&snapshot.identity, snapshot))
                        .collect::<BTreeMap<_, _>>()
                });
            let method_snapshots =
                headers
                    .snapshots
                    .as_ref()
                    .filter(|_| !execution)
                    .map(|snapshots| {
                        snapshots
                            .methods
                            .iter()
                            .map(|snapshot| (&snapshot.revision.definition, snapshot))
                            .collect::<BTreeMap<_, _>>()
                    });
            let bodies = headers.bodies.as_ref().map(|bodies| {
                bodies
                    .entries
                    .iter()
                    .map(|body| (&body.callable, body))
                    .collect::<BTreeMap<_, _>>()
            });
            for header in selected {
                let body = bodies
                    .as_ref()
                    .and_then(|bodies| bodies.get(&header.id))
                    .map(|body| Arc::new((*body).clone()));
                let snapshot = if let Some(identity) = header.id.as_declaration() {
                    snapshots
                        .as_ref()
                        .and_then(|snapshots| snapshots.get(identity))
                } else {
                    method_snapshots
                        .as_ref()
                        .and_then(|snapshots| snapshots.get(&header.id))
                }
                .map(|snapshot| (*snapshot).clone());
                if let Some(existing) = self.external_callables.get(&header.id) {
                    if existing.header != *header
                        || existing.graph != graph
                        || existing.body != body
                        || existing.snapshot != snapshot
                    {
                        return Err(ProjectionError::Invalid(
                            "external callable has conflicting portable definitions".into(),
                        ));
                    }
                } else {
                    Arc::make_mut(&mut self.data).external_callables.insert(
                        header.id.clone(),
                        ExternalCallable {
                            canonical: header.id.clone(),
                            header: header.clone(),
                            graph: graph.clone(),
                            body,
                            snapshot,
                        },
                    );
                }
            }
        }
        for (symbol, callable) in required {
            if !self.external_callables.contains_key(&callable) {
                return Err(ProjectionError::MissingIdentity(
                    "external reflected callable has no portable definition header".into(),
                ));
            }
            Arc::make_mut(&mut self.data)
                .callable_bindings
                .insert(symbol, callable);
        }
        for (symbol, callable) in bindings {
            if self.external_callables.contains_key(&callable) {
                Arc::make_mut(&mut self.data)
                    .callable_bindings
                    .insert(symbol, callable);
            }
        }
        Ok(())
    }
}
