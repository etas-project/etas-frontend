use std::collections::HashMap;

use etas_code::{DefinitionKey, descriptor::*};
use etas_types::{CallableSignature, EffectRowRef, Type, TypeId};

use super::{ProjectionError, scope::Scope};
use crate::{
    CheckedProgramData,
    code::identity::{DefinitionIdentityIndex, GenericDeclaration, TypeDeclaration},
};

#[derive(Clone, Copy, Debug)]
pub struct ProjectedSignature {
    pub ty: TypeInfoRef,
}

/// Revision-local correspondence. A run image restores it with its original type arena.
#[derive(serde::Serialize, serde::Deserialize, Clone, Debug, etas_core::RetainedSize)]
pub struct NativeTypeOrigin {
    pub local: TypeId,
    pub scope: GenericOwner,
    pub descriptor: TypeInfoRef,
}

pub struct NativeDescriptorProjection {
    pub graph: DescriptorGraph,
    pub type_origins: Vec<NativeTypeOrigin>,
}

pub(super) enum Work {
    Type {
        source: TypeId,
        scope: usize,
        target: TypeInfoRef,
    },
    Declaration {
        source: Option<TypeId>,
        declaration: TypeDeclaration,
        scope: usize,
        target: TypeInfoRef,
    },
    Standard {
        source: etas_std::StdType,
        scope: usize,
        module: Vec<String>,
        target: TypeInfoRef,
    },
    Row {
        source: EffectRowRef,
        scope: usize,
        target: EffectRowInfoRef,
    },
    Bounds {
        declaration: GenericDeclaration,
        scope: usize,
        target: GenericParameterRef,
    },
}

/// Projects the reachable checked graph only. Scope is part of memo identity:
/// the interner can reuse Named("T") for unrelated declaration binders.
pub struct DefinitionDescriptorProjector<'a> {
    pub(super) checked: super::DescriptorInput<'a>,
    pub(super) identities: &'a DefinitionIdentityIndex,
    pub(super) limits: DescriptorLimits,
    pub(super) scopes: Vec<Scope>,
    pub(super) types: Vec<Option<TypeInfo>>,
    pub(super) rows: Vec<Option<EffectRowInfo>>,
    pub(super) binders: Vec<GenericParameterInfo>,
    pub(super) traces: Vec<Option<TraceInfo>>,
    pub(super) work: Vec<Work>,
    memo: HashMap<(TypeId, usize), TypeInfoRef>,
    declarations: HashMap<DefinitionKey, TypeInfoRef>,
    pub(super) shared_traces: HashMap<(TypeInfoRef, etas_code::CodeFingerprint), TraceInfoRef>,
    pub(super) imported_handler_scopes:
        HashMap<etas_effects::ParameterHandlerScopeRef, ParameterHandlerScopeInfo>,
    pub(super) epsilon_analysis: etas_effects::trace_spec::EpsilonTraceAnalysis,
    pub(super) epsilon_trace: Option<TraceInfoRef>,
    edges: usize,
    text_bytes: usize,
}

impl<'a> DefinitionDescriptorProjector<'a> {
    pub fn new(
        checked: &'a CheckedProgramData,
        identities: &'a DefinitionIdentityIndex,
        limits: DescriptorLimits,
    ) -> Self {
        Self::from_input(checked.into(), identities, limits)
    }

    pub(crate) fn from_input(
        checked: super::DescriptorInput<'a>,
        identities: &'a DefinitionIdentityIndex,
        limits: DescriptorLimits,
    ) -> Self {
        Self {
            checked,
            identities,
            limits,
            scopes: Vec::new(),
            types: Vec::new(),
            rows: Vec::new(),
            binders: Vec::new(),
            traces: Vec::new(),
            work: Vec::new(),
            memo: HashMap::new(),
            declarations: HashMap::new(),
            shared_traces: HashMap::new(),
            imported_handler_scopes: HashMap::new(),
            epsilon_analysis: Default::default(),
            epsilon_trace: None,
            edges: 0,
            text_bytes: 0,
        }
    }

    pub fn project_signature(
        &mut self,
        owner: GenericOwner,
        signature: &CallableSignature,
        parameter_names: &[Option<String>],
        declared_output: Option<TypeId>,
    ) -> Result<ProjectedSignature, ProjectionError> {
        if signature.params.len() != parameter_names.len() {
            return Err(ProjectionError::Invalid(
                "checked callable parameter names and types have different arity".into(),
            ));
        }
        self.ensure_edges(signature.params.len().saturating_add(2))?;
        let new_binders = if self.scopes.iter().any(|scope| scope.owner == owner) {
            0
        } else {
            signature.generic_params.len()
        };
        self.ensure_nodes(new_binders.saturating_add(1))?;
        let generics = signature
            .generic_params
            .iter()
            .map(GenericDeclaration::from)
            .collect::<Vec<_>>();
        let scope = self.callable_scope(owner, &generics)?;
        let info = self.signature(signature, parameter_names, declared_output, scope)?;
        let ty = self.reserve_type()?;
        self.types[ty.0 as usize] = Some(TypeInfo::Function(info));
        Ok(ProjectedSignature { ty })
    }

    /// Input contract of an overload. Root result/effects, parameter names and
    /// defaults cannot distinguish declarations of the same input signature.
    pub(crate) fn project_overload_inputs(
        &mut self,
        owner: &DefinitionKey,
        signature: &CallableSignature,
    ) -> Result<TypeInfoRef, ProjectionError> {
        self.project_overload_inputs_in_scope(GenericOwner::Declaration(owner.clone()), signature)
    }

    pub(crate) fn project_action_overload_inputs(
        &mut self,
        effect: &DefinitionKey,
        name: &str,
        signature: &etas_types::EffectActionSignature,
    ) -> Result<TypeInfoRef, ProjectionError> {
        self.project_overload_inputs_in_scope(
            GenericOwner::Action {
                effect: effect.clone(),
                name: name.to_owned(),
            },
            &CallableSignature {
                parameter_interface: None,
                generic_params: signature.generic_params.clone(),
                params: signature.params.clone(),
                output: signature.output,
                effects: None,
                requested_actions: None,
            },
        )
    }

    pub(crate) fn project_method_overload_inputs(
        &mut self,
        subject: &DefinitionKey,
        owner_parameters: &[etas_types::CallableGenericParam],
        signature: &CallableSignature,
    ) -> Result<TypeInfoRef, ProjectionError> {
        let mut signature = signature.clone();
        signature
            .generic_params
            .splice(0..0, owner_parameters.iter().cloned());
        self.project_overload_inputs_in_scope(
            GenericOwner::ImplementationPattern(subject.clone()),
            &signature,
        )
    }

    fn project_overload_inputs_in_scope(
        &mut self,
        owner: GenericOwner,
        signature: &CallableSignature,
    ) -> Result<TypeInfoRef, ProjectionError> {
        let parameters = signature
            .generic_params
            .iter()
            .enumerate()
            .map(|(position, parameter)| {
                let mut declaration = GenericDeclaration::from(parameter);
                declaration.name = format!("${position}");
                declaration
            })
            .collect::<Vec<_>>();
        let scope = self.scope(owner, &parameters)?;
        for (position, parameter) in signature.generic_params.iter().enumerate() {
            let binder = self.scopes[scope].own_binders[position];
            self.scopes[scope]
                .binders
                .insert(parameter.name.clone(), binder);
        }
        let parameters = signature
            .params
            .iter()
            .map(|ty| {
                Ok(ParameterInfo {
                    name: None,
                    default: None,
                    ty: self.type_ref(*ty, scope)?,
                })
            })
            .collect::<Result<_, ProjectionError>>()?;
        let output = self.reserve_type()?;
        self.types[output.0 as usize] = Some(TypeInfo::Primitive(PrimitiveInfo::Unit));
        let root = self.reserve_type()?;
        self.types[root.0 as usize] = Some(TypeInfo::Function(SignatureInfo {
            generics: self.scopes[scope].own_binders.clone(),
            parameters,
            output,
            declared_output: None,
            effects: None,
        }));
        Ok(root)
    }

    pub fn project_type_declaration(
        &mut self,
        symbol: etas_hir::SymbolId,
    ) -> Result<TypeInfoRef, ProjectionError> {
        let declaration = self
            .identities
            .type_declarations
            .get(&symbol)
            .ok_or(ProjectionError::MissingDeclaration(symbol))?
            .clone();
        self.declaration_ref(declaration.checked_type, declaration)
    }

    pub(crate) fn project_type_identity(
        &mut self,
        identity: &etas_code::DefinitionKey,
    ) -> Result<TypeInfoRef, ProjectionError> {
        let declaration = self
            .identities
            .type_declarations
            .values()
            .chain(self.identities.type_names.values())
            .find(|declaration| &declaration.identity == identity)
            .cloned()
            .ok_or_else(|| ProjectionError::MissingIdentity(format!("type owner {identity:?}")))?;
        self.declaration_ref(declaration.checked_type, declaration)
    }

    /// Action binders describe payload types; they do not create a callable
    /// body or an executable action declaration in another checked program.
    pub(crate) fn project_action_signature(
        &mut self,
        owner: GenericOwner,
        signature: &etas_types::EffectActionSignature,
    ) -> Result<(), ProjectionError> {
        self.ensure_edges(signature.params.len().saturating_add(1))?;
        let generics = signature
            .generic_params
            .iter()
            .map(GenericDeclaration::from)
            .collect::<Vec<_>>();
        let scope = self.scope(owner, &generics)?;
        for parameter in &signature.generic_params {
            if parameter.kind == etas_types::CallableGenericParamKind::Type {
                self.type_ref(parameter.subject, scope)?;
            }
        }
        for ty in signature
            .params
            .iter()
            .chain(std::iter::once(&signature.output))
        {
            self.type_ref(*ty, scope)?;
        }
        Ok(())
    }

    pub fn project_closed_types(
        &mut self,
        owner: GenericOwner,
        types: &[TypeId],
    ) -> Result<Vec<TypeInfoRef>, ProjectionError> {
        self.ensure_edges(types.len())?;
        let scope = self.scope(owner, &[])?;
        types.iter().map(|ty| self.type_ref(*ty, scope)).collect()
    }

    pub(crate) fn project_implementation_pattern(
        &mut self,
        subject: &DefinitionKey,
        parameters: &[etas_types::CallableGenericParam],
        types: &[TypeId],
    ) -> Result<Vec<TypeInfoRef>, ProjectionError> {
        self.ensure_edges(types.len())?;
        let parameters = parameters
            .iter()
            .map(GenericDeclaration::from)
            .collect::<Vec<_>>();
        let scope = self.scope(
            GenericOwner::ImplementationPattern(subject.clone()),
            &parameters,
        )?;
        types.iter().map(|ty| self.type_ref(*ty, scope)).collect()
    }

    pub(crate) fn project_implementation_contract(
        &mut self,
        owner: &etas_code::ImplementationKey,
        parameters: &[etas_types::CallableGenericParam],
        types: &[TypeId],
    ) -> Result<Vec<TypeInfoRef>, ProjectionError> {
        self.ensure_edges(types.len())?;
        let parameters = parameters
            .iter()
            .map(GenericDeclaration::from)
            .collect::<Vec<_>>();
        let scope = self.scope(GenericOwner::Implementation(owner.clone()), &parameters)?;
        types.iter().map(|ty| self.type_ref(*ty, scope)).collect()
    }

    pub fn project_closed_rows(
        &mut self,
        owner: GenericOwner,
        rows: &[EffectRowRef],
    ) -> Result<Vec<EffectRowInfoRef>, ProjectionError> {
        self.ensure_edges(rows.len())?;
        let scope = self.scope(owner, &[])?;
        rows.iter()
            .map(|row| {
                if let Some(tail) = &row.tail {
                    return Err(ProjectionError::UnresolvedBinder(tail.clone()));
                }
                self.row_ref(row.clone(), scope)
            })
            .collect()
    }

    pub(crate) fn project_closed_analysis_row(
        &mut self,
        owner: GenericOwner,
        row: &etas_effects::EffectRow,
    ) -> Result<EffectRowInfoRef, ProjectionError> {
        if row.open.is_some()
            || row
                .effects
                .iter()
                .any(|effect| matches!(effect, etas_effects::Effect::Var(_)))
        {
            return Err(ProjectionError::Invalid("effect row is not closed".into()));
        }
        let scope = self.scope(owner, &[])?;
        self.analysis_row(row, scope)
    }

    /// The contract's closed action row is a set, not a descriptor traversal.
    /// Keep local action allocation order out of the bound revision identity.
    pub(crate) fn finish_analysis_row_contract_fingerprint(
        mut self,
        owner: GenericOwner,
        row: &etas_effects::EffectRow,
    ) -> Result<etas_code::CodeFingerprint, ProjectionError> {
        let scope = self.scope(owner, &[])?;
        self.finish_row_contract_fingerprint(scope, row)
    }

    pub(crate) fn finish_scoped_analysis_row_contract_fingerprint(
        self,
        owner: &GenericOwner,
        row: &etas_effects::EffectRow,
    ) -> Result<etas_code::CodeFingerprint, ProjectionError> {
        let scope = self
            .scopes
            .iter()
            .position(|scope| &scope.owner == owner)
            .ok_or_else(|| ProjectionError::MissingIdentity("checked row owner".into()))?;
        self.finish_row_contract_fingerprint(scope, row)
    }

    fn finish_row_contract_fingerprint(
        mut self,
        scope: usize,
        row: &etas_effects::EffectRow,
    ) -> Result<etas_code::CodeFingerprint, ProjectionError> {
        let mut references = Vec::new();
        if row.effects.is_empty() {
            references.push(self.analysis_row(row, scope)?);
        } else {
            for effect in row.effects.iter() {
                let singleton = etas_effects::EffectRow {
                    effects: etas_effects::EffectSet::one(effect.clone()),
                    open: row.open,
                };
                references.push(self.analysis_row(&singleton, scope)?);
            }
        }
        let mut budget =
            etas_code::descriptor::DescriptorFingerprintBudget::new(self.limits.max_edges);
        let graph = self.finish()?;
        let ordered = references
            .into_iter()
            .map(|reference| graph.row_fingerprint_with_budget(reference, &mut budget))
            .collect::<Result<std::collections::BTreeSet<_>, _>>()?;
        Ok(etas_code::CodeFingerprint::of_parts(
            "etas.frontend.analysis-row-contract-set.v1",
            ordered
                .iter()
                .map(|fingerprint| fingerprint.as_bytes().as_slice()),
        ))
    }

    /// Canonical identity of one fully concrete checked action instance. This
    /// is the same effect projection used for residual trace patterns; it is
    /// an event label for the shared monitor, not dispatch authority.
    pub(crate) fn concrete_action_instance(
        mut self,
        owner: GenericOwner,
        effect: &etas_effects::Effect,
    ) -> Result<etas_code::contract::CanonicalEffect, ProjectionError> {
        let arguments = match effect {
            etas_effects::Effect::Action(_) => &[][..],
            etas_effects::Effect::AppliedAction(instance) => instance.args.as_slice(),
            _ => {
                return Err(ProjectionError::Invalid(
                    "concrete action instance is not an action".into(),
                ));
            }
        };
        let empty = std::collections::HashMap::new();
        let types =
            etas_types::ty::TypeSubstitutionEngine::existing(self.checked.type_store, &empty);
        for argument in arguments {
            match argument {
                etas_types::EffectArgRef::Type(ty) => {
                    types.validate_closed_argument(*ty).map_err(|error| {
                        ProjectionError::Invalid(format!(
                            "concrete action selector is not closed: {error:?}"
                        ))
                    })?;
                }
                etas_types::EffectArgRef::Wildcard => {
                    return Err(ProjectionError::Invalid(
                        "concrete action instance has a wildcard selector".into(),
                    ));
                }
                _ => {}
            }
        }
        let scope = self.scope(owner, &[])?;
        let info = self.analysis_effect(effect, scope)?;
        let graph = self.finish()?;
        Ok(etas_code::contract::canonical_effect(&graph, &info)?)
    }

    pub(crate) fn project_scoped_types(
        &mut self,
        owner: &GenericOwner,
        types: &[TypeId],
    ) -> Result<Vec<TypeInfoRef>, ProjectionError> {
        self.ensure_edges(types.len())?;
        let scope = self
            .scopes
            .iter()
            .position(|scope| &scope.owner == owner)
            .ok_or_else(|| ProjectionError::MissingIdentity("callable generic scope".into()))?;
        types.iter().map(|ty| self.type_ref(*ty, scope)).collect()
    }

    pub(super) fn signature(
        &mut self,
        signature: &CallableSignature,
        names: &[Option<String>],
        declared: Option<TypeId>,
        scope: usize,
    ) -> Result<SignatureInfo, ProjectionError> {
        if let Some(row) = &signature.effects {
            self.ensure_row(row)?;
        }
        let interface = match &self.scopes[scope].owner {
            GenericOwner::Method(identity) => self
                .checked
                .types
                .methods
                .entries()
                .find_map(|entry| {
                    let symbol = match &entry.target {
                        etas_types::method::MethodTarget::Source { symbol, .. }
                        | etas_types::method::MethodTarget::Agent { symbol, .. } => *symbol,
                        _ => return None,
                    };
                    (self.identities.method(symbol) == Some(identity))
                        .then(|| entry.signature.parameter_interface.clone())
                        .flatten()
                })
                .or_else(|| signature.parameter_interface.clone()),
            _ => signature.parameter_interface.clone(),
        };
        let mut parameters = Vec::with_capacity(signature.params.len());
        for (index, (ty, name)) in signature.params.iter().zip(names).enumerate() {
            if let Some(name) = name {
                self.text(name)?;
            }
            parameters.push(ParameterInfo {
                default: interface
                    .as_ref()
                    .and_then(|parameters| parameters.get(index))
                    .and_then(|parameter| parameter.default.as_ref())
                    .map(|reference| {
                        crate::code::parameter_defaults::project(
                            self.checked,
                            self.identities,
                            reference,
                        )
                    })
                    .transpose()?,
                name: name.clone(),
                ty: self.type_ref(*ty, scope)?,
            });
        }
        let generics = self.scopes[scope].own_binders.clone();
        Ok(SignatureInfo {
            generics,
            parameters,
            output: self.type_ref(signature.output, scope)?,
            declared_output: declared.map(|ty| self.type_ref(ty, scope)).transpose()?,
            effects: signature
                .effects
                .as_ref()
                .map(|row| self.row_ref(row.clone(), scope))
                .transpose()?,
        })
    }

    pub(super) fn type_ref(
        &mut self,
        source: TypeId,
        scope: usize,
    ) -> Result<TypeInfoRef, ProjectionError> {
        self.edge()?;
        if let Some(reference) = self.memo.get(&(source, scope)) {
            return Ok(*reference);
        }
        let data = self
            .checked
            .type_store
            .get(source)
            .ok_or(ProjectionError::MissingType(source))?;
        let declaration = match data {
            Type::Nominal(data) => self
                .identities
                .types
                .get(&source)
                .or_else(|| self.identities.type_names.get(&data.name)),
            Type::Enum(data) => self
                .identities
                .types
                .get(&source)
                .or_else(|| self.identities.type_names.get(&data.name)),
            Type::Named(data)
                if !self.scopes[scope].type_parameters.contains_key(&source)
                    && data.source_parameter.is_none()
                    && self.checked.type_store.parameter_identity(source).is_none()
                    && !self.scopes[scope].binders.contains_key(&data.name) =>
            {
                self.identities.type_names.get(&data.name)
            }
            _ => None,
        }
        .cloned();
        let reference = if let Some(declaration) = declaration {
            self.declaration_ref(Some(source), declaration)?
        } else {
            let target = self.reserve_type()?;
            self.work.push(Work::Type {
                source,
                scope,
                target,
            });
            target
        };
        self.memo.insert((source, scope), reference);
        Ok(reference)
    }

    pub(super) fn declaration_ref(
        &mut self,
        source: Option<TypeId>,
        declaration: TypeDeclaration,
    ) -> Result<TypeInfoRef, ProjectionError> {
        if let Some(reference) = self.declarations.get(&declaration.identity) {
            return Ok(*reference);
        }
        let target = self.reserve_type()?;
        self.declarations
            .insert(declaration.identity.clone(), target);
        let scope = self.scope(
            GenericOwner::Declaration(declaration.identity.clone()),
            &declaration.parameters,
        )?;
        if let Some(source) = declaration.checked_type.or(source)
            && matches!(
                self.checked.type_store.get(source),
                Some(Type::Nominal(_) | Type::Enum(_))
            )
        {
            self.memo.insert((source, scope), target);
        }
        self.work.push(Work::Declaration {
            source: declaration.checked_type.or(source),
            declaration,
            scope,
            target,
        });
        Ok(target)
    }

    pub(super) fn standard_ref(
        &mut self,
        source: etas_std::StdType,
        scope: usize,
        module: &[String],
    ) -> Result<TypeInfoRef, ProjectionError> {
        self.edge()?;
        if let etas_std::StdType::Named(name) = &source {
            let declaration = self.standard_declaration(name, module)?;
            return self.declaration_ref(None, declaration);
        }
        let target = self.reserve_type()?;
        self.work.push(Work::Standard {
            source,
            scope,
            module: module.to_vec(),
            target,
        });
        Ok(target)
    }

    pub(super) fn row_ref(
        &mut self,
        source: EffectRowRef,
        scope: usize,
    ) -> Result<EffectRowInfoRef, ProjectionError> {
        self.edge()?;
        self.node()?;
        let target = EffectRowInfoRef(self.rows.len() as u32);
        self.rows.push(None);
        self.work.push(Work::Row {
            source,
            scope,
            target,
        });
        Ok(target)
    }

    pub fn finish(self) -> Result<DescriptorGraph, ProjectionError> {
        self.finish_native().map(|projection| projection.graph)
    }

    pub fn finish_native(mut self) -> Result<NativeDescriptorProjection, ProjectionError> {
        self.materialize_pending()?;
        let mut type_origins = self
            .memo
            .iter()
            .map(|((local, scope), descriptor)| {
                let scope = self.scopes.get(*scope).ok_or_else(|| {
                    ProjectionError::Invalid("native type origin has no generic scope".into())
                })?;
                Ok(NativeTypeOrigin {
                    local: *local,
                    scope: scope.owner.clone(),
                    descriptor: *descriptor,
                })
            })
            .collect::<Result<Vec<_>, ProjectionError>>()?;
        type_origins.sort_by(|a, b| (&a.scope, a.local).cmp(&(&b.scope, b.local)));
        let input = DescriptorGraphInput {
            types: self
                .types
                .into_iter()
                .collect::<Option<Vec<_>>>()
                .ok_or_else(|| {
                    ProjectionError::Invalid("descriptor type was not materialized".into())
                })?,
            rows: self
                .rows
                .into_iter()
                .collect::<Option<Vec<_>>>()
                .ok_or_else(|| {
                    ProjectionError::Invalid("descriptor row was not materialized".into())
                })?,
            binders: self.binders,
            traces: self
                .traces
                .into_iter()
                .collect::<Option<Vec<_>>>()
                .ok_or_else(|| {
                    ProjectionError::Invalid("descriptor trace was not materialized".into())
                })?,
        };
        Ok(NativeDescriptorProjection {
            graph: DescriptorGraph::new_with_merged_binders(input, self.limits)?,
            type_origins,
        })
    }

    pub(super) fn materialize_pending(&mut self) -> Result<(), ProjectionError> {
        while let Some(work) = self.work.pop() {
            match work {
                Work::Type {
                    source,
                    scope,
                    target,
                } => {
                    self.types[target.0 as usize] = Some(self.project_type(source, scope)?);
                }
                Work::Declaration {
                    source,
                    declaration,
                    scope,
                    target,
                } => {
                    self.types[target.0 as usize] =
                        Some(self.project_declaration(source, declaration, scope)?);
                }
                Work::Standard {
                    source,
                    scope,
                    module,
                    target,
                } => {
                    self.types[target.0 as usize] =
                        Some(self.project_standard(source, scope, &module)?);
                }
                Work::Row {
                    source,
                    scope,
                    target,
                } => {
                    self.rows[target.0 as usize] = Some(self.project_row(source, scope)?);
                }
                Work::Bounds {
                    declaration,
                    scope,
                    target,
                } => {
                    self.binders[target.0 as usize].bounds =
                        self.project_bounds(declaration.bounds, scope)?;
                }
            }
        }
        Ok(())
    }

    pub(super) fn reserve_type(&mut self) -> Result<TypeInfoRef, ProjectionError> {
        self.node()?;
        let target = TypeInfoRef(self.types.len() as u32);
        self.types.push(None);
        Ok(target)
    }
    pub(super) fn node(&self) -> Result<(), ProjectionError> {
        self.ensure_nodes(1)
    }

    pub(crate) fn projection_error(
        &self,
        callable: &etas_code::CallableId,
        stage: &str,
        source: ProjectionError,
    ) -> ProjectionError {
        if matches!(source, ProjectionError::CallableContext { .. }) {
            return source;
        }
        ProjectionError::CallableContext {
            callable: callable.clone(),
            stage: format!(
                "{stage}: types={}, rows={}, binders={}, traces={}, shared={}, imported_scopes={}",
                self.types.len(),
                self.rows.len(),
                self.binders.len(),
                self.traces.len(),
                self.shared_traces.len(),
                self.imported_handler_scopes.len(),
            ),
            source: Box::new(source),
        }
    }
    pub(super) fn ensure_nodes(&self, additional: usize) -> Result<(), ProjectionError> {
        let count = self
            .types
            .len()
            .saturating_add(self.rows.len())
            .saturating_add(self.binders.len());
        let count = count.saturating_add(self.traces.len());
        if additional
            > self
                .limits
                .max_nodes
                .min(u32::MAX as usize)
                .saturating_sub(count)
        {
            return Err(ProjectionError::Limit {
                resource: "nodes",
                limit: self.limits.max_nodes,
            });
        }
        Ok(())
    }
    pub(super) fn ensure_edges(&self, additional: usize) -> Result<(), ProjectionError> {
        if additional > self.limits.max_edges.saturating_sub(self.edges) {
            return Err(ProjectionError::Limit {
                resource: "edges",
                limit: self.limits.max_edges,
            });
        }
        Ok(())
    }
    pub(super) fn ensure_row(&self, row: &EffectRowRef) -> Result<(), ProjectionError> {
        let edges = row
            .effects
            .iter()
            .fold(usize::from(row.tail.is_some()), |count, effect| {
                count.saturating_add(effect.args.len()).saturating_add(1)
            });
        self.ensure_edges(edges)
    }
    pub(super) fn edge(&mut self) -> Result<(), ProjectionError> {
        self.edges = self.edges.saturating_add(1);
        if self.edges > self.limits.max_edges {
            return Err(ProjectionError::Limit {
                resource: "edges",
                limit: self.limits.max_edges,
            });
        }
        Ok(())
    }
    pub(super) fn text(&mut self, value: &str) -> Result<(), ProjectionError> {
        self.text_bytes = self.text_bytes.saturating_add(value.len());
        if self.text_bytes > self.limits.max_text_bytes {
            return Err(ProjectionError::Limit {
                resource: "text bytes",
                limit: self.limits.max_text_bytes,
            });
        }
        Ok(())
    }
}
