//! Describes checked storage representations. This query does not grant a
//! caller access to private constructors or protected provenance.
use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    sync::Arc,
};

use super::instantiation::NativeGenericArgument;
use etas_code::{
    CodeFingerprint,
    descriptor::{
        DescriptorFingerprintBudget, DescriptorGraph, DescriptorLimits, GenericOwner, TypeInfoRef,
    },
};
use etas_hir::{HirFlowBody, HirItem};
use etas_std::StdExecutionRole;
use etas_types::{
    TypeId, TypeInterner, TypeStore, TypeSubstitutionEngine,
    storage_layout::{StorageIdentities, StorageIdentity, StorageLayout, StorageLayoutError},
};

use crate::{
    CheckedProgramData,
    code::{
        descriptor::{DefinitionDescriptorProjector, DescriptorInput, ProjectionError},
        identity::{DefinitionIdentityIndex, DefinitionOrigins, standard_package_key},
    },
};

pub struct StorageLayoutDescription {
    /// Includes closed logical-view types materialized while deriving adapters.
    pub types: Arc<TypeStore>,
    pub layout: StorageLayout,
}

#[derive(Debug)]
pub enum StorageLayoutDescriptionError {
    Projection(ProjectionError),
    Layout(StorageLayoutError),
}

impl std::fmt::Display for StorageLayoutDescriptionError {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Projection(error) => error.fmt(out),
            Self::Layout(error) => error.fmt(out),
        }
    }
}
impl std::error::Error for StorageLayoutDescriptionError {}

impl CheckedProgramData {
    /// Lower the exact types reached by the storage execution roles after native
    /// generic instantiation has prepared their logical-view and adapter types.
    pub fn lower_storage_layouts(
        &self,
        limits: DescriptorLimits,
    ) -> Result<BTreeMap<TypeId, Result<StorageLayout, String>>, StorageLayoutDescriptionError>
    {
        let names = HashMap::new();
        let mut resolved = TypeSubstitutionEngine::existing(&self.type_store, &names);
        let roots: BTreeSet<_> = self
            .native_instantiations
            .instances()
            .iter()
            .filter_map(|instance| {
                let HirItem::Flow(flow) = self.items.get(instance.owner)? else {
                    return None;
                };
                if !matches!(
                    flow.body,
                    HirFlowBody::Runtime {
                        role: StdExecutionRole::CaptureStorage
                            | StdExecutionRole::RestoreStorage
                            | StdExecutionRole::StorageSchema,
                        ..
                    }
                ) {
                    return None;
                }
                let [NativeGenericArgument::Type(ty)] = instance.arguments.as_slice() else {
                    unreachable!("checked storage role has one generic type operand");
                };
                resolved.validate_closed_argument(*ty).ok().map(|()| *ty)
            })
            .collect();
        if roots.is_empty() {
            return Ok(BTreeMap::new());
        }
        let mut identities = CheckedIdentities::new(self, limits)
            .map_err(StorageLayoutDescriptionError::Projection)?;
        let mut interner = TypeInterner::from_store(self.type_store.as_ref().clone());
        Ok(roots
            .into_iter()
            .map(|ty| {
                // Each schema has the same fingerprint budget as a single query.
                // The declaration index can be reused across schemas.
                identities.arguments.clear();
                identities.identities.clear();
                identities.budget = DescriptorFingerprintBudget::new(limits.max_edges);
                let layout = StorageLayout::derive(
                    &mut interner,
                    &self.types,
                    ty,
                    &mut identities,
                    limits.max_nodes,
                )
                .map_err(|error| error.to_string());
                (ty, layout)
            })
            .collect())
    }

    pub fn describe_storage_layout(
        &self,
        ty: TypeId,
        limits: DescriptorLimits,
    ) -> Result<StorageLayoutDescription, StorageLayoutDescriptionError> {
        let mut identities = CheckedIdentities::new(self, limits)
            .map_err(StorageLayoutDescriptionError::Projection)?;
        let mut interner = TypeInterner::from_store(self.type_store.as_ref().clone());
        let layout = StorageLayout::derive(
            &mut interner,
            &self.types,
            ty,
            &mut identities,
            limits.max_nodes,
        )
        .map_err(StorageLayoutDescriptionError::Layout)?;
        Ok(StorageLayoutDescription {
            types: Arc::new(interner.into_store()),
            layout,
        })
    }
}

struct CheckedIdentities<'a> {
    program: &'a CheckedProgramData,
    index: DefinitionIdentityIndex,
    callable_origins: Option<DefinitionOrigins>,
    limits: DescriptorLimits,
    arguments: HashMap<TypeId, CodeFingerprint>,
    identities: HashMap<TypeId, StorageIdentity>,
    budget: DescriptorFingerprintBudget,
}

impl<'a> CheckedIdentities<'a> {
    fn new(
        program: &'a CheckedProgramData,
        limits: DescriptorLimits,
    ) -> Result<Self, ProjectionError> {
        let origins = DefinitionOrigins {
            source_modules: DefinitionOrigins::checked_source_modules(program)?,
            standard_package: standard_package_key(&program.std_registry)?,
            external_definitions: DefinitionOrigins::checked_external_definitions(program)?,
        }
        .canonicalized_for_checked(program)?;
        let index = DefinitionIdentityIndex::declarations(program.into(), &origins)?;
        Ok(Self {
            program,
            index,
            callable_origins: Some(origins),
            limits,
            arguments: HashMap::new(),
            identities: HashMap::new(),
            budget: DescriptorFingerprintBudget::new(limits.max_edges),
        })
    }

    fn project_arguments(
        &self,
        store: &TypeStore,
        owner: &etas_code::DefinitionKey,
        types: &[TypeId],
    ) -> Result<(DescriptorGraph, Vec<TypeInfoRef>), ProjectionError> {
        let mut input = DescriptorInput::from(self.program);
        input.type_store = store;
        let mut projection =
            DefinitionDescriptorProjector::from_input(input, &self.index, self.limits);
        let roots =
            projection.project_closed_types(GenericOwner::Declaration(owner.clone()), types)?;
        Ok((projection.finish()?, roots))
    }
}

impl StorageIdentities for CheckedIdentities<'_> {
    fn identity(&mut self, store: &TypeStore, ty: TypeId) -> Result<StorageIdentity, String> {
        if let Some(identity) = self.identities.get(&ty) {
            return Ok(identity.clone());
        }
        let (declaration, arguments) = self
            .index
            .method_subject(store, ty)
            .map_err(|error| error.to_string())?;
        let declaration = declaration.identity.clone();
        let missing = arguments
            .iter()
            .copied()
            .filter(|argument| !self.arguments.contains_key(argument))
            .collect::<Vec<_>>();
        if !missing.is_empty() {
            let projected = self.project_arguments(store, &declaration, &missing);
            let (graph, roots) = match projected {
                // A closed type can still name an agent method via AgentContext.
                Err(ProjectionError::MissingCallable(_)) if self.callable_origins.is_some() => {
                    let origins = self.callable_origins.take().unwrap();
                    self.index
                        .bind_callable_identities(self.program.into(), &origins, self.limits)
                        .map_err(|error| error.to_string())?;
                    self.project_arguments(store, &declaration, &missing)
                }
                result => result,
            }
            .map_err(|error| error.to_string())?;
            for (argument, root) in missing.into_iter().zip(roots) {
                let fingerprint = graph
                    .reference_type_fingerprint(root, &mut self.budget)
                    .map_err(|error| error.to_string())?;
                self.arguments.insert(argument, fingerprint);
            }
        }
        let identity = StorageIdentity {
            declaration,
            arguments: arguments
                .into_iter()
                .map(|argument| self.arguments[&argument])
                .collect(),
        };
        self.identities.insert(ty, identity.clone());
        Ok(identity)
    }
}
