use std::{collections::HashMap, sync::Arc};

use etas_code::DefinitionKey;
use etas_types::{CheckedSpecRef, TypeId, TypeStore};
use etas_utils::PipelineExecutionControl;

use super::DefinitionCatalog;
use crate::code::descriptor::ProjectionError;

/// An internal checked-origin proof; it does not introduce lexical names.
#[derive(Clone, Default, etas_core::RetainedSize)]
pub(crate) struct ForeignTypeBindings {
    bindings: HashMap<TypeId, ForeignTypeBinding>,
    specs: HashMap<DefinitionKey, ForeignSpecBinding>,
    methods: HashMap<etas_code::MethodId, ForeignMethodBinding>,
    effects: HashMap<etas_effects::EffectTagId, ForeignEffectBinding>,
}

/// A link references a few immutable source declarations. Archive their exact
/// identities with the owning revision so replay uses the same proof lookup as
/// the compiler without reconstructing a reflection catalog.
#[derive(Default, serde::Serialize, serde::Deserialize, etas_core::RetainedSize)]
pub(crate) struct ForeignIdentities {
    types: HashMap<TypeId, DefinitionKey>,
    specs: HashMap<CheckedSpecRef, DefinitionKey>,
    effects: HashMap<etas_effects::EffectTagId, DefinitionKey>,
}

pub(crate) enum ForeignSlot<'a> {
    Type(TypeId),
    Spec(&'a CheckedSpecRef),
    Effect(etas_effects::EffectTagId),
    Method,
}

#[derive(etas_core::RetainedSize)]
enum SourceIdentities {
    Live(Arc<DefinitionCatalog>),
    Archived(ForeignIdentities),
    // Only constructed after validating every bound method and marker.
    Sealed(ForeignIdentities),
}

#[derive(etas_core::RetainedSize)]
pub(crate) struct ForeignOwner {
    pub(crate) program: Option<crate::CheckedProgram>,
    identities: SourceIdentities,
}

impl ForeignOwner {
    fn live(catalog: &Arc<DefinitionCatalog>) -> Arc<Self> {
        Arc::new(Self {
            program: Some(catalog.checked_program().clone()),
            identities: SourceIdentities::Live(catalog.clone()),
        })
    }

    pub(crate) fn restored(
        program: crate::CheckedProgram,
        identities: ForeignIdentities,
    ) -> Arc<Self> {
        Arc::new(Self {
            program: Some(program),
            identities: SourceIdentities::Archived(identities),
        })
    }

    fn type_identity(&self, ty: TypeId) -> Option<&DefinitionKey> {
        match &self.identities {
            SourceIdentities::Live(catalog) => catalog.native_type_declaration(ty),
            SourceIdentities::Archived(proofs) | SourceIdentities::Sealed(proofs) => {
                proofs.types.get(&ty)
            }
        }
    }
    fn spec_identity<'a>(&'a self, spec: &'a CheckedSpecRef) -> Option<&'a DefinitionKey> {
        match &self.identities {
            SourceIdentities::Live(catalog) => catalog.native_spec_identity(spec).ok(),
            SourceIdentities::Archived(proofs) | SourceIdentities::Sealed(proofs) => {
                proofs.specs.get(spec)
            }
        }
    }
    fn effect_identity(&self, effect: etas_effects::EffectTagId) -> Option<&DefinitionKey> {
        match &self.identities {
            SourceIdentities::Live(catalog) => catalog.native_effect_identity(effect).ok(),
            SourceIdentities::Archived(proofs) | SourceIdentities::Sealed(proofs) => {
                proofs.effects.get(&effect)
            }
        }
    }

    pub(crate) fn record(&self, slot: ForeignSlot<'_>, into: &mut ForeignIdentities) -> Option<()> {
        match slot {
            ForeignSlot::Type(ty) => {
                into.types.insert(ty, self.type_identity(ty)?.clone());
            }
            ForeignSlot::Spec(spec) => {
                into.specs
                    .insert(spec.clone(), self.spec_identity(spec)?.clone());
            }
            ForeignSlot::Effect(effect) => {
                into.effects
                    .insert(effect, self.effect_identity(effect)?.clone());
            }
            ForeignSlot::Method => {} // Its checked source item is stored directly on the binding.
        }
        Some(())
    }
}

#[derive(Clone, etas_core::RetainedSize)]
struct ForeignEffectBinding {
    identity: DefinitionKey,
    source: etas_effects::EffectTagId,
    owner: Arc<ForeignOwner>,
}

#[derive(Clone, etas_core::RetainedSize)]
struct ForeignTypeBinding {
    identity: DefinitionKey,
    source: TypeId,
    owner: Arc<ForeignOwner>,
}

#[derive(Clone, etas_core::RetainedSize)]
struct ForeignSpecBinding {
    // Populated only by the final, private compiler handoff after verifying
    // the checked source declaration. Serialized revisions verify anew.
    marker_evidence: Option<bool>,
    source: CheckedSpecRef,
    owner: Arc<ForeignOwner>,
}

#[derive(Clone, etas_core::RetainedSize)]
struct ForeignMethodBinding {
    item: etas_hir::HirItemId,
    owner: Arc<ForeignOwner>,
    declaration: etas_types::method::MethodSignatureFact,
}

impl std::fmt::Debug for ForeignTypeBindings {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("ForeignTypeBindings")
            .field("count", &self.bindings.len())
            .field("spec_count", &self.specs.len())
            .finish()
    }
}

impl ForeignTypeBindings {
    /// Keep the checked proof for exactly the slots this revision uses.
    /// Check marker signatures while the foreign revision is available.
    /// Method bodies subsequently use the linked owner's callable directory.
    /// Keep their verified item and declaration, without extending the
    /// unlinked revision's lifetime through the opposing SDK snapshot.
    pub(crate) fn freeze_for_fir(&mut self) -> Result<(), String> {
        if self.is_empty() {
            return Ok(());
        }
        etas_utils::compiler_memory::count("frontend.foreign_method_owners", self.methods.len());
        etas_utils::compiler_memory::count("frontend.foreign_spec_proofs", self.specs.len());
        let mut proofs = HashMap::<_, ForeignIdentities>::new();
        let mut record = |owner: &Arc<ForeignOwner>, slot: ForeignSlot<'_>| -> Result<(), String> {
            let identities = proofs.entry(Arc::as_ptr(owner)).or_default();
            owner
                .record(slot, identities)
                .ok_or_else(|| "missing checked foreign identity".to_string())
        };
        for b in self.bindings.values() {
            record(&b.owner, ForeignSlot::Type(b.source))?;
        }
        for b in self.effects.values() {
            record(&b.owner, ForeignSlot::Effect(b.source))?;
        }
        for b in self.specs.values() {
            record(&b.owner, ForeignSlot::Spec(&b.source))?;
        }
        for (identity, b) in &self.methods {
            let callable = etas_code::CallableId::method(identity.clone());
            let checked_item = match &b.owner.identities {
                SourceIdentities::Live(catalog) => catalog.item_owner(&callable),
                SourceIdentities::Archived(_) => match &b.owner.program {
                    Some(source) => DefinitionCatalog::for_execution(source)?.item_owner(&callable),
                    None => None,
                },
                SourceIdentities::Sealed(_) => Some(b.item),
            };
            if checked_item != Some(b.item)
                || !matches!(&b.declaration.target,
                etas_types::method::MethodTarget::External {identity: target} if target==identity)
            {
                return Err("foreign method owner differs from checked declaration".into());
            }
            record(&b.owner, ForeignSlot::Method)?;
        }
        for (identity, spec) in &mut self.specs {
            if spec.owner.spec_identity(&spec.source) != Some(identity) {
                return Err("mismatched checked foreign spec identity".into());
            }
            spec.marker_evidence = Some(Self::is_marker(spec));
        }
        let frozen: HashMap<_, _> = proofs
            .into_iter()
            .map(|(key, identities)| {
                (
                    key,
                    Arc::new(ForeignOwner {
                        program: None,
                        identities: SourceIdentities::Sealed(identities),
                    }),
                )
            })
            .collect();
        for owner in self
            .bindings
            .values_mut()
            .map(|b| &mut b.owner)
            .chain(self.effects.values_mut().map(|b| &mut b.owner))
            .chain(self.specs.values_mut().map(|b| &mut b.owner))
            .chain(self.methods.values_mut().map(|b| &mut b.owner))
        {
            *owner = frozen[&Arc::as_ptr(owner)].clone();
        }
        Ok(())
    }

    pub(crate) fn is_sealed(&self) -> bool {
        self.bindings
            .values()
            .map(|b| &b.owner)
            .chain(self.specs.values().map(|b| &b.owner))
            .chain(self.methods.values().map(|b| &b.owner))
            .chain(self.effects.values().map(|b| &b.owner))
            .all(|owner| matches!(owner.identities, SourceIdentities::Sealed(_)))
    }

    pub(crate) fn proof_count(&self) -> usize {
        self.bindings.len() + self.specs.len() + self.methods.len() + self.effects.len()
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.bindings.is_empty()
            && self.specs.is_empty()
            && self.methods.is_empty()
            && self.effects.is_empty()
    }

    pub(crate) fn relocate_checked(
        &self,
        declarations: &HashMap<TypeId, TypeId>,
        target: &TypeStore,
        control: &dyn PipelineExecutionControl,
    ) -> Result<Self, ProjectionError> {
        let mut result = Self {
            methods: self.methods.clone(),
            effects: self.effects.clone(),
            ..Self::default()
        };
        for (source, binding) in &self.bindings {
            control.checkpoint().map_err(|error| {
                ProjectionError::Syntax(etas_code::syntax::SyntaxOperationError::Interrupted(error))
            })?;
            let Some(target_id) = declarations.get(source).copied() else {
                continue;
            };
            let Some(target_identity) = target.nominal_identity(target_id) else {
                continue;
            };
            if target_identity != &binding.identity
                || binding.owner.type_identity(binding.source) != Some(&binding.identity)
            {
                return Err(ProjectionError::MissingIdentity(format!(
                    "foreign checked type {source:?}"
                )));
            }
            if result.bindings.insert(target_id, binding.clone()).is_some() {
                return Err(ProjectionError::Invalid(
                    "duplicate foreign type relocation".into(),
                ));
            }
        }
        for (identity, binding) in &self.specs {
            control.checkpoint().map_err(|error| {
                ProjectionError::Syntax(etas_code::syntax::SyntaxOperationError::Interrupted(error))
            })?;
            result.specs.insert(identity.clone(), binding.clone());
        }
        Ok(result)
    }

    pub(crate) fn contains(&self, ty: TypeId) -> bool {
        self.bindings.contains_key(&ty)
    }

    pub(crate) fn extend_checked(
        &self,
        catalog: &Arc<DefinitionCatalog>,
        identities: &HashMap<TypeId, DefinitionKey>,
        declarations: &HashMap<TypeId, TypeId>,
        target_definitions: &DefinitionCatalog,
        target: &TypeStore,
        control: &dyn PipelineExecutionControl,
    ) -> Result<Self, ProjectionError> {
        let mut result = Self {
            methods: self.methods.clone(),
            effects: self.effects.clone(),
            ..Self::default()
        };
        for (id, binding) in &self.bindings {
            control.checkpoint().map_err(|error| {
                ProjectionError::Syntax(etas_code::syntax::SyntaxOperationError::Interrupted(error))
            })?;
            result.bindings.insert(*id, binding.clone());
        }
        for (identity, binding) in &self.specs {
            control.checkpoint().map_err(|error| {
                ProjectionError::Syntax(etas_code::syntax::SyntaxOperationError::Interrupted(error))
            })?;
            result.specs.insert(identity.clone(), binding.clone());
        }
        let owner = ForeignOwner::live(catalog);
        for (source, identity) in identities {
            control.checkpoint().map_err(|error| {
                ProjectionError::Syntax(etas_code::syntax::SyntaxOperationError::Interrupted(error))
            })?;
            let Some(target_id) = declarations.get(source).copied() else {
                continue;
            };
            if catalog.native_type_declaration(*source) != Some(identity) {
                return Err(ProjectionError::MissingIdentity(format!(
                    "foreign checked declaration {source:?}"
                )));
            }
            // Declarations already present in the destination are represented
            // by its own checked index, not by a foreign binding.
            // Source std owns the canonical declaration even when its interner
            // retains the original bootstrap ABI reservation identity.
            if let Some(actual) = target_definitions.native_type_declaration(target_id) {
                if actual != identity {
                    return Err(ProjectionError::Invalid(format!(
                        "foreign type conflicts with checked target declaration: {identity:?} -> {actual:?}"
                    )));
                }
                continue;
            }
            match target.nominal_identity(target_id) {
                None => continue,
                Some(actual) if actual == identity => {}
                Some(actual) => {
                    return Err(ProjectionError::Invalid(format!(
                        "conflicting foreign type identities: source {source:?} {identity:?} -> target {target_id:?} {actual:?} {:?}",
                        target.get(target_id),
                    )));
                }
            }
            if let Some(existing) = result.bindings.get(&target_id) {
                if existing.identity != *identity {
                    return Err(ProjectionError::Invalid(format!(
                        "conflicting foreign type identities: source {source:?} {identity:?} -> target {target_id:?}, existing {:?}",
                        existing.identity,
                    )));
                }
                continue;
            }
            result.bindings.insert(
                target_id,
                ForeignTypeBinding {
                    identity: identity.clone(),
                    source: *source,
                    owner: owner.clone(),
                },
            );
        }
        Ok(result)
    }

    pub(crate) fn extend_methods_checked(
        &mut self,
        catalog: &Arc<DefinitionCatalog>,
        declarations: &[etas_types::method::MethodSignatureFact],
        control: &dyn PipelineExecutionControl,
    ) -> Result<(), ProjectionError> {
        let owner = ForeignOwner::live(catalog);
        for declaration in declarations {
            let etas_types::method::MethodTarget::External { identity } = &declaration.target
            else {
                return Err(ProjectionError::Invalid(
                    "foreign method has no canonical target".into(),
                ));
            };
            control.checkpoint().map_err(|error| {
                ProjectionError::Syntax(etas_code::syntax::SyntaxOperationError::Interrupted(error))
            })?;
            let callable = etas_code::CallableId::method(identity.clone());
            let item = catalog.item_owner(&callable).ok_or_else(|| {
                ProjectionError::MissingIdentity("foreign method has no checked source body".into())
            })?;
            if !matches!(
                catalog.checked_program().hir.items.get(item),
                Some(etas_hir::HirItem::Flow(_))
            ) {
                return Err(ProjectionError::Invalid(
                    "foreign method owner has no source flow".into(),
                ));
            }
            self.methods.insert(
                identity.clone(),
                ForeignMethodBinding {
                    item,
                    owner: owner.clone(),
                    declaration: declaration.clone(),
                },
            );
        }
        Ok(())
    }

    pub(crate) fn method(
        &self,
        identity: &etas_code::MethodId,
    ) -> Option<(
        &crate::CheckedProgram,
        etas_hir::HirItemId,
        &etas_types::method::MethodSignatureFact,
    )> {
        let binding = self.methods.get(identity)?;
        Some((
            binding.owner.program.as_ref()?,
            binding.item,
            &binding.declaration,
        ))
    }

    pub(crate) fn methods(&self) -> impl Iterator<Item = &etas_code::MethodId> {
        self.methods.keys()
    }

    pub(crate) fn extend_specs_checked(
        &mut self,
        catalog: &Arc<DefinitionCatalog>,
        mapping: &HashMap<CheckedSpecRef, CheckedSpecRef>,
        control: &dyn PipelineExecutionControl,
    ) -> Result<(), ProjectionError> {
        let owner = ForeignOwner::live(catalog);
        for (source, target) in mapping {
            control.checkpoint().map_err(|error| {
                ProjectionError::Syntax(etas_code::syntax::SyntaxOperationError::Interrupted(error))
            })?;
            let CheckedSpecRef::Canonical(identity) = target else {
                continue;
            };
            if identity.kind() != etas_code::DefinitionKind::Spec
                || catalog.native_spec_identity(source)? != identity
            {
                return Err(ProjectionError::Invalid(
                    "foreign spec has conflicting checked identity".into(),
                ));
            }
            if let CheckedSpecRef::Canonical(previous) = source {
                let origin = catalog
                    .checked_program()
                    .foreign_type_bindings
                    .specs
                    .get(previous)
                    .ok_or_else(|| {
                        ProjectionError::MissingIdentity("foreign spec origin proof".into())
                    })?;
                self.specs
                    .entry(identity.clone())
                    .or_insert_with(|| origin.clone());
            } else {
                self.specs
                    .entry(identity.clone())
                    .or_insert_with(|| ForeignSpecBinding {
                        marker_evidence: None,
                        source: source.clone(),
                        owner: owner.clone(),
                    });
            }
        }
        Ok(())
    }

    pub(crate) fn verifies_spec(&self, identity: &DefinitionKey) -> bool {
        self.specs
            .get(identity)
            .is_some_and(|binding| binding.owner.spec_identity(&binding.source) == Some(identity))
    }

    pub(crate) fn verifies_marker_spec(&self, identity: &DefinitionKey) -> bool {
        let Some(binding) = self.specs.get(identity) else {
            return false;
        };
        if binding.owner.spec_identity(&binding.source) != Some(identity) {
            return false;
        }
        Self::is_marker(binding)
    }

    fn is_marker(binding: &ForeignSpecBinding) -> bool {
        if let Some(verified) = binding.marker_evidence {
            return verified;
        }
        let Some(checked) = binding.owner.program.as_ref() else {
            return false;
        };
        match &binding.source {
            CheckedSpecRef::Source(symbol) => checked
                .types
                .spec_signatures
                .get(symbol)
                .is_some_and(|signature| {
                    signature.kind == etas_types::SpecKind::TypeSpec
                        && signature.callable.is_none()
                        && signature.methods.is_empty()
                }),
            CheckedSpecRef::External(spec) => {
                let Some(checked_signature) = checked.types.external_specs.signatures.get(spec)
                else {
                    return false;
                };
                if checked_signature.kind != etas_types::SpecKind::TypeSpec
                    || !checked_signature.methods.is_empty()
                {
                    return false;
                }
                let mut signatures = checked
                    .definition_environment
                    .environment()
                    .external_public_metadata
                    .iter()
                    .filter(|package| package.package.0 == spec.package)
                    .flat_map(|package| package.spec_signatures.iter())
                    .filter(|signature| signature.path == spec.path);
                matches!((signatures.next(), signatures.next()), (Some(signature), None)
                    if signature.kind == crate::ProjectExternalSpecKindInput::Type
                        && signature.callable.is_none() && signature.methods.is_empty())
            }
            CheckedSpecRef::Std(_) | CheckedSpecRef::Canonical(_) => false,
        }
    }

    pub(crate) fn bind_effect(
        &mut self,
        catalog: &Arc<DefinitionCatalog>,
        source: etas_effects::EffectTagId,
        target: etas_effects::EffectTagId,
    ) -> Result<(), ProjectionError> {
        let identity = catalog.native_effect_identity(source)?.clone();
        self.effects.insert(
            target,
            ForeignEffectBinding {
                identity,
                source,
                owner: ForeignOwner::live(catalog),
            },
        );
        Ok(())
    }

    /// Each binding carries both the projected identity and its source proof.
    pub(crate) fn effects(
        &self,
    ) -> impl Iterator<
        Item = (
            etas_effects::EffectTagId,
            &DefinitionKey,
            Option<&DefinitionKey>,
        ),
    > {
        self.effects
            .iter()
            .map(|(target, b)| (*target, &b.identity, b.owner.effect_identity(b.source)))
    }

    pub(crate) fn iter(
        &self,
    ) -> impl Iterator<Item = (TypeId, &DefinitionKey, Option<&DefinitionKey>)> {
        self.bindings
            .iter()
            .map(|(target, b)| (*target, &b.identity, b.owner.type_identity(b.source)))
    }
}

// Catalogs refer to earlier checked revisions. The archive records their node
// numbers so restored proofs keep their original owners on both sides of a link.
#[derive(serde::Serialize, serde::Deserialize)]
pub(crate) struct ForeignOrigins {
    types: Vec<(TypeId, DefinitionKey, TypeId, usize)>,
    specs: Vec<(DefinitionKey, CheckedSpecRef, usize)>,
    methods: Vec<(
        etas_code::MethodId,
        etas_types::method::MethodSignatureFact,
        etas_hir::HirItemId,
        usize,
    )>,
    effects: Vec<(
        etas_effects::EffectTagId,
        DefinitionKey,
        etas_effects::EffectTagId,
        usize,
    )>,
}

impl ForeignTypeBindings {
    pub(crate) fn origins(
        &self,
        mut owner: impl FnMut(&ForeignOwner, ForeignSlot<'_>) -> Option<usize>,
    ) -> Option<ForeignOrigins> {
        Some(ForeignOrigins {
            types: self
                .bindings
                .iter()
                .map(|(id, b)| {
                    Some((
                        *id,
                        b.identity.clone(),
                        b.source,
                        owner(&b.owner, ForeignSlot::Type(b.source))?,
                    ))
                })
                .collect::<Option<_>>()?,
            specs: self
                .specs
                .iter()
                .map(|(id, b)| {
                    Some((
                        id.clone(),
                        b.source.clone(),
                        owner(&b.owner, ForeignSlot::Spec(&b.source))?,
                    ))
                })
                .collect::<Option<_>>()?,
            methods: self
                .methods
                .iter()
                .map(|(id, b)| {
                    Some((
                        id.clone(),
                        b.declaration.clone(),
                        b.item,
                        owner(&b.owner, ForeignSlot::Method)?,
                    ))
                })
                .collect::<Option<_>>()?,
            effects: self
                .effects
                .iter()
                .map(|(id, b)| {
                    Some((
                        *id,
                        b.identity.clone(),
                        b.source,
                        owner(&b.owner, ForeignSlot::Effect(b.source))?,
                    ))
                })
                .collect::<Option<_>>()?,
        })
    }
}

impl ForeignOrigins {
    pub(crate) fn bind(
        self,
        mut owner: impl FnMut(usize) -> Option<Arc<ForeignOwner>>,
    ) -> Option<ForeignTypeBindings> {
        Some(ForeignTypeBindings {
            bindings: self
                .types
                .into_iter()
                .map(|(id, identity, source, node)| {
                    Some((
                        id,
                        ForeignTypeBinding {
                            identity,
                            source,
                            owner: owner(node)?,
                        },
                    ))
                })
                .collect::<Option<_>>()?,
            specs: self
                .specs
                .into_iter()
                .map(|(id, source, node)| {
                    Some((
                        id,
                        ForeignSpecBinding {
                            marker_evidence: None,
                            source,
                            owner: owner(node)?,
                        },
                    ))
                })
                .collect::<Option<_>>()?,
            methods: self
                .methods
                .into_iter()
                .map(|(id, declaration, item, node)| {
                    Some((
                        id,
                        ForeignMethodBinding {
                            declaration,
                            item,
                            owner: owner(node)?,
                        },
                    ))
                })
                .collect::<Option<_>>()?,
            effects: self
                .effects
                .into_iter()
                .map(|(id, identity, source, node)| {
                    Some((
                        id,
                        ForeignEffectBinding {
                            identity,
                            source,
                            owner: owner(node)?,
                        },
                    ))
                })
                .collect::<Option<_>>()?,
        })
    }
}
