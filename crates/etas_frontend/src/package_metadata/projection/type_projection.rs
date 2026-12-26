use super::*;
use std::collections::BTreeSet;

#[cfg(test)]
mod tests;

pub(super) fn metadata_type(
    ty: TypeId,
    store: &TypeStore,
    spec_path: &SpecPathResolver<'_>,
    identities: Option<&crate::code::identity::DefinitionIdentityIndex>,
) -> Result<MetadataType, PackageMetadataError> {
    TypeProjection::new(store, spec_path, identities).ty(ty)
}

pub(super) fn metadata_effect_row_ref(
    row: &EffectRowRef,
    store: &TypeStore,
    spec_path: &SpecPathResolver<'_>,
    identities: Option<&crate::code::identity::DefinitionIdentityIndex>,
) -> Result<MetadataEffectRow, PackageMetadataError> {
    TypeProjection::new(store, spec_path, identities).row(row)
}

pub(super) fn metadata_effect_arg(
    arg: &EffectArgRef,
    store: &TypeStore,
    spec_path: &SpecPathResolver<'_>,
    identities: Option<&crate::code::identity::DefinitionIdentityIndex>,
) -> Result<MetadataEffectArg, PackageMetadataError> {
    TypeProjection::new(store, spec_path, identities).arg(arg)
}

type SpecPathResolver<'a> =
    dyn Fn(&etas_types::CheckedSpecRef) -> Result<Vec<String>, PackageMetadataError> + 'a;

/// Nominal recursion is encoded through canonical references, not repeated
/// representations. Structural cycles still require a nominal boundary.
struct TypeProjection<'a> {
    store: &'a TypeStore,
    spec_path: &'a SpecPathResolver<'a>,
    identities: Option<&'a crate::code::identity::DefinitionIdentityIndex>,
    nominals: BTreeSet<TypeId>,
    structural: BTreeSet<(TypeId, Option<TypeId>)>,
    anchor: Option<TypeId>,
    depth: usize,
    nodes: usize,
}

impl<'a> TypeProjection<'a> {
    fn new(
        store: &'a TypeStore,
        spec_path: &'a SpecPathResolver<'a>,
        identities: Option<&'a crate::code::identity::DefinitionIdentityIndex>,
    ) -> Self {
        Self {
            store,
            spec_path,
            identities,
            nominals: BTreeSet::new(),
            structural: BTreeSet::new(),
            anchor: None,
            depth: 0,
            nodes: 0,
        }
    }

    fn ty(&mut self, ty: TypeId) -> Result<MetadataType, PackageMetadataError> {
        let store = self.store;
        let Some(ty_value) = store.get(ty) else {
            return Err(PackageMetadataError::UnsupportedType {
                ty,
                reason: "type id is missing from type store".to_owned(),
            });
        };
        self.nodes += 1;
        if self.nodes > etas_package_metadata::MAX_METADATA_GRAPH_NODES
            || self.depth > etas_package_metadata::MAX_METADATA_GRAPH_DEPTH
        {
            return Err(PackageMetadataError::UnsupportedType {
                ty,
                reason: "package type projection exceeds the metadata graph budget".into(),
            });
        }
        let parameter = self
            .identities
            .and_then(|index| index.implementation_parameter(ty))
            .cloned()
            .or_else(|| {
                self.store.parameter_identity(ty).and_then(|identity| {
                    matches!(
                        identity.owner(),
                        etas_code::descriptor::GenericOwner::Implementation(_)
                    )
                    .then(|| etas_package_metadata::GenericTypeParameter {
                        owner: identity.owner().clone(),
                        position: identity.index(),
                    })
                })
            });
        if let Some(parameter) = parameter {
            return Ok(MetadataType {
                kind: MetadataTypeKind::Parameter,
                parameter: Some(parameter),
                ..Default::default()
            });
        }
        let parent = self.anchor;
        let key = (ty, parent);
        if let Type::Nominal(nominal) = ty_value {
            if !self.nominals.insert(ty) {
                return Ok(MetadataType {
                    kind: MetadataTypeKind::Named,
                    path: nominal.name.split('.').map(str::to_owned).collect(),
                    ..Default::default()
                });
            }
            self.anchor = Some(ty);
        } else if !self.structural.insert(key) {
            return Err(PackageMetadataError::UnsupportedType {
                ty,
                reason: "recursive structural type has no nominal identity boundary".into(),
            });
        }
        self.depth += 1;
        let mut metadata = MetadataType::default();
        match ty_value {
            Type::Existential { bounds } => {
                self.existential_type(bounds, &mut metadata)?;
            }
            Type::Primitive(primitive) => {
                metadata.kind = MetadataTypeKind::Primitive;
                metadata.name = primitive_name(*primitive).to_owned();
            }
            Type::IntegerLiteral { text } => {
                metadata.kind = MetadataTypeKind::Primitive;
                metadata.name = text.clone();
            }
            Type::Var(var) => {
                metadata.kind = MetadataTypeKind::Var;
                metadata.name = format!("T{}", var.0);
            }
            Type::Array(element) => {
                self.unary_type(MetadataTypeKind::Array, *element, &mut metadata)?
            }
            Type::List(element) => {
                self.unary_type(MetadataTypeKind::List, *element, &mut metadata)?
            }
            Type::Map { key, value } => {
                self.children_type(MetadataTypeKind::Map, &[*key, *value], &mut metadata)?;
            }
            Type::Set(element) => {
                self.unary_type(MetadataTypeKind::Set, *element, &mut metadata)?
            }
            Type::Range { index } => {
                self.unary_type(MetadataTypeKind::Range, *index, &mut metadata)?
            }
            Type::Slice(element) => {
                self.unary_type(MetadataTypeKind::Slice, *element, &mut metadata)?
            }
            Type::Option(inner) => {
                self.unary_type(MetadataTypeKind::Option, *inner, &mut metadata)?
            }
            Type::Result { ok, err } => {
                self.children_type(MetadataTypeKind::Result, &[*ok, *err], &mut metadata)?;
            }
            Type::Tuple(elements) => {
                self.children_type(MetadataTypeKind::Tuple, elements, &mut metadata)?;
            }
            Type::Function(flow) => {
                self.function_type(flow, &mut metadata)?;
            }
            Type::Handler(handler) => {
                self.handler_type(handler, &mut metadata)?;
            }
            Type::Enum(enum_ref) => {
                metadata.kind = MetadataTypeKind::Named;
                metadata.path = enum_ref.name.split('.').map(str::to_owned).collect();
            }
            Type::Named(named) => {
                metadata.kind = MetadataTypeKind::Named;
                metadata.path = named.name.split('.').map(str::to_owned).collect();
            }
            Type::Nominal(nominal) => {
                metadata.kind = MetadataTypeKind::Nominal;
                metadata.path = nominal.name.split('.').map(str::to_owned).collect();
                if let Some(representation) = nominal.representation {
                    self.children_type(
                        MetadataTypeKind::Nominal,
                        &[representation],
                        &mut metadata,
                    )?;
                }
            }
            Type::Applied { constructor, args } => {
                metadata.kind = MetadataTypeKind::Applied;
                metadata.path = applied_type_constructor_path(*constructor, store)?;
                self.children_type(MetadataTypeKind::Applied, args, &mut metadata)?;
            }
            Type::Trust { wrapper, inner } => {
                self.unary_type(trust_wrapper_kind(*wrapper), *inner, &mut metadata)?;
            }
            Type::Prompt => metadata.kind = MetadataTypeKind::Prompt,
            Type::PromptPart => metadata.kind = MetadataTypeKind::PromptPart,
            Type::Message(inner) => {
                self.unary_type(MetadataTypeKind::Message, *inner, &mut metadata)?
            }
            Type::MemorySelection(inner) => {
                self.unary_type(MetadataTypeKind::MemorySelection, *inner, &mut metadata)?
            }
            Type::Store { key, value } => {
                self.children_type(MetadataTypeKind::Store, &[*key, *value], &mut metadata)?;
            }
            Type::MemoryRegion(schema) => {
                self.unary_type(MetadataTypeKind::MemoryRegion, *schema, &mut metadata)?
            }
            Type::ResourceHandle(handle) => {
                metadata.kind = MetadataTypeKind::ResourceHandle;
                match handle {
                    ResourceHandleType::MemoryRegion { schema } => {
                        metadata.name = "MemoryRegion".to_owned();
                        self.unary_type(MetadataTypeKind::ResourceHandle, *schema, &mut metadata)?;
                    }
                    ResourceHandleType::ExternalTool { signature } => {
                        metadata.name = "ExternalTool".to_owned();
                        self.unary_type(
                            MetadataTypeKind::ResourceHandle,
                            *signature,
                            &mut metadata,
                        )?;
                    }
                    ResourceHandleType::Other { name, args } => {
                        metadata.name = name.clone();
                        self.children_type(MetadataTypeKind::ResourceHandle, args, &mut metadata)?;
                    }
                }
            }
            Type::Record(record) => {
                self.record_type(record, &mut metadata)?;
            }
            Type::Task(task) => {
                self.unary_type(MetadataTypeKind::Task, task.output, &mut metadata)?;
                metadata.effects = Some(self.row(&task.effects)?);
            }
            Type::Schema(output) => {
                // The legacy inference ABI uses a builtin while checked std
                // source names the same generic declaration explicitly.
                metadata.path = etas_std::StdSourceRole::NativeSchema
                    .path()
                    .split('.')
                    .map(str::to_owned)
                    .collect();
                self.unary_type(MetadataTypeKind::Applied, *output, &mut metadata)?;
            }
            Type::SchedulerHandle => {
                metadata.kind = MetadataTypeKind::Named;
                metadata.path = vec!["std".into(), "task".into(), "Scheduler".into()];
            }
            Type::Continuation(continuation)
                if continuation.handled_answer.is_none()
                    && continuation.residual_effects.is_none() =>
            {
                metadata.kind = MetadataTypeKind::Applied;
                metadata.path = vec!["std".into(), "task".into(), "Continuation".into()];
                self.unary_type(
                    MetadataTypeKind::Applied,
                    continuation.action_output,
                    &mut metadata,
                )?;
            }
            Type::AgentContext(context) => {
                metadata.kind = MetadataTypeKind::AgentContext;
                metadata.agent_context = Some(match context {
                    etas_types::AgentContextRef::Source(symbol) => self
                        .identities
                        .and_then(|identities| identities.method(*symbol))
                        .cloned()
                        .ok_or_else(|| PackageMetadataError::UnsupportedType {
                            ty,
                            reason: "agent context has no canonical method identity".into(),
                        })?,
                    etas_types::AgentContextRef::Portable(method) => (**method).clone(),
                });
            }
            Type::Refined { .. } | Type::MemoryPlace(_) | Type::Continuation(_) => {
                return Err(PackageMetadataError::UnsupportedType {
                    ty,
                    reason: format!("{ty_value:?} has no published metadata schema yet"),
                });
            }
        }
        self.depth -= 1;
        self.anchor = parent;
        if matches!(ty_value, Type::Nominal(_)) {
            self.nominals.remove(&ty);
        } else {
            self.structural.remove(&key);
        }
        Ok(metadata)
    }

    fn unary_type(
        &mut self,
        kind: MetadataTypeKind,
        inner: TypeId,
        metadata: &mut MetadataType,
    ) -> Result<(), PackageMetadataError> {
        self.children_type(kind, &[inner], metadata)
    }

    // Keep recursive child construction out of the dispatcher's stack frame.
    // Debug builds otherwise retain all match-arm temporaries at every level,
    // exhausting the native stack before the metadata depth guard can run.
    fn children_type(
        &mut self,
        kind: MetadataTypeKind,
        children: &[TypeId],
        metadata: &mut MetadataType,
    ) -> Result<(), PackageMetadataError> {
        metadata.kind = kind;
        metadata.children = children
            .iter()
            .map(|child| self.ty(*child))
            .collect::<Result<_, _>>()?;
        Ok(())
    }

    fn existential_type(
        &mut self,
        bounds: &[etas_types::CheckedSpecBound],
        metadata: &mut MetadataType,
    ) -> Result<(), PackageMetadataError> {
        metadata.kind = MetadataTypeKind::Existential;
        for bound in bounds {
            metadata.bounds.push(MetadataSpecBound {
                spec: (self.spec_path)(&bound.spec)?,
                args: bound
                    .args
                    .iter()
                    .map(|arg| self.ty(*arg))
                    .collect::<Result<_, _>>()?,
            });
        }
        metadata
            .bounds
            .sort_by(|left, right| left.spec.cmp(&right.spec));
        Ok(())
    }

    fn function_type(
        &mut self,
        flow: &etas_types::FlowType,
        metadata: &mut MetadataType,
    ) -> Result<(), PackageMetadataError> {
        self.children_type(MetadataTypeKind::Function, &flow.input, metadata)?;
        metadata.children.push(self.ty(flow.output)?);
        metadata.effects = flow.effects.as_ref().map(|row| self.row(row)).transpose()?;
        Ok(())
    }

    fn handler_type(
        &mut self,
        handler: &etas_types::HandlerType,
        metadata: &mut MetadataType,
    ) -> Result<(), PackageMetadataError> {
        metadata.kind = MetadataTypeKind::Handler;
        metadata.effects = Some(self.row(&handler.handled)?);
        metadata.produced_effects = match &handler.produced {
            etas_types::HandlerProducedEffects::Infer => None,
            etas_types::HandlerProducedEffects::Explicit(row) => Some(self.row(row)?),
        };
        if let Some(result) = handler.result {
            self.unary_type(MetadataTypeKind::Handler, result, metadata)?;
        }
        Ok(())
    }

    fn record_type(
        &mut self,
        record: &etas_types::RecordType,
        metadata: &mut MetadataType,
    ) -> Result<(), PackageMetadataError> {
        metadata.kind = MetadataTypeKind::Record;
        metadata.fields = record
            .fields
            .iter()
            .map(|field| {
                Ok(MetadataTypeField {
                    name: field.name.clone(),
                    ty: self.ty(field.ty)?,
                })
            })
            .collect::<Result<_, PackageMetadataError>>()?;
        Ok(())
    }

    fn row(&mut self, row: &EffectRowRef) -> Result<MetadataEffectRow, PackageMetadataError> {
        Ok(MetadataEffectRow {
            effects: row
                .effects
                .iter()
                .map(|effect| self.effect(effect))
                .collect::<Result<Vec<_>, _>>()?,
            tail: row.tail.clone(),
        })
    }

    fn effect(&mut self, effect: &EffectRef) -> Result<MetadataEffectRef, PackageMetadataError> {
        Ok(MetadataEffectRef {
            path: effect.name.split('.').map(str::to_owned).collect(),
            args: effect
                .args
                .iter()
                .map(|arg| self.arg(arg))
                .collect::<Result<Vec<_>, _>>()?,
        })
    }

    fn arg(&mut self, arg: &EffectArgRef) -> Result<MetadataEffectArg, PackageMetadataError> {
        match arg {
            EffectArgRef::Type(ty) => Ok(MetadataEffectArg {
                kind: MetadataEffectArgKind::Type,
                ty: Some(self.ty(*ty)?),
                path: Vec::new(),
                value: String::new(),
            }),
            EffectArgRef::Wildcard => Ok(MetadataEffectArg {
                kind: MetadataEffectArgKind::Wildcard,
                ty: None,
                path: Vec::new(),
                value: String::new(),
            }),
            EffectArgRef::String(value) => Ok(MetadataEffectArg {
                kind: MetadataEffectArgKind::String,
                ty: None,
                path: Vec::new(),
                value: value.clone(),
            }),
            EffectArgRef::Int(value) => Ok(MetadataEffectArg {
                kind: MetadataEffectArgKind::Int,
                ty: None,
                path: Vec::new(),
                value: value.clone(),
            }),
            EffectArgRef::Path(path) => Ok(MetadataEffectArg {
                kind: MetadataEffectArgKind::Path,
                ty: None,
                path: path.clone(),
                value: String::new(),
            }),
        }
    }
}
