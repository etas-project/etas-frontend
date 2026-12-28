use std::collections::HashMap;
#[path = "fact_edits.rs"]
mod fact_edits;
use fact_edits::FactTarget;

use crate::{
    CallableSignature, CallableSpecSatisfactionFact, CheckedIndexKind, CheckedSliceKind,
    EffectArgRef, EffectRef, EffectRowRef, ExternalCallableSpecSatisfactionFact,
    ExternalTraceSpecConformanceFact, ExternalTraceSpecConformanceTarget, FieldType,
    HandlerProducedEffects, ItemSignature, ResourceHandleFact, ResourceHandleType, SpecImplFact,
    SpecSignature, SymbolTypeFact, TraceSpecConformanceFact, TraceSpecConformanceTarget,
    TryExprTypeFact, Type, TypeConstructorId, TypeId, TypeInterner, TypeSpecSatisfactionFact,
    TypeStore,
};

// Delta IDs are a dense suffix of the frozen signatures. Reserve a nominal
// slot before descending through its representation. Substitutions and
// projections of arbitrary stores still have sparse, unrelated source IDs.
enum LocalId {
    Unvisited,
    Visiting,
    Reserved(TypeId),
    Complete(TypeId),
}

struct Delta<'a> {
    types: std::borrow::Cow<'a, [Type]>,
    nominal: &'a std::collections::BTreeMap<TypeId, etas_code::DefinitionKey>,
    parameters: &'a std::collections::BTreeMap<TypeId, crate::ty::CanonicalTypeParameterIdentity>,
    ids: Vec<LocalId>,
}

pub(super) fn remap_body_delta(
    output: std::borrow::Cow<'_, crate::BodyTypeOutput>,
    base: &crate::SignatureEnvironment,
    target: &mut TypeInterner,
) -> Result<crate::TypeFacts, String> {
    use std::borrow::Cow;
    if !base.accepts(&output) {
        return Err("body type delta belongs to a different signature type base".to_owned());
    }
    TypeStore::validate_local_parts(
        &base.types,
        &output.types,
        &output.nominal_identities,
        &output.parameter_identities,
    )
    .map_err(str::to_owned)?;
    let base_len = output.base_len;
    let count = output.types.len();
    let (types, nominal, parameters, mut facts) = match output {
        Cow::Borrowed(body) => (
            Cow::Borrowed(body.types.as_slice()),
            Cow::Borrowed(&body.nominal_identities),
            Cow::Borrowed(&body.parameter_identities),
            body.facts.clone(),
        ),
        Cow::Owned(body) => (
            Cow::Owned(body.types),
            Cow::Owned(body.nominal_identities),
            Cow::Owned(body.parameter_identities),
            body.facts,
        ),
    };
    let mut remapper = TypeIdRemapper {
        source: None,
        delta: Some(Delta {
            types,
            nominal: &nominal,
            parameters: &parameters,
            ids: (0..count).map(|_| LocalId::Unvisited).collect(),
        }),
        substitutions: None,
        target,
        ids: HashMap::new(),
        base_len,
        changes: 0,
        error: None,
    };
    // Preserve deterministic ID assignment, including declarations that
    // have no direct use in expression facts.
    for index in 0..count {
        remapper.ty(TypeId((base_len + index) as u32));
        if let Some(error) = remapper.error.take() {
            return Err(error);
        }
    }
    remap_facts(&mut facts, &mut remapper);
    if let Some(error) = remapper.error {
        return Err(error);
    }
    Ok(facts)
}

struct TypeIdRemapper<'a, 'b> {
    source: Option<&'a TypeStore>,
    delta: Option<Delta<'a>>,
    substitutions: Option<&'a crate::Substitution>,
    target: &'b mut TypeInterner,
    ids: HashMap<TypeId, TypeId>,
    base_len: usize,
    changes: usize,
    error: Option<String>,
}

impl<'a, 'b> TypeIdRemapper<'a, 'b> {
    fn new(source: &'a TypeStore, target: &'b mut TypeInterner) -> Self {
        Self {
            source: Some(source),
            delta: None,
            substitutions: None,
            target,
            ids: HashMap::new(),
            base_len: 0,
            changes: 0,
            error: None,
        }
    }

    fn ty(&mut self, ty: TypeId) -> TypeId {
        let result = self.map_id(ty);
        self.changes += usize::from(result != ty);
        result
    }

    fn map_id(&mut self, ty: TypeId) -> TypeId {
        if (ty.0 as usize) < self.base_len {
            return ty;
        }
        if let Some(delta) = &mut self.delta {
            match delta.ids.get_mut(ty.0 as usize - self.base_len) {
                Some(LocalId::Reserved(id) | LocalId::Complete(id)) => return *id,
                Some(slot @ LocalId::Unvisited) => *slot = LocalId::Visiting,
                Some(LocalId::Visiting) => {
                    self.error = Some("body type delta contains an unguarded type cycle".into());
                    return ty;
                }
                None => {
                    self.error = Some(format!("body type delta references missing type {}", ty.0));
                    return ty;
                }
            }
        } else if let Some(mapped) = self.ids.get(&ty).copied() {
            return mapped;
        }
        if let Some(substitutions) = self.substitutions {
            return match crate::substitute_type_params(
                self.target,
                ty,
                &HashMap::new(),
                substitutions,
            ) {
                Ok(mapped) => {
                    self.complete(ty, mapped);
                    mapped
                }
                Err(error) => {
                    self.error = Some(error.to_string());
                    ty
                }
            };
        }
        let (source_ty, identity, parameter) = if let Some(delta) = &mut self.delta {
            let index = ty.0 as usize - self.base_len;
            let source = match &mut delta.types {
                std::borrow::Cow::Borrowed(rows) => rows[index].clone(),
                std::borrow::Cow::Owned(rows) => std::mem::replace(
                    &mut rows[index],
                    Type::Primitive(crate::PrimitiveType::Unit),
                ),
            };
            (
                crate::ty::canonical_type(source),
                delta.nominal.get(&ty).cloned(),
                delta.parameters.get(&ty).cloned(),
            )
        } else {
            let Some(source) = self.source else {
                unreachable!()
            };
            let Some(data) = source.get(ty) else {
                self.error = Some(format!("body type delta references missing type {}", ty.0));
                return ty;
            };
            (
                data.clone(),
                source.nominal_identity(ty).cloned(),
                source.parameter_identity(ty).cloned(),
            )
        };
        if let Some(parameter) = parameter {
            let Type::Named(name) = source_ty else {
                self.error = Some("canonical parameter has invalid type".into());
                return ty;
            };
            return match self.target.intern_canonical_parameter(parameter, name.name) {
                Ok(mapped) => {
                    self.complete(ty, mapped);
                    mapped
                }
                Err(error) => {
                    self.error = Some(error.into());
                    ty
                }
            };
        }
        if let Type::Nominal(mut nominal) = source_ty {
            if let Some(identity) = identity {
                let representation = nominal.representation.take();
                let existing = self.target.canonical_nominal(&identity);
                let mapped = match existing {
                    Some(id) => id,
                    None => match self
                        .target
                        .intern_canonical_nominal(identity, Type::Nominal(nominal.clone()))
                    {
                        Ok(id) => id,
                        Err(error) => {
                            self.error = Some(error.to_owned());
                            return ty;
                        }
                    },
                };
                self.reserve(ty, mapped);
                nominal.representation =
                    representation.map(|representation| self.ty(representation));
                if existing.is_some() {
                    if self.target.store().get(mapped) != Some(&Type::Nominal(nominal)) {
                        self.error =
                            Some("canonical nominal identity has conflicting layouts".into());
                    }
                } else {
                    self.target.define_nominal(mapped, nominal.representation);
                }
                self.complete(ty, mapped);
                return mapped;
            }
            let existing = self
                .target
                .store()
                .iter()
                .find(|(id, data)| {
                    self.target.store().nominal_identity(*id).is_none()
                        && matches!(data, Type::Nominal(existing) if existing.name == nominal.name)
                })
                .map(|(id, _)| id);
            if let Some(id) = existing {
                self.complete(ty, id);
                return id;
            }
            let representation = nominal.representation.take();
            let mapped = self.target.intern(Type::Nominal(nominal));
            self.reserve(ty, mapped);
            let representation = representation.map(|representation| self.ty(representation));
            self.target.define_nominal(mapped, representation);
            self.complete(ty, mapped);
            return mapped;
        }
        let mapped_ty = self.type_data(source_ty);
        let mapped = if let Some(identity) = identity {
            match self.target.intern_canonical_nominal(identity, mapped_ty) {
                Ok(id) => id,
                Err(error) => {
                    self.error = Some(error.to_owned());
                    return ty;
                }
            }
        } else {
            self.target.intern(mapped_ty)
        };
        self.complete(ty, mapped);
        mapped
    }

    fn reserve(&mut self, ty: TypeId, mapped: TypeId) {
        if let Some(delta) = &mut self.delta {
            delta.ids[ty.0 as usize - self.base_len] = LocalId::Reserved(mapped);
        } else {
            self.ids.insert(ty, mapped);
        }
    }

    fn complete(&mut self, ty: TypeId, mapped: TypeId) {
        if let Some(delta) = &mut self.delta {
            delta.ids[ty.0 as usize - self.base_len] = LocalId::Complete(mapped);
        } else {
            self.ids.insert(ty, mapped);
        }
    }

    fn constructor(&mut self, constructor: TypeConstructorId) -> TypeConstructorId {
        TypeConstructorId(self.ty(TypeId(constructor.0)).0)
    }

    fn type_data(&mut self, ty: Type) -> Type {
        match ty {
            Type::Existential { mut bounds } => {
                for bound in &mut bounds {
                    for arg in &mut bound.args {
                        *arg = self.ty(*arg);
                    }
                }
                Type::Existential { bounds }
            }
            Type::Array(inner) => Type::Array(self.ty(inner)),
            Type::List(inner) => Type::List(self.ty(inner)),
            Type::Map { key, value } => Type::Map {
                key: self.ty(key),
                value: self.ty(value),
            },
            Type::Set(inner) => Type::Set(self.ty(inner)),
            Type::Range { index } => Type::Range {
                index: self.ty(index),
            },
            Type::Slice(inner) => Type::Slice(self.ty(inner)),
            Type::Option(inner) => Type::Option(self.ty(inner)),
            Type::Result { ok, err } => Type::Result {
                ok: self.ty(ok),
                err: self.ty(err),
            },
            Type::Record(record) => Type::Record(crate::RecordType {
                fields: record
                    .fields
                    .into_iter()
                    .map(|field| FieldType {
                        name: field.name,
                        ty: self.ty(field.ty),
                    })
                    .collect(),
            }),
            Type::Tuple(elements) => {
                Type::Tuple(elements.into_iter().map(|ty| self.ty(ty)).collect())
            }
            Type::Function(mut flow) => {
                flow.input = flow.input.into_iter().map(|ty| self.ty(ty)).collect();
                flow.output = self.ty(flow.output);
                flow.effects = flow.effects.map(|row| self.effect_row(row));
                Type::Function(flow)
            }
            Type::Handler(mut handler) => {
                handler.handled = self.effect_row(handler.handled);
                handler.produced = match handler.produced {
                    HandlerProducedEffects::Infer => HandlerProducedEffects::Infer,
                    HandlerProducedEffects::Explicit(row) => {
                        HandlerProducedEffects::Explicit(self.effect_row(row))
                    }
                };
                handler.result = handler.result.map(|ty| self.ty(ty));
                Type::Handler(handler)
            }
            Type::Task(mut task) => {
                task.output = self.ty(task.output);
                task.effects = self.effect_row(task.effects);
                Type::Task(task)
            }
            Type::Continuation(mut continuation) => {
                continuation.action_output = self.ty(continuation.action_output);
                continuation.handled_answer = continuation.handled_answer.map(|ty| self.ty(ty));
                continuation.residual_effects = continuation
                    .residual_effects
                    .map(|row| self.effect_row(row));
                Type::Continuation(continuation)
            }
            Type::Nominal(mut nominal) => {
                nominal.representation = nominal.representation.map(|ty| self.ty(ty));
                Type::Nominal(nominal)
            }
            Type::Applied { constructor, args } => Type::Applied {
                constructor: self.constructor(constructor),
                args: args.into_iter().map(|ty| self.ty(ty)).collect(),
            },
            Type::Refined { base, predicate } => Type::Refined {
                base: self.ty(base),
                predicate,
            },
            Type::Trust { wrapper, inner } => Type::Trust {
                wrapper,
                inner: self.ty(inner),
            },
            Type::Schema(inner) => Type::Schema(self.ty(inner)),
            Type::Message(inner) => Type::Message(self.ty(inner)),
            Type::MemorySelection(inner) => Type::MemorySelection(self.ty(inner)),
            Type::Store { key, value } => Type::Store {
                key: self.ty(key),
                value: self.ty(value),
            },
            Type::MemoryRegion(inner) => Type::MemoryRegion(self.ty(inner)),
            Type::ResourceHandle(ResourceHandleType::MemoryRegion { schema }) => {
                Type::ResourceHandle(ResourceHandleType::MemoryRegion {
                    schema: self.ty(schema),
                })
            }
            Type::ResourceHandle(ResourceHandleType::ExternalTool { signature }) => {
                Type::ResourceHandle(ResourceHandleType::ExternalTool {
                    signature: self.ty(signature),
                })
            }
            Type::ResourceHandle(ResourceHandleType::Other { name, args }) => {
                Type::ResourceHandle(ResourceHandleType::Other {
                    name,
                    args: args.into_iter().map(|ty| self.ty(ty)).collect(),
                })
            }
            // Body-local inference identities must not alias another body's pending proof.
            Type::Var(variable) => match u32::try_from(self.target.store().len()) {
                Ok(index) => Type::Var(crate::TypeVarId(index)),
                Err(_) => {
                    self.error = Some("merged type variable identity space is exhausted".into());
                    Type::Var(variable)
                }
            },
            Type::Primitive(_)
            | Type::IntegerLiteral { .. }
            | Type::Enum(_)
            | Type::Named(_)
            | Type::SchedulerHandle
            | Type::Prompt
            | Type::PromptPart
            | Type::MemoryPlace(_)
            | Type::AgentContext(_) => ty,
        }
    }

    fn callable(&mut self, signature: &mut CallableSignature) {
        for generic in &mut signature.generic_params {
            generic.subject = self.ty(generic.subject);
            for bound in &mut generic.bounds {
                for arg in &mut bound.args {
                    *arg = self.ty(*arg);
                }
            }
        }
        for param in &mut signature.params {
            *param = self.ty(*param);
        }
        signature.output = self.ty(signature.output);
        signature.effects = signature.effects.take().map(|row| self.effect_row(row));
        signature.requested_actions = signature
            .requested_actions
            .take()
            .map(|row| self.effect_row(row));
    }

    fn item_signature(&mut self, signature: &mut ItemSignature) {
        match signature {
            ItemSignature::Flow(signature) | ItemSignature::Tool(signature) => {
                self.callable(signature)
            }
            ItemSignature::Agent(signature) => self.agent(signature),
            ItemSignature::TopLevelLet(signature) => signature.ty = self.ty(signature.ty),
        }
    }

    fn symbol_fact(&mut self, fact: &mut SymbolTypeFact) {
        match fact {
            SymbolTypeFact::Param { ty }
            | SymbolTypeFact::Local { ty, .. }
            | SymbolTypeFact::Field { ty }
            | SymbolTypeFact::Value { ty }
            | SymbolTypeFact::TopLevelLet { ty, .. } => *ty = self.ty(*ty),
            SymbolTypeFact::TypeAlias { target, params } => {
                *target = self.ty(*target);
                for param in params {
                    param.subject = self.ty(param.subject);
                    for bound in &mut param.bounds {
                        for arg in &mut bound.args {
                            *arg = self.ty(*arg);
                        }
                    }
                }
            }
            SymbolTypeFact::Flow { signature } | SymbolTypeFact::Tool { signature } => {
                self.callable(signature)
            }
            SymbolTypeFact::Agent { signature } => self.agent(signature),
            SymbolTypeFact::Type { constructor } => *constructor = self.constructor(*constructor),
            SymbolTypeFact::NominalType {
                constructor,
                params: _,
                representation,
            } => {
                *constructor = self.constructor(*constructor);
                *representation = representation.map(|ty| self.ty(ty));
            }
            SymbolTypeFact::EffectAction { signature } => self.action_signature(signature),
            SymbolTypeFact::Effect { .. } | SymbolTypeFact::Spec { .. } | SymbolTypeFact::Error => {
            }
        }
    }

    fn agent(&mut self, signature: &mut crate::AgentSignature) {
        signature.component = self.ty(signature.component);
        signature.state = signature.state.map(|state| self.ty(state));
        signature.definition_type = signature.definition_type.map(|ty| self.ty(ty));
        if let Some(entry) = &mut signature.default_entry {
            let entry = std::sync::Arc::make_mut(entry);
            entry.callable_type = self.ty(entry.callable_type);
            self.callable(&mut entry.callable);
        }
    }

    fn resource_handle_fact(&mut self, fact: &mut ResourceHandleFact) {
        match fact {
            ResourceHandleFact::MemoryRegion { schema, .. } => {
                *schema = self.ty(*schema);
            }
        }
    }

    fn action_signature(&mut self, signature: &mut crate::EffectActionSignature) {
        signature.default_handler_effects = signature
            .default_handler_effects
            .take()
            .map(|row| self.effect_row(row));
        for generic in &mut signature.generic_params {
            generic.subject = self.ty(generic.subject);
            for bound in &mut generic.bounds {
                for arg in &mut bound.args {
                    *arg = self.ty(*arg);
                }
            }
        }
        for param in &mut signature.params {
            *param = self.ty(*param);
        }
        signature.output = self.ty(signature.output);
        for default in &mut signature.selector_defaults {
            if let Some(crate::EffectArgRef::Type(ty)) = default {
                *ty = self.ty(*ty);
            }
        }
    }

    fn spec_signature(&mut self, signature: &mut SpecSignature) {
        if let Some(callable) = &mut signature.callable {
            self.callable(callable);
        }
        for method in &mut signature.methods {
            if let Some(callable) = &mut method.signature {
                self.callable(callable);
            }
        }
    }

    fn spec_impl(&mut self, implementation: &mut SpecImplFact) {
        for parameter in &mut implementation.generic_params {
            self.generic_parameter(parameter);
        }
        implementation.self_type = self.ty(implementation.self_type);
        for arg in &mut implementation.args {
            *arg = self.ty(*arg);
        }
    }

    fn generic_parameter(&mut self, parameter: &mut crate::CallableGenericParam) {
        parameter.subject = self.ty(parameter.subject);
        for bound in &mut parameter.bounds {
            for ty in &mut bound.args {
                *ty = self.ty(*ty);
            }
        }
    }

    fn type_spec_satisfaction(&mut self, fact: &mut TypeSpecSatisfactionFact) {
        fact.self_type = self.ty(fact.self_type);
        for arg in &mut fact.args {
            *arg = self.ty(*arg);
        }
    }

    fn callable_spec_satisfaction(&mut self, fact: &mut CallableSpecSatisfactionFact) {
        fact.effect_bound = fact.effect_bound.take().map(|row| self.effect_row(row));
        for arg in &mut fact.args {
            *arg = self.ty(*arg);
        }
    }

    fn trace_spec_conformance(&mut self, fact: &mut TraceSpecConformanceFact) {
        if let TraceSpecConformanceTarget::Named { args, .. } = &mut fact.target {
            for arg in args {
                *arg = self.ty(*arg);
            }
        }
    }

    fn external_callable_spec_satisfaction(
        &mut self,
        fact: &mut ExternalCallableSpecSatisfactionFact,
    ) {
        for arg in &mut fact.args {
            *arg = self.ty(*arg);
        }
    }

    fn external_trace_spec_conformance(&mut self, fact: &mut ExternalTraceSpecConformanceFact) {
        if let ExternalTraceSpecConformanceTarget::Named { args, .. } = &mut fact.target {
            for arg in args {
                *arg = self.ty(*arg);
            }
        }
    }

    fn index_kind(&mut self, kind: &mut CheckedIndexKind) {
        match kind {
            CheckedIndexKind::Sequence {
                base,
                index,
                output,
            } => {
                *base = self.ty(*base);
                *index = self.ty(*index);
                *output = self.ty(*output);
            }
            CheckedIndexKind::MapLookup { key, value } => {
                *key = self.ty(*key);
                *value = self.ty(*value);
            }
        }
    }

    fn slice_kind(&mut self, kind: &mut CheckedSliceKind) {
        match kind {
            CheckedSliceKind::Sequence {
                base,
                start,
                end,
                output,
            } => {
                *base = self.ty(*base);
                *start = self.ty(*start);
                *end = self.ty(*end);
                *output = self.ty(*output);
            }
            CheckedSliceKind::Range {
                range,
                start,
                end,
                output,
            } => {
                *range = self.ty(*range);
                *start = self.ty(*start);
                *end = self.ty(*end);
                *output = self.ty(*output);
            }
        }
    }

    fn try_fact(&mut self, fact: &mut TryExprTypeFact) {
        fact.value_type = self.ty(fact.value_type);
        fact.result_type = self.ty(fact.result_type);
        fact.target_error = fact.target_error.map(|ty| self.ty(ty));
    }

    fn effect_row(&mut self, mut row: EffectRowRef) -> EffectRowRef {
        row.effects = row
            .effects
            .into_iter()
            .map(|effect| self.effect_ref(effect))
            .collect();
        row
    }

    fn effect_ref(&mut self, mut effect: EffectRef) -> EffectRef {
        effect.args = effect
            .args
            .into_iter()
            .map(|arg| self.effect_arg(arg))
            .collect();
        effect
    }

    fn effect_arg(&mut self, arg: EffectArgRef) -> EffectArgRef {
        match arg {
            EffectArgRef::Type(ty) => EffectArgRef::Type(self.ty(ty)),
            EffectArgRef::Wildcard
            | EffectArgRef::String(_)
            | EffectArgRef::Int(_)
            | EffectArgRef::Path(_) => arg,
        }
    }
}

pub(crate) fn substitute_facts(
    facts: &mut crate::TypeFacts,
    target: &mut TypeInterner,
    substitutions: &crate::Substitution,
) -> Result<(), String> {
    let mut remapper = TypeIdRemapper {
        source: None,
        delta: None,
        substitutions: Some(substitutions),
        target,
        ids: HashMap::new(),
        base_len: 0,
        changes: 0,
        error: None,
    };
    remap_facts(facts, &mut remapper);
    match remapper.error {
        Some(error) => Err(error),
        None => Ok(()),
    }
}

pub(super) fn substitute_captures(
    facts: &mut std::sync::Arc<crate::TypeFacts>,
    target: &mut TypeInterner,
    substitutions: &crate::Substitution,
) -> Result<(), String> {
    let mut remapper = TypeIdRemapper {
        source: None,
        delta: None,
        substitutions: Some(substitutions),
        target,
        ids: HashMap::new(),
        base_len: 0,
        changes: 0,
        error: None,
    };
    let mut patch = FactTarget::Checked(facts, Vec::new());
    visit_facts(&mut patch, &mut remapper);
    match remapper.error {
        Some(error) => Err(error),
        None => {
            patch.finish()(facts);
            Ok(())
        }
    }
}

pub(crate) fn project_signature_facts(
    facts: &mut crate::TypeFacts,
    source: &TypeStore,
    target: &mut TypeInterner,
    base_len: usize,
) -> Result<(), String> {
    let mut remapper = TypeIdRemapper::new(source, target);
    remapper.base_len = base_len;
    remap_facts(facts, &mut remapper);
    match remapper.error {
        Some(error) => Err(error),
        None => Ok(()),
    }
}

fn remap_facts(facts: &mut crate::TypeFacts, remapper: &mut TypeIdRemapper<'_, '_>) {
    visit_facts(&mut FactTarget::Owned(facts), remapper);
}

fn visit_facts(facts: &mut FactTarget<'_>, remapper: &mut TypeIdRemapper<'_, '_>) {
    macro_rules! rows {
        ($mode:ident $($field:ident).+, $apply:expr) => {
            facts.$mode(|f| &f.$($field).+, |f| &mut f.$($field).+, remapper, $apply)
        };
    }

    rows!(field methods, |table, remapper| {
        // Importing a body always needs indexes in the destination store.
        // A checked substitution keeps the original index until its first
        // changed declaration. From that row onward retain the mapped values
        // directly instead of building an additional replacement table.
        let mut methods = Vec::new();
        for (index, entry) in table.entries().enumerate() {
            let before = remapper.changes;
            let mut method = entry.clone();
            method.try_map_types(|ty| Ok::<_, std::convert::Infallible>(remapper.ty(ty)))
                .unwrap_or_else(|never| match never {});
            if methods.is_empty() {
                if remapper.substitutions.is_some() && before == remapper.changes {
                    continue;
                }
                methods.reserve(table.entries().size_hint().0);
                methods.extend(table.entries().take(index).cloned());
            }
            methods.push(method);
        }
        if !methods.is_empty() {
            *table = std::sync::Arc::new(table.with_remapped_types(remapper.target.store(), methods));
        }
    });
    rows!(map checked_method_calls, |fact, remapper| {
        fact.try_map_types(|ty| Ok::<_, std::convert::Infallible>(remapper.ty(ty)))
            .unwrap_or_else(|never| match never {});
    });
    rows!(map bound_method_values, |value, remapper| {
        value.method.try_map_types(|ty| Ok::<_, std::convert::Infallible>(remapper.ty(ty)))
            .unwrap_or_else(|never| match never {});
    });
    rows!(map existential_packs, |fact, remapper| {
        fact.try_map_types(|ty| Ok::<_, std::convert::Infallible>(remapper.ty(ty)))
            .unwrap_or_else(|never| match never {});
    });
    rows!(map external_type_aliases, |(_, target), remapper| {
        *target = remapper.ty(*target);
    });
    rows!(map external_type_declarations, |target, remapper| {
        *target = remapper.ty(*target);
    });
    rows!(map type_impl_methods, |method, remapper| {
        method.self_type = remapper.ty(method.self_type);
        crate::facts::methods::map_parameters(&mut method.owner_params, &mut |ty| {
            Ok::<_, std::convert::Infallible>(remapper.ty(ty))
        })
        .unwrap_or_else(|never| match never {});
    });
    rows!(keyed type_generics, |parameters, remapper| {
        for parameter in parameters {
            remapper.generic_parameter(parameter);
        }
    });
    rows!(keyed reflection_type_identities, |_, _| {});
    rows!(map std_intrinsic_calls, |method, remapper| {
        method.callable_type = remapper.ty(method.callable_type);
        remapper.callable(&mut method.signature);
    });
    rows!(map library_flow_calls, |fact, remapper| {
        fact.callable_type = remapper.ty(fact.callable_type);
        remapper.callable(&mut fact.signature);
    });
    rows!(map definition_operations, |fact, remapper| {
        fact.contract_type = remapper.ty(fact.contract_type);
    });
    rows!(map action_calls, |fact, remapper| {
        remapper.callable(&mut fact.signature);
    });
    rows!(map agent_methods, |method, remapper| {
        method.context_type = remapper.ty(method.context_type);
        method.component = remapper.ty(method.component);
        method.callable_type = remapper.ty(method.callable_type);
        remapper.callable(&mut method.callable);
    });
    rows!(map handler_actions, |fact, remapper| {
        fact.output = remapper.ty(fact.output);
        for ty in &mut fact.params {
            *ty = remapper.ty(*ty);
        }
        for arg in &mut fact.selectors {
            *arg = remapper.effect_arg(arg.clone());
        }
    });
    rows!(map continuation_bindings, |fact, remapper| {
        fact.action_output = remapper.ty(fact.action_output);
        fact.answer = fact.answer.map(|answer| remapper.ty(answer));
        fact.residual_effects = fact
            .residual_effects
            .take()
            .map(|row| remapper.effect_row(row));
    });
    rows!(map task_owners, |fact, remapper| {
        fact.output = remapper.ty(fact.output);
        fact.effects = remapper.effect_row(fact.effects.clone());
    });
    rows!(map deferred_handler_instantiations, |fact, remapper| {
        if let Some(overload) = &mut fact.overload {
            for ty in overload
                .params
                .iter_mut()
                .chain(std::iter::once(&mut overload.output))
            {
                *ty = remapper.ty(*ty);
            }
            for signature in &mut overload.candidates {
                for ty in signature
                    .params
                    .iter_mut()
                    .chain(std::iter::once(&mut signature.output))
                {
                    *ty = remapper.ty(*ty);
                }
            }
        }
        for parameter in &mut fact.parameters {
            parameter.candidate = remapper.ty(parameter.candidate);
            parameter.rigid = remapper.ty(parameter.rigid);
        }
    });
    rows!(map agent_inferences, |fact, remapper| {
        fact.output = remapper.ty(fact.output);
        fact.schema = remapper.ty(fact.schema);
    });
    rows!(map agent_controllers, |fact, remapper| {
        fact.context = remapper.ty(fact.context);
        remapper.callable(&mut fact.step.signature);
        remapper.callable(&mut fact.invoke.signature);
    });
    rows!(map reflections, |fact, remapper| {
        fact.descriptor_type = remapper.ty(fact.descriptor_type);
        if let Some(spec) = &mut fact.selected_spec {
            for arg in &mut spec.args {
                *arg = remapper.ty(*arg);
            }
        }
        match &mut fact.target {
            crate::CheckedReflectionTarget::Agent { component, .. }
            | crate::CheckedReflectionTarget::AgentDefaultEntry { component, .. }
            | crate::CheckedReflectionTarget::AgentValue { component, .. } => {
                *component = remapper.ty(*component)
            }
            crate::CheckedReflectionTarget::Callable { .. }
            | crate::CheckedReflectionTarget::ExternalCallable { .. } => {}
            crate::CheckedReflectionTarget::CallableValue { signature, .. } => {
                *signature = remapper.ty(*signature);
            }
        }
    });
    rows!(keyed agent_components, |_, _| {});
    rows!(map expr_types, |ty, remapper| {
        *ty = remapper.ty(*ty);
    });
    rows!(map expr_memory_places, |ty, remapper| {
        *ty = remapper.ty(*ty);
    });
    rows!(map stmt_types, |ty, remapper| {
        *ty = remapper.ty(*ty);
    });
    rows!(map pattern_types, |ty, remapper| {
        *ty = remapper.ty(*ty);
    });
    rows!(map type_refs, |ty, remapper| {
        *ty = remapper.ty(*ty);
    });
    rows!(map symbol_types, |fact, remapper| {
        remapper.symbol_fact(fact);
    });
    rows!(map action_signatures, |signature, remapper| {
        remapper.action_signature(signature);
    });
    rows!(map qualified_action_signatures, |signature, remapper| {
        remapper.action_signature(signature);
    });
    rows!(map generic_instantiations, |fact, remapper| {
        for (_, ty) in &mut fact.type_bindings {
            *ty = remapper.ty(*ty);
        }
        for (_, row) in &mut fact.effect_row_bindings {
            *row = remapper.effect_row(row.clone());
        }
        for obligation in &mut fact.deferred_effect_row_obligations {
            obligation.fixed = remapper.effect_row(obligation.fixed.clone());
            for equation in &mut obligation.concrete {
                equation.fixed = remapper.effect_row(equation.fixed.clone());
                equation.actual = remapper.effect_row(equation.actual.clone());
            }
        }
    });
    rows!(map body_type_dependencies, |roots, remapper| {
        *roots = roots.iter().map(|ty| remapper.ty(*ty)).collect();
    });
    rows!(field known_std_types, |std, remapper| {
    std.result_enum = std.result_enum.map(|ty| remapper.ty(ty));
    std.option_enum = std.option_enum.map(|ty| remapper.ty(ty));
    std.source_slice =
        std.source_slice.map(|ty| remapper.ty(ty));
    std.source_iterator = std
        .source_iterator
        .map(|ty| remapper.ty(ty));
    std.trust_wrappers =
        std::mem::take(&mut std.trust_wrappers)
            .into_iter()
            .map(|(ty, wrapper)| (remapper.ty(ty), wrapper))
            .collect();
    std.storage_resources =
        std::mem::take(&mut std.storage_resources)
            .into_iter()
            .map(|ty| remapper.ty(ty))
            .collect();
    std.directory_list_limit_error = std
        .directory_list_limit_error
        .map(|ty| remapper.ty(ty));
    std.file_read_limit_error = std
        .file_read_limit_error
        .map(|ty| remapper.ty(ty));
    std.filesystem_io_error = std
        .filesystem_io_error
        .map(|ty| remapper.ty(ty));
    std.index_error = std.index_error.map(|ty| remapper.ty(ty));
    std.budget_exceeded = std
        .budget_exceeded
        .map(|ty| remapper.ty(ty));
    std.execution.remap(|ty| remapper.ty(ty));
    std.text_error = std.text_error.map(|ty| remapper.ty(ty));
    std.message = std.message.map(|ty| remapper.ty(ty));
    for ty in std.runtime_types.values_mut() {
        *ty = remapper.ty(*ty);
    }
    for ty in std.runtime_values.values_mut() {
        *ty = remapper.ty(*ty);
    }
    std.json_value = std.json_value.map(|ty| remapper.ty(ty));
    std.priority_queue = std
        .priority_queue
        .map(|ty| remapper.ty(ty));
    std.ordered_map = std.ordered_map.map(|ty| remapper.ty(ty));
    std.ordered_set = std.ordered_set.map(|ty| remapper.ty(ty));
    std.intrinsic_only_constructors =
        std::mem::take(&mut std.intrinsic_only_constructors)
            .into_iter()
            .map(|ty| remapper.ty(ty))
            .collect();
    std.projected_fields =
        std::mem::take(&mut std.projected_fields)
            .into_iter()
            .map(|(ty, fields)| {
                (
                    remapper.ty(ty),
                    fields
                        .into_iter()
                        .map(|field| FieldType {
                            name: field.name,
                            ty: remapper.ty(field.ty),
                        })
                        .collect(),
                )
            })
            .collect();
    std.opaque_values = std::mem::take(&mut std.opaque_values)
        .into_iter()
        .map(|ty| remapper.ty(ty))
        .collect();
    let code = &mut std.code;
    code.agent_definition = code.agent_definition.map(|ty| remapper.ty(ty));
    code.callable_definition = code.callable_definition.map(|ty| remapper.ty(ty));
    code.syntax_block = code.syntax_block.map(|ty| remapper.ty(ty));
    for ty in [
        &mut code.agent_id,
        &mut code.type_info,
        &mut code.generic_owner_info,
        &mut code.tool_ref,
        &mut code.static_value_info,
        &mut code.trace_constraint_info,
        &mut code.definition_id,
        &mut code.callable_id,
        &mut code.effect_row_info,
        &mut code.action_summary,
        &mut code.trace_summary,
        &mut code.determinism,
        &mut code.descriptor_detail,
        &mut code.trace_witness,
    ] {
        *ty = ty.map(|ty| remapper.ty(ty));
    }
    std.iterables = std::mem::take(&mut std.iterables)
        .into_iter()
        .map(|(constructor, fact)| (remapper.ty(constructor), fact))
        .collect();
    std.support_constraints = std
        .support_constraints
        .iter()
        .map(|ty| remapper.ty(*ty))
        .collect();
    });
    rows!(keyed enum_layouts, |layout, remapper| {
    for variant in &mut layout.variants {
        variant.fields = variant
            .fields
            .iter()
            .map(|field| remapper.ty(*field))
            .collect();
    }
        });
    rows!(map resource_handles, |fact, remapper| {
        remapper.resource_handle_fact(fact);
    });
    rows!(map item_signatures, |signature, remapper| {
        remapper.item_signature(signature);
    });
    rows!(map std_callable_signatures, |signature, remapper| {
        remapper.callable(signature);
    });
    rows!(map library_callable_signatures, |signature, remapper| {
        remapper.callable(signature);
    });
    rows!(map spec_signatures, |signature, remapper| {
        remapper.spec_signature(signature);
    });
    rows!(map external_specs.signatures, |signature, remapper| {
        for method in &mut signature.methods {
            if let Some(callable) = &mut method.signature {
                remapper.callable(callable);
            }
        }
        for param in &mut signature.generic_params {
            param.subject = remapper.ty(param.subject);
            for bound in &mut param.bounds {
                for ty in &mut bound.args {
                    *ty = remapper.ty(*ty);
                }
            }
        }
        for bound in &mut signature.super_specs {
            for ty in &mut bound.args {
                *ty = remapper.ty(*ty);
            }
        }
    });
    rows!(list external_specs.impls, |implementation, remapper| {
        for parameter in &mut implementation.generic_params {
            remapper.generic_parameter(parameter);
        }
        implementation.self_type = remapper.ty(implementation.self_type);
        for ty in &mut implementation.args {
            *ty = remapper.ty(*ty);
        }
    });
    rows!(map canonical_specs.signatures, |signature, remapper| {
        for bound in signature
            .param_bounds
            .iter_mut()
            .flatten()
            .chain(&mut signature.super_specs)
        {
            for ty in &mut bound.args {
                *ty = remapper.ty(*ty);
            }
        }
    });
    rows!(list canonical_specs.impls, |implementation, remapper| {
        for parameter in &mut implementation.generic_params {
            remapper.generic_parameter(parameter);
        }
        implementation.self_type = remapper.ty(implementation.self_type);
        for ty in &mut implementation.args {
            *ty = remapper.ty(*ty);
        }
    });
    rows!(list external_methods, |method, remapper| {
        method.self_type = remapper.ty(method.self_type);
        for implementation in &mut method.implementations {
            for ty in &mut implementation.args {
                *ty = remapper.ty(*ty);
            }
        }
        for parameter in &mut method.owner_params {
            parameter.subject = remapper.ty(parameter.subject);
            for bound in &mut parameter.bounds {
                for ty in &mut bound.args {
                    *ty = remapper.ty(*ty);
                }
            }
        }
        remapper.callable(&mut method.signature);
    });
    rows!(list spec_impls, |implementation, remapper| {
        remapper.spec_impl(implementation);
    });
    rows!(list std_spec_impls, |implementation, remapper| {
        for parameter in &mut implementation.generic_params {
            remapper.generic_parameter(parameter);
        }
        implementation.self_type = remapper.ty(implementation.self_type);
        for arg in &mut implementation.args {
            *arg = remapper.ty(*arg);
        }
    });
    rows!(list checked_spec_impls, |implementation, remapper| {
        for parameter in &mut implementation.generic_params {
            remapper.generic_parameter(parameter);
        }
        implementation.self_type = remapper.ty(implementation.self_type);
        for arg in &mut implementation.args {
            *arg = remapper.ty(*arg);
        }
    });
    rows!(list type_spec_satisfactions, |fact, remapper| {
        remapper.type_spec_satisfaction(fact);
    });
    rows!(list callable_spec_satisfactions, |fact, remapper| {
        remapper.callable_spec_satisfaction(fact);
    });
    rows!(list trace_spec_conformances, |fact, remapper| {
        remapper.trace_spec_conformance(fact);
    });
    rows!(list external_callable_spec_satisfactions, |fact, remapper| {
        remapper.external_callable_spec_satisfaction(fact);
    });
    rows!(list external_trace_spec_conformances, |fact, remapper| {
        remapper.external_trace_spec_conformance(fact);
    });
    rows!(map type_param_bounds, |bounds, remapper| {
        for bound in bounds {
            for arg in &mut bound.args {
                *arg = remapper.ty(*arg);
            }
        }
    });
    rows!(map index_facts, |kind, remapper| {
        remapper.index_kind(kind);
    });
    rows!(map field_projections, |projections, remapper| {
        for fact in projections {
        fact.receiver = remapper.ty(fact.receiver);
        fact.output = remapper.ty(fact.output);
        }
    });
    rows!(map slice_facts, |kind, remapper| {
        remapper.slice_kind(kind);
    });
    rows!(map checked_index_errors, |ty, remapper| {
        *ty = remapper.ty(*ty);
    });
    rows!(map try_facts, |fact, remapper| {
        remapper.try_fact(fact);
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{NominalTypeRef, PrimitiveType};
    use etas_code::{DefinitionKey, DefinitionKind, PackageKey};

    fn identity(package: &str) -> DefinitionKey {
        DefinitionKey::new(
            PackageKey::from_name_and_version(package, "1.0.0").unwrap(),
            vec!["app".into()],
            vec!["Token".into()],
            DefinitionKind::Type,
        )
        .unwrap()
    }

    fn nominal(representation: TypeId) -> Type {
        Type::Nominal(NominalTypeRef {
            name: "Token".into(),
            params: Vec::new(),
            representation: Some(representation),
            read_only_erased_view: false,
        })
    }

    #[test]
    fn remap_external_spec_method_types_and_effect_arguments() {
        use crate::facts::specs::{
            ExternalSpecIdentity, ExternalSpecSignatureFact, SpecMethodFact, SpecMethodIdentity,
        };
        let mut source = TypeInterner::new();
        let input = source.primitive(PrimitiveType::I32);
        let output = source.primitive(PrimitiveType::String);
        let source = source.into_store();
        let identity = ExternalSpecIdentity {
            package: 1,
            path: vec!["dep".into(), "Show".into()],
        };
        let mut facts = crate::TypeFacts::default();
        facts.external_specs.signatures.insert(
            identity.clone(),
            ExternalSpecSignatureFact {
                kind: crate::SpecKind::TypeSpec,
                param_names: vec![],
                generic_params: vec![],
                methods: vec![SpecMethodFact {
                    updating_receiver: false,
                    receiver_param: None,
                    identity: SpecMethodIdentity::External {
                        package: 1,
                        path: vec!["dep".into(), "Show".into(), "show".into()],
                    },
                    name: "show".into(),
                    parameter_names: vec!["self".into()],
                    signature: Some(CallableSignature {
                        parameter_interface: None,
                        generic_params: vec![],
                        params: vec![input],
                        output,
                        effects: Some(EffectRowRef {
                            effects: vec![EffectRef {
                                name: "Error".into(),
                                args: vec![EffectArgRef::Type(input)],
                            }],
                            tail: None,
                        }),
                        requested_actions: None,
                    }),
                }],
                super_specs: vec![],
            },
        );
        let mut target = TypeInterner::new();
        target.primitive(PrimitiveType::Bool);
        let mut remapper = TypeIdRemapper::new(&source, &mut target);
        remap_facts(&mut facts, &mut remapper);
        assert!(remapper.error.is_none());
        let signature = facts.external_specs.signatures[&identity].methods[0]
            .signature
            .as_ref()
            .unwrap();
        assert_ne!(signature.params[0], input);
        assert_eq!(
            remapper.target.store().get(signature.params[0]),
            Some(&Type::Primitive(PrimitiveType::I32))
        );
        assert_eq!(
            remapper.target.store().get(signature.output),
            Some(&Type::Primitive(PrimitiveType::String))
        );
        assert_eq!(
            signature.effects.as_ref().unwrap().effects[0].args,
            vec![EffectArgRef::Type(signature.params[0])]
        );
    }

    #[test]
    fn remap_uses_canonical_identity_and_rejects_conflicting_layout() {
        let mut source = TypeInterner::new();
        let boolean = source.primitive(PrimitiveType::Bool);
        let original = source
            .intern_canonical_nominal(identity("first"), nominal(boolean))
            .unwrap();
        let source = source.into_store();

        let mut target = TypeInterner::new();
        let int = target.primitive(PrimitiveType::I32);
        let other = target
            .intern_canonical_nominal(identity("second"), nominal(int))
            .unwrap();
        let mapped = {
            let mut remapper = TypeIdRemapper::new(&source, &mut target);
            let mapped = remapper.ty(original);
            assert!(remapper.error.is_none());
            mapped
        };
        assert_ne!(mapped, other);
        assert_eq!(
            target.store().nominal_identity(mapped),
            Some(&identity("first"))
        );

        let mut conflicting = TypeInterner::new();
        let int = conflicting.primitive(PrimitiveType::I32);
        conflicting
            .intern_canonical_nominal(identity("first"), nominal(int))
            .unwrap();
        let mut remapper = TypeIdRemapper::new(&source, &mut conflicting);
        remapper.ty(original);
        assert_eq!(
            remapper.error.as_deref(),
            Some("canonical nominal identity has conflicting layouts")
        );
    }

    #[test]
    fn remap_preserves_recursive_nominal_identity() {
        let mut source = TypeInterner::new();
        let mut declaration = match nominal(TypeId(0)) {
            Type::Nominal(declaration) => declaration,
            _ => unreachable!(),
        };
        declaration.representation = None;
        let original = source
            .intern_canonical_nominal(identity("recursive"), Type::Nominal(declaration))
            .unwrap();
        let representation = source.intern(Type::Record(crate::RecordType {
            fields: vec![FieldType {
                name: "next".into(),
                ty: original,
            }],
        }));
        source.define_nominal(original, Some(representation));
        let source = source.into_store();
        let mut target = TypeInterner::new();
        let mut remapper = TypeIdRemapper::new(&source, &mut target);
        let mapped = remapper.ty(original);
        assert!(remapper.error.is_none());
        let Some(Type::Nominal(declaration)) = remapper.target.store().get(mapped) else {
            panic!("missing mapped nominal");
        };
        let Some(Type::Record(record)) = declaration
            .representation
            .and_then(|id| remapper.target.store().get(id))
        else {
            panic!("missing mapped representation");
        };
        assert_eq!(record.fields[0].ty, mapped);
    }
}
