use etas_core::{Diagnostic, TypeDiagnosticCode};
use etas_hir::HirProgram;
use std::{collections::HashMap, sync::Arc};

use crate::{TypeFacts, TypeInterner, TypeOutput, pipeline::symbols::TypeSymbolIndex};

pub struct TypePipelineContext<'a> {
    pub hir: &'a HirProgram,
    pub hir_view: Option<etas_hir::HirTreeView<'a>>,
    pub std_registry: Arc<etas_std::StdRegistry>,
    pub interner: TypeInterner,
    pub signature_facts: TypeFacts,
    pub symbols: Arc<TypeSymbolIndex>,
    pub(crate) signature_base: Option<&'a crate::SignatureEnvironment>,
    pub(crate) method_reads: Option<crate::method::lookup::MethodReads>,
    pub(crate) body_parameters: Option<crate::pipeline::body::instantiation::BodyParameters>,
    pub(crate) construction_parameters: HashMap<etas_hir::SymbolId, crate::TypeId>,
    /// Lexical binders while importing a definition-owned metadata template.
    pub(crate) external_type_parameters: HashMap<String, crate::TypeId>,
    pub diagnostics: Vec<Diagnostic>,
    pub lowering_type_stack: Vec<etas_hir::SymbolId>,
    pub(crate) type_applications: Vec<crate::lower::type_application::TypeApplication>,
    pub(crate) existential_annotations: Vec<(crate::TypeId, etas_core::Span)>,
    pub external_type_paths: HashMap<Vec<String>, crate::TypeId>,
    pub external_type_aliases: HashMap<Vec<String>, (Vec<String>, crate::TypeId)>,
}

pub struct BodyCollectContext<'a, 's, E = std::convert::Infallible> {
    pub ctx: &'s mut TypePipelineContext<'a>,
    pub state: &'s mut crate::pipeline::body::state::BodyPipelineState,
    pub(crate) execution: &'s dyn Fn() -> Result<(), E>,
}

impl<E> BodyCollectContext<'_, '_, E> {
    pub fn checkpoint(&self) -> Result<(), E> {
        (self.execution)()
    }

    pub fn fresh_type_var(&mut self) -> crate::TypeId {
        let id = crate::TypeVarId(self.ctx.interner.store().len() as u32);
        self.ctx.interner.intern(crate::Type::Var(id))
    }

    pub fn primitive(&mut self, primitive: crate::PrimitiveType) -> crate::TypeId {
        self.ctx.interner.primitive(primitive)
    }

    pub fn record_expr_type(
        &mut self,
        expr: etas_hir::HirExprId,
        ty: crate::TypeId,
    ) -> crate::TypeId {
        self.state.provisional.expr_types.insert(expr, ty);
        ty
    }

    pub fn record_expr_memory_place(
        &mut self,
        expr: etas_hir::HirExprId,
        ty: crate::TypeId,
    ) -> crate::TypeId {
        self.state.provisional.expr_memory_places.insert(expr, ty);
        ty
    }

    pub fn record_stmt_type(
        &mut self,
        stmt: etas_hir::HirStmtId,
        ty: crate::TypeId,
    ) -> crate::TypeId {
        self.state.provisional.stmt_types.insert(stmt, ty);
        ty
    }

    pub fn record_pat_type(&mut self, pat: etas_hir::HirPatId, ty: crate::TypeId) -> crate::TypeId {
        self.state.provisional.pat_types.insert(pat, ty);
        ty
    }

    pub fn record_symbol_type(&mut self, symbol: etas_hir::SymbolId, fact: crate::SymbolTypeFact) {
        self.state.provisional.symbol_types.insert(symbol, fact);
    }

    pub fn emit(&mut self, constraint: crate::TypeConstraint) {
        let request = match &constraint {
            crate::TypeConstraint::Callable { call, .. } => Some(*call),
            crate::TypeConstraint::MethodCall {
                binding: Some(_), ..
            } => None,
            // Overloaded wrappers also need a request-summary proof. A direct
            // perform or verified forwarder replaces this opaque call by ID.
            crate::TypeConstraint::OverloadedCall {
                expr, candidates, ..
            }
            | crate::TypeConstraint::MethodCall {
                expr, candidates, ..
            } => {
                let pure = !candidates.is_empty()
                    && candidates
                        .iter()
                        .all(|candidate| match &candidate.operation {
                            crate::CallableCandidateOperation::StdIntrinsic {
                                intrinsic, ..
                            } => self
                                .ctx
                                .std_registry
                                .intrinsic(etas_std::StdIntrinsicId(*intrinsic))
                                .is_some_and(|descriptor| {
                                    descriptor.purity == etas_std::IntrinsicPurity::Pure
                                        && descriptor.latent_effect
                                            == etas_std::IntrinsicLatentEffect::None
                                }),
                            _ => false,
                        });
                (!pure).then_some(Some(*expr))
            }
            _ => None,
        };
        if let Some(call) = request
            && self.state.request_scope_depth != 0
        {
            self.state.action_requests.push(
                crate::pipeline::body::collect::handler_request::ActionRequest::Opaque { call },
            );
        }
        self.state.constraints.push(constraint);
    }

    pub fn validate(&mut self, request: crate::ValidationRequest) {
        self.state.validations.push(request);
    }
}

impl<'a> TypePipelineContext<'a> {
    pub fn new(hir: &'a HirProgram) -> Self {
        Self::new_with_std_registry(hir, Arc::new(etas_std::standard_registry()))
    }

    pub fn new_with_std_registry(
        hir: &'a HirProgram,
        std_registry: Arc<etas_std::StdRegistry>,
    ) -> Self {
        Self {
            hir,
            hir_view: None,
            std_registry,
            interner: TypeInterner::new(),
            signature_facts: TypeFacts::default(),
            symbols: Arc::new(TypeSymbolIndex::build(hir)),
            signature_base: None,
            method_reads: None,
            body_parameters: None,
            construction_parameters: HashMap::new(),
            external_type_parameters: HashMap::new(),
            diagnostics: Vec::new(),
            lowering_type_stack: Vec::new(),
            type_applications: Vec::new(),
            existential_annotations: Vec::new(),
            external_type_paths: HashMap::new(),
            external_type_aliases: HashMap::new(),
        }
    }

    pub fn unknown_type(
        &mut self,
        span: etas_core::Span,
        message: impl Into<String>,
    ) -> crate::TypeId {
        self.diagnostics.push(Diagnostic::type_check(
            TypeDiagnosticCode::UnknownType,
            span,
            message,
        ));
        self.interner.primitive(crate::PrimitiveType::Never)
    }

    pub fn finish(self) -> TypeOutput {
        TypeOutput {
            facts: Arc::new(self.signature_facts),
            store: Arc::new(self.interner.into_store()),
            diagnostics: self.diagnostics,
        }
    }

    pub(crate) fn for_body(
        hir: &'a HirProgram,
        base: &'a crate::SignatureEnvironment,
        std_registry: Arc<etas_std::StdRegistry>,
    ) -> Self {
        Self {
            hir,
            hir_view: None,
            std_registry,
            interner: TypeInterner::from_store(crate::TypeStore::with_base(base.types.clone())),
            signature_facts: TypeFacts::default(),
            symbols: base.symbols.clone(),
            signature_base: Some(base),
            method_reads: base.track_methods.then(Default::default),
            body_parameters: None,
            construction_parameters: HashMap::new(),
            external_type_parameters: HashMap::new(),
            diagnostics: Vec::new(),
            lowering_type_stack: Vec::new(),
            type_applications: Vec::new(),
            existential_annotations: Vec::new(),
            external_type_paths: HashMap::new(),
            external_type_aliases: HashMap::new(),
        }
    }

    pub(crate) fn for_body_with_view(
        hir: &'a HirProgram,
        view: etas_hir::HirTreeView<'a>,
        base: &'a crate::SignatureEnvironment,
        std_registry: Arc<etas_std::StdRegistry>,
    ) -> Self {
        let mut context = Self::for_body(hir, base, std_registry);
        context.hir_view = Some(view);
        context
    }

    fn lookup<'b, K: std::hash::Hash + Eq + 'b, V>(
        &'b self,
        field: impl Fn(&TypeFacts) -> &HashMap<K, V>,
        key: &K,
    ) -> Option<&'b V> {
        field(&self.signature_facts)
            .get(key)
            .or_else(|| field(&self.signature_base?.facts).get(key))
    }

    pub(crate) fn symbol_type(&self, symbol: etas_hir::SymbolId) -> Option<&crate::SymbolTypeFact> {
        self.body_parameters
            .as_ref()
            .and_then(|parameters| parameters.symbol_types.get(&symbol))
            .or_else(|| self.lookup(|facts| &facts.symbol_types, &symbol))
    }

    pub(crate) fn external_agent_reflection(
        &self,
        symbol: etas_hir::SymbolId,
    ) -> Option<&crate::facts::reflection::ExternalAgentReflectionFact> {
        self.lookup(|facts| &facts.external_agent_reflections, &symbol)
    }

    pub(crate) fn reflection_declaration_identity(
        &self,
        path: &[String],
    ) -> Option<&etas_code::DefinitionKey> {
        self.signature_facts
            .reflection_declaration_identities
            .get(path)
            .or_else(|| {
                self.signature_base?
                    .facts
                    .reflection_declaration_identities
                    .get(path)
            })
    }

    pub(crate) fn symbol_fact(&self, symbol: etas_hir::SymbolId) -> Option<&crate::SymbolTypeFact> {
        let canonical = self
            .symbols
            .canonical_symbol(self.hir, symbol)
            .unwrap_or(symbol);
        self.symbol_type(canonical)
            .or_else(|| self.symbol_type(symbol))
    }

    pub(crate) fn type_fact_as_type_id(&self, symbol: etas_hir::SymbolId) -> Option<crate::TypeId> {
        crate::pipeline::symbols::symbol_type_fact_as_type_id(self.symbol_fact(symbol)?)
    }

    pub(crate) fn methods(&self) -> &std::sync::Arc<crate::method::MethodIndex> {
        self.signature_base
            .map_or(&self.signature_facts.methods, |base| &base.facts.methods)
    }

    pub(crate) fn item_signature(
        &self,
        item: etas_hir::HirItemId,
    ) -> Option<&crate::ItemSignature> {
        self.body_parameters
            .as_ref()
            .filter(|parameters| parameters.owner == item)
            .map(|parameters| &parameters.signature)
            .or_else(|| self.lookup(|facts| &facts.item_signatures, &item))
    }

    pub(crate) fn bound_type_parameter(&self, symbol: etas_hir::SymbolId) -> Option<crate::TypeId> {
        self.construction_parameters
            .get(&symbol)
            .copied()
            .or_else(|| self.body_parameters.as_ref()?.types.get(&symbol).copied())
    }

    pub(crate) fn bound_effect_parameter(
        &self,
        symbol: etas_hir::SymbolId,
    ) -> Option<&crate::EffectRowRef> {
        self.body_parameters.as_ref()?.rows.get(&symbol)
    }

    pub(crate) fn instantiate_annotation_type(
        &mut self,
        ty: crate::TypeId,
    ) -> Result<crate::TypeId, crate::TypeSubstitutionError> {
        if self.construction_parameters.is_empty() {
            let Some(parameters) = &self.body_parameters else {
                return Ok(ty);
            };
            return crate::TypeSubstitutionEngine::materializing(
                &mut self.interner,
                &std::collections::HashMap::new(),
                None,
            )
            .with_source_parameters(&parameters.types)
            .with_effect_arguments(&parameters.row_names)
            .substitute(ty);
        }
        let mut parameters = self
            .body_parameters
            .as_ref()
            .map(|parameters| parameters.types.clone())
            .unwrap_or_default();
        parameters.extend(
            self.construction_parameters
                .iter()
                .map(|(symbol, ty)| (*symbol, *ty)),
        );
        let rows = self
            .body_parameters
            .as_ref()
            .map(|parameters| parameters.row_names.clone())
            .unwrap_or_default();
        crate::TypeSubstitutionEngine::materializing(
            &mut self.interner,
            &std::collections::HashMap::new(),
            None,
        )
        .with_source_parameters(&parameters)
        .with_effect_arguments(&rows)
        .substitute(ty)
    }

    pub(crate) fn agent_signature(
        &self,
        component: crate::TypeId,
    ) -> Option<&crate::AgentSignature> {
        let component = match self.interner.store().get(component) {
            Some(crate::Type::Applied { constructor, .. }) => crate::TypeId(constructor.0),
            _ => component,
        };
        self.signature_facts
            .agent_signature(component)
            .or_else(|| self.signature_base?.facts.agent_signature(component))
    }

    pub(crate) fn agent_state_type(
        &mut self,
        receiver: crate::TypeId,
    ) -> Result<Option<crate::TypeId>, crate::TypeSubstitutionError> {
        let Some(state) = self.agent_signature(receiver).and_then(|agent| agent.state) else {
            return Ok(None);
        };
        let Some(crate::Type::Applied { constructor, args }) =
            self.interner.store().get(receiver).cloned()
        else {
            return Ok(Some(state));
        };
        let names = self
            .type_generics(crate::TypeId(constructor.0))
            .into_iter()
            .flatten()
            .map(|parameter| parameter.name.clone())
            .zip(args.iter().copied())
            .collect();
        let canonical = crate::ty::canonical_parameters_for_application(
            self.interner.store(),
            crate::TypeId(constructor.0),
            &args,
        )?;
        crate::TypeSubstitutionEngine::materializing(&mut self.interner, &names, None)
            .with_canonical_parameters(&canonical)
            .substitute(state)
            .map(Some)
    }

    pub(crate) fn agent_method(
        &self,
        method: etas_hir::SymbolId,
    ) -> Option<&crate::facts::signatures::AgentMethodSignature> {
        self.lookup(|facts| &facts.agent_methods, &method)
    }

    pub(crate) fn action_signature(
        &self,
        symbol: etas_hir::SymbolId,
    ) -> Option<&crate::EffectActionSignature> {
        self.lookup(|facts| &facts.action_signatures, &symbol)
    }

    pub(crate) fn qualified_action_signature(
        &self,
        name: &String,
    ) -> Option<&crate::EffectActionSignature> {
        self.lookup(|facts| &facts.qualified_action_signatures, name)
    }

    pub(crate) fn source_type_role(
        &self,
        symbol: etas_hir::SymbolId,
    ) -> Option<etas_std::StdSymbolId> {
        self.lookup(|facts| &facts.source_type_roles, &symbol)
            .copied()
    }

    pub(crate) fn enum_layout(&self, ty: crate::TypeId) -> Option<&crate::EnumLayoutFact> {
        self.lookup(|facts| &facts.enum_layouts, &ty)
    }

    pub(crate) fn type_generics(
        &self,
        ty: crate::TypeId,
    ) -> Option<&Vec<crate::CallableGenericParam>> {
        self.lookup(|facts| &facts.type_generics, &ty)
    }

    pub(crate) fn type_ref(&self, ty: etas_hir::HirTypeId) -> Option<crate::TypeId> {
        self.lookup(|facts| &facts.type_refs, &ty).copied()
    }

    pub(crate) fn expr_memory_place(&self, expr: etas_hir::HirExprId) -> Option<&crate::TypeId> {
        self.lookup(|facts| &facts.expr_memory_places, &expr)
    }

    pub(crate) fn spec_facts(&self) -> Arc<crate::SpecFacts> {
        self.signature_base
            .map(|base| base.specs.clone())
            .unwrap_or_else(|| Arc::new(crate::SpecFacts::from(&self.signature_facts)))
    }

    pub(crate) fn known_std_types(&self) -> &crate::KnownStdTypes {
        &self
            .signature_base
            .map_or(&self.signature_facts, |base| &base.facts)
            .known_std_types
    }
}
