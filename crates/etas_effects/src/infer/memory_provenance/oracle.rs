use etas_hir::{HirExpr, HirExprId, HirProgram, ResolveResult, SymbolDef, SymbolId};
use etas_hir_analysis::{alias::*, unit::HirSemanticUnit};
use etas_types::{TypeOutput, pipeline::symbols::TypeSymbolIndex};

pub(super) struct MemoryOracle<'a> {
    hir: &'a HirProgram,
    types: &'a TypeOutput,
    registry: &'a etas_std::StdRegistry,
    symbols: TypeSymbolIndex,
}

impl<'a> MemoryOracle<'a> {
    pub(super) fn new(
        hir: &'a HirProgram,
        types: &'a TypeOutput,
        registry: &'a etas_std::StdRegistry,
    ) -> Self {
        Self {
            hir,
            types,
            registry,
            symbols: TypeSymbolIndex::build(hir),
        }
    }

    fn callee_symbol(&self, expr: HirExprId) -> Option<SymbolId> {
        let HirExpr::Path(path) = self.hir.exprs.get(expr)? else {
            return None;
        };
        let ResolveResult::Resolved(symbol) = path.resolution else {
            return None;
        };
        self.symbols.canonical_symbol(self.hir, symbol)
    }
}

impl AliasOracle for MemoryOracle<'_> {
    fn record_fields(&self, expr: HirExprId) -> Option<Vec<String>> {
        let ty = *self.types.facts.expr_types.get(&expr)?;
        let record =
            etas_types::record_fields_with_applied_params(&self.types.store, ty).ok()??;
        Some(record.fields.into_iter().map(|field| field.name).collect())
    }
    fn expression_target(&self, expr: HirExprId) -> Option<AliasTarget> {
        if let Some(HirExpr::Path(path)) = self.hir.exprs.get(expr)
            && let ResolveResult::Resolved(symbol) = path.resolution
            && let Some(ty) = self.types.facts.expression_producer_type(expr)
            && matches!(self.types.store.get(ty), Some(etas_types::Type::Nominal(t)) if t.name == super::super::pty::PROFILE)
            && let Some(symbol) = etas_types::sandbox_profile::origin_symbol(self.hir, symbol)
        {
            return Some(AliasTarget::Symbol(symbol));
        }
        let ty = self.types.facts.expr_memory_places.get(&expr)?;
        let etas_types::Type::MemoryPlace(place) = self.types.store.get(*ty)? else {
            return None;
        };
        Some(AliasTarget::MemoryPlace(place.segments.clone()))
    }

    fn result_provenance_input(&self, expr: HirExprId) -> Option<HirExprId> {
        super::super::pty::acquisition_profile(self.hir, self.types, self.registry, expr)
    }

    fn symbol_target(&self, symbol: SymbolId) -> Option<AliasTarget> {
        let symbol = self.symbols.canonical_symbol(self.hir, symbol)?;
        self.types.facts.resource_handles.get(&symbol)?;
        let symbol = self.hir.symbols.get(symbol)?;
        let module = self.hir.modules_arena.get(symbol.defining_module)?;
        let mut path = module
            .name
            .as_ref()
            .map(|name| {
                name.segments
                    .iter()
                    .map(|s| s.name.to_string())
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default();
        path.push(symbol.name.to_string());
        Some(AliasTarget::MemoryPlace(path))
    }

    fn allocation_site(&self, _expr: HirExprId, _kind: AllocationKind) -> Option<AliasTarget> {
        None
    }

    fn intrinsic_call_summary(
        &self,
        _call: HirExprId,
        callee: HirExprId,
    ) -> Option<AliasIntrinsicSummary> {
        let symbol = self.hir.symbols.get(self.callee_symbol(callee)?)?;
        let SymbolDef::ImportAlias { path, .. } = &symbol.def else {
            return None;
        };
        let intrinsic = self.registry.lookup_qualified(path)?;
        let argument = self.registry.memory_place_result_argument(intrinsic.id)?;
        Some(AliasIntrinsicSummary::returns(AliasValueExpr::FormalParam(
            argument,
        )))
    }

    fn resolved_call_target(&self, _call: HirExprId, callee: HirExprId) -> AliasCallTarget {
        let Some(symbol) = self
            .callee_symbol(callee)
            .and_then(|s| self.hir.symbols.get(s))
        else {
            return AliasCallTarget::Incomplete;
        };
        match symbol.def {
            SymbolDef::Item { item } => AliasCallTarget::Direct(HirSemanticUnit::Item(item)),
            SymbolDef::ImportAlias { .. } => AliasCallTarget::External,
            _ => AliasCallTarget::Dynamic,
        }
    }

    fn resource_constructor(&self, call: HirExprId) -> Option<AliasTarget> {
        self.types.facts.resource_handles.keys().find_map(|symbol| {
            let SymbolDef::TopLevelLet { initializer, .. } = self.hir.symbols.get(*symbol)?.def
            else {
                return None;
            };
            (initializer == call)
                .then(|| self.symbol_target(*symbol))
                .flatten()
        })
    }
}
