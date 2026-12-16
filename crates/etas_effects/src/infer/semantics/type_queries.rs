use std::{
    cell::{OnceCell, RefCell},
    collections::{BTreeSet, HashMap},
};

use etas_code::{CodeFingerprint, descriptor::ValueProjectionStep};
use etas_hir::{HirItemId, SymbolId};
use etas_types::{TypeId, TypeSubstitutionError, ty::TypeLookupIndex};

use super::engine::EffectSemantics;

/// Queries over one immutable checked type graph, reused across solver rounds.
#[derive(Default)]
pub(crate) struct EffectTypeQueries {
    pub(super) index: OnceCell<TypeLookupIndex>,
    pub(super) read_only: bool,
    pub(super) active_agent_methods: OnceCell<BTreeSet<HirItemId>>,
    pub(super) capture_sites: OnceCell<super::capture_environment::CaptureSites>,
    representations: RefCell<HashMap<TypeId, Option<TypeId>>>,
    projections: RefCell<HashMap<TypeId, ValueProjections>>,
    pub(super) payload_paths: RefCell<HashMap<TypeId, BTreeSet<Vec<ValueProjectionStep>>>>,
    // Successful projection IDs remain in the fact table across solver rounds.
    pub(super) parameter_projection_ids: RefCell<ParameterProjectionIds>,
    /// Pure hashes of the complete projection record. Reusing the hash does
    /// not make the typed recipe or any inputs available in the new table.
    pub(crate) external_projection_ids: RefCell<ExternalProjectionIds>,
    pub(super) confined_agent_constructions: RefCell<HashMap<etas_hir::HirExprId, bool>>,
    pub(super) confined_agent_methods: RefCell<HashMap<TypeId, bool>>,
    pub(super) shared_agent_roots: RefCell<HashMap<TypeId, Option<(HirItemId, SymbolId)>>>,
}

impl EffectTypeQueries {
    /// Parallel leaves can only use Types already checked in the shared
    /// store. New substitutions are always interned in the serial solve.
    pub(crate) fn read_only() -> Self {
        Self {
            read_only: true,
            ..Self::default()
        }
    }
}

type ValueProjections = HashMap<Vec<ValueProjectionStep>, Option<TypeId>>;
pub(crate) type ExternalProjectionIds =
    HashMap<crate::ParameterCallTarget, HashMap<Vec<ValueProjectionStep>, CodeFingerprint>>;
type ParameterProjectionIds =
    HashMap<(HirItemId, SymbolId), HashMap<Vec<ValueProjectionStep>, CodeFingerprint>>;

impl EffectSemantics<'_> {
    pub(super) fn type_substitution<'a>(
        &'a self,
        names: &'a HashMap<String, TypeId>,
    ) -> etas_types::TypeSubstitutionEngine<'a> {
        etas_types::TypeSubstitutionEngine::existing_indexed(
            &self.types.store,
            self.type_lookup(),
            names,
        )
        .with_type_requests(&self.requested_types)
    }

    fn requested_type<T>(
        &self,
        result: Result<T, TypeSubstitutionError>,
    ) -> Result<T, TypeSubstitutionError> {
        result.map_err(|error| {
            if let TypeSubstitutionError::UnmaterializedType(ty) = &error {
                self.requested_types.borrow_mut().push(ty.clone());
            }
            error
        })
    }

    pub(super) fn applied_representation(
        &self,
        ty: TypeId,
    ) -> Result<Option<TypeId>, TypeSubstitutionError> {
        if let Some(result) = self.type_queries.representations.borrow().get(&ty) {
            return Ok(*result);
        }
        let result =
            self.requested_type(etas_types::ty::applied_representation_in_store_indexed(
                &self.types.store,
                self.type_lookup(),
                ty,
            ))?;
        self.type_queries
            .representations
            .borrow_mut()
            .insert(ty, result);
        Ok(result)
    }

    pub(super) fn project_value(
        &self,
        ty: TypeId,
        path: &[ValueProjectionStep],
    ) -> Result<Option<TypeId>, TypeSubstitutionError> {
        self.requested_type(self.project_existing_value(ty, path))
    }

    pub(super) fn project_existing_value(
        &self,
        ty: TypeId,
        path: &[ValueProjectionStep],
    ) -> Result<Option<TypeId>, TypeSubstitutionError> {
        if let Some(result) = self
            .type_queries
            .projections
            .borrow()
            .get(&ty)
            .and_then(|projections| projections.get(path))
        {
            return Ok(*result);
        }
        let result = etas_types::value_projection::project_indexed(
            &self.types.store,
            &self.types.facts,
            self.type_lookup(),
            ty,
            path,
        )?;
        self.type_queries
            .projections
            .borrow_mut()
            .entry(ty)
            .or_default()
            .insert(path.to_vec(), result);
        Ok(result)
    }
}
