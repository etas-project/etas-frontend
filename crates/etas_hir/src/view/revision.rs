use std::{ops::Deref, sync::Arc};

use crate::HirProgram;

use super::{HirTreeIndex, HirTreeIndexError, HirTreeView};

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize, etas_core::RetainedSize)]
pub struct HirRevision {
    program: Arc<HirProgram>,
    index: Arc<HirTreeIndex>,
    #[serde(skip)]
    pub(crate) captures: Arc<crate::closures::RuntimeCaptures>,
}

impl HirRevision {
    pub fn try_new(program: HirProgram) -> Result<Self, HirTreeIndexError> {
        Self::from_shared_program(Arc::new(program))
    }

    pub fn from_shared_program(program: Arc<HirProgram>) -> Result<Self, HirTreeIndexError> {
        let index = Arc::new(HirTreeIndex::try_build(&program)?);
        Ok(Self {
            program,
            index,
            captures: Arc::default(),
        })
    }

    pub fn program(&self) -> &HirProgram {
        &self.program
    }

    pub fn shared_program(&self) -> &Arc<HirProgram> {
        &self.program
    }

    pub fn index(&self) -> &HirTreeIndex {
        &self.index
    }

    pub fn shared_index(&self) -> &Arc<HirTreeIndex> {
        &self.index
    }

    pub fn view(&self) -> HirTreeView<'_> {
        HirTreeView::from_revision(self)
    }

    /// Retire inverse syntax lookups on an exclusively owned compiler input.
    /// All HIR origins, source spans and the HIR tree index remain intact.
    pub fn release_syntax_indices(&mut self) {
        if let Some(program) = Arc::get_mut(&mut self.program) {
            program.source_map.syntax_nodes = Default::default();
            program.source_map.syntax_to_hir = Default::default();
        }
    }

    /// Keep forward origins queryable without the editable maps during checks.
    pub fn freeze_origins(&mut self) -> Result<(), String> {
        if let Some(program) = Arc::get_mut(&mut self.program) {
            let _stage = etas_utils::compiler_memory::stage("hir.freeze_origins");
            let map = &mut program.source_map;
            map.expr_sources.freeze()?;
            map.stmt_sources.freeze()?;
            map.block_sources.freeze()?;
            map.type_sources.freeze()?;
            map.pat_sources.freeze()?;
            map.handler_arm_sources.freeze()?;
        }
        Ok(())
    }

    /// The execution image owns the values of folded initializers separately.
    /// Other nodes keep their checked IDs, including across gaps in the arena.
    pub fn without_lowered_expressions(
        &self,
        lowered: &std::collections::HashSet<crate::HirExprId>,
    ) -> Self {
        if lowered.is_empty() {
            return self.clone();
        }
        let mut program = (*self.program).clone();
        program.exprs.retain(|id, _| !lowered.contains(&id));
        program
            .source_map
            .expr_sources
            .retain(|id, _| !lowered.contains(id));
        let mut index = (*self.index).clone();
        index.expr_item.retain(|id| !lowered.contains(id));
        index.expr_owner.retain(|id| !lowered.contains(id));
        for roots in index.body_exprs.values_mut() {
            roots.retain(|id| !lowered.contains(id));
        }
        Self {
            program: Arc::new(program),
            index: Arc::new(index),
            captures: Arc::default(),
        }
    }

    fn freeze_owners(&mut self) {
        if let Some(index) = Arc::get_mut(&mut self.index) {
            index.expr_item.freeze();
            index.expr_owner.freeze();
            index.pat_owner.freeze();
            index.stmt_block.freeze();
            index.block_owner.freeze();
        }
    }

    fn observe_storage(&self) {
        use etas_utils::compiler_memory::{Owner, retained};
        retained(Owner::Hir, || {
            self.exprs.storage_bytes()
                + self.stmts.storage_bytes()
                + self.blocks.storage_bytes()
                + self.pats.storage_bytes()
                + self.handler_arms.storage_bytes()
                + self.types.storage_bytes()
                + self.symbols.symbols.storage_bytes()
                + self.scopes.scopes.storage_bytes()
        });
    }

    /// Binding and signature construction are complete. The owner index
    /// remains useful across the entire type/effect pipeline, even if the
    /// editable representation is never requested again.
    pub fn freeze_bound_bodies(&mut self) -> Result<(), String> {
        self.freeze_owners();
        self.observe_storage();
        let budget = etas_utils::CompilerExecutor::for_request(1).memory_budget();
        if self.exprs.node_bytes() < (budget.limit() / 16).min(512 * 1024) {
            return Ok(());
        }
        if let Some(program) = Arc::get_mut(&mut self.program) {
            let _stage = etas_utils::compiler_memory::stage("hir.freeze_bound_bodies");
            program.exprs.freeze_body(&budget)?;
            program.stmts.freeze_body(&budget)?;
            program.blocks.freeze_body(&budget)?;
            program.pats.freeze_body(&budget)?;
            program.handler_arms.freeze_body(&budget)?;
        }
        self.observe_storage();
        Ok(())
    }

    /// Compact the editable representation without losing rows, sparse ID
    /// holes, declaration identities, source origins or parent relations.
    /// The index and lexical captures survive eviction of a body page.
    pub fn freeze_body_pages(&mut self) -> Result<(), String> {
        if Arc::strong_count(&self.program) != 1 {
            etas_utils::compiler_memory::count(
                "hir.shared_program_owners",
                Arc::strong_count(&self.program),
            );
            return Ok(());
        }
        let budget = etas_utils::CompilerExecutor::for_request(1).memory_budget();
        if self.exprs.node_bytes() < (budget.limit() / 16).min(512 * 1024) {
            return Ok(());
        }
        let _stage = etas_utils::compiler_memory::stage("hir.freeze_body_pages");
        // The closure analysis scans the full lexical graph. Compute it before
        // archiving the first arena so that it never faults the whole graph in.
        self.runtime_captures()?;
        let program = Arc::make_mut(&mut self.program);
        program.exprs.freeze_body(&budget)?;
        program.stmts.freeze_body(&budget)?;
        program.blocks.freeze_body(&budget)?;
        program.pats.freeze_body(&budget)?;
        program.handler_arms.freeze_body(&budget)?;
        program.types.freeze_body(&budget)?;
        program.scopes.scopes.freeze_body(&budget)?;
        program.symbols.freeze_rows(&budget)?;
        program.source_map.symbol_sources.freeze();
        self.freeze_owners();
        self.release_body_pages();
        self.observe_storage();
        Ok(())
    }

    /// Once descriptors and reflection are frozen, all lowering locations
    /// come from checked node spans. Literal markers still affect semantics.
    pub fn prepare_lowering(&mut self) -> Result<(), String> {
        self.freeze_body_pages()?;
        self.release_body_pages();
        if let Some(program) = Arc::get_mut(&mut self.program) {
            let map = &mut program.source_map;
            map.expr_sources.keep_literals();
            map.stmt_sources = Default::default();
            map.block_sources = Default::default();
            map.pat_sources = Default::default();
            map.type_sources = Default::default();
            map.handler_arm_sources = Default::default();
        }
        Ok(())
    }

    pub fn body_page_bytes(&self) -> usize {
        self.exprs.body_bytes()
            + self.stmts.body_bytes()
            + self.blocks.body_bytes()
            + self.pats.body_bytes()
            + self.handler_arms.body_bytes()
            + self.types.body_bytes()
            + self.scopes.scopes.body_bytes()
            + self.symbols.symbols.body_bytes()
    }

    /// Called between exclusive phases. No row reference can outlive its
    /// borrow, and an externally shared revision always keeps its own pages.
    pub fn release_body_pages(&mut self) {
        self.trim_body_pages(None, 0);
    }

    /// End the current borrow window. Keep at most half of its working set
    /// and never more than the caller's budget. The two owners compete for
    /// the same space, so a small hot dictionary can stay entirely resident.
    pub fn trim_body_pages(&mut self, mut linked: Option<&mut Self>, limit: usize) {
        let mut sweep = crate::paged_table::BodySweep::default();
        let bytes = self.body_page_bytes() + linked.as_deref().map_or(0, Self::body_page_bytes);
        let target = limit.min(bytes / 2);
        if target != 0 {
            self.sweep_pages(&mut sweep);
            if let Some(owner) = linked.as_deref_mut() {
                owner.sweep_pages(&mut sweep);
            }
        }
        sweep.retain_up_to(target);
        self.sweep_pages(&mut sweep);
        if let Some(owner) = linked {
            owner.sweep_pages(&mut sweep);
        }
    }

    fn sweep_pages(&mut self, sweep: &mut crate::paged_table::BodySweep) {
        use etas_utils::compiler_memory::count;
        let Some(program) = Arc::get_mut(&mut self.program) else {
            if sweep.evicting && self.body_page_bytes() != 0 {
                count("hir.pinned_body_bytes", self.body_page_bytes());
            }
            return;
        };
        let mut freed = 0;
        for (name, bytes) in [
            (
                "hir.evicted_symbol_bytes",
                program.symbols.symbols.sweep_body(sweep),
            ),
            (
                "hir.evicted_scope_bytes",
                program.scopes.scopes.sweep_body(sweep),
            ),
            ("hir.evicted_type_bytes", program.types.sweep_body(sweep)),
            ("hir.evicted_expr_bytes", program.exprs.sweep_body(sweep)),
            ("hir.evicted_stmt_bytes", program.stmts.sweep_body(sweep)),
            ("hir.evicted_block_bytes", program.blocks.sweep_body(sweep)),
            ("hir.evicted_pat_bytes", program.pats.sweep_body(sweep)),
            (
                "hir.evicted_arm_bytes",
                program.handler_arms.sweep_body(sweep),
            ),
        ] {
            if bytes != 0 {
                count(name, bytes);
                freed += bytes;
            }
        }
        if freed != 0 {
            count("hir.evicted_body_bytes", freed);
        }
    }

    pub fn edit(self) -> HirRevisionEditor {
        HirRevisionEditor {
            program: self.program,
        }
    }
}

impl Deref for HirRevision {
    type Target = HirProgram;

    fn deref(&self) -> &Self::Target {
        self.program()
    }
}

pub struct HirRevisionEditor {
    program: Arc<HirProgram>,
}

impl HirRevisionEditor {
    pub fn program_mut(&mut self) -> &mut HirProgram {
        Arc::make_mut(&mut self.program)
    }

    pub fn finish(self) -> Result<HirRevision, HirTreeIndexError> {
        HirRevision::from_shared_program(self.program)
    }
}
