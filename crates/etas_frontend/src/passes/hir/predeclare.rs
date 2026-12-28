use std::collections::HashMap;

use etas_hir::{HirProjectModule, lower::ImportedEffect};
use etas_utils::{
    ArtifactSet, Pass, PassContext, PassDescriptor, PassKind, PassManager, PassResult,
    PreservedArtifacts,
};

use crate::passes::artifacts::{
    COMPACT_SOURCE_DECLARATIONS, MODULE_CATALOG, MODULE_INDEX, MODULE_TOPO_ORDER,
    PARSED_SOURCE_SET, PENDING_MODULE_SYNTAX, PREDECLARED_PROJECT_SYMBOLS, RESOLVED_IMPORTS,
    UNIT_TREE, VALIDATED_EXTERNAL_ENVIRONMENT,
};
use crate::project::ProjectHirLoweringState;
use crate::{AstItemKind, ImportTarget, ProjectContext};

use super::common::parsed_by_source;

pub struct PredeclareProjectSymbolsPass {
    pub(crate) compact: bool,
}

impl PredeclareProjectSymbolsPass {
    fn outputs(&self) -> ArtifactSet {
        let mut outputs = ArtifactSet::from([PREDECLARED_PROJECT_SYMBOLS, PENDING_MODULE_SYNTAX]);
        if self.compact {
            outputs.insert(COMPACT_SOURCE_DECLARATIONS);
        }
        outputs
    }
}

impl Pass<ProjectContext> for PredeclareProjectSymbolsPass {
    fn descriptor(&self) -> PassDescriptor {
        PassDescriptor::new("PredeclareProjectSymbolsPass", PassKind::Transform)
            .requires(ArtifactSet::from([
                PARSED_SOURCE_SET,
                MODULE_INDEX,
                UNIT_TREE,
                MODULE_TOPO_ORDER,
                MODULE_CATALOG,
                RESOLVED_IMPORTS,
                VALIDATED_EXTERNAL_ENVIRONMENT,
            ]))
            .produces(self.outputs())
    }

    fn run(
        &mut self,
        context: &mut ProjectContext,
        _pass_context: &PassContext<ProjectContext>,
        manager: &mut PassManager<ProjectContext>,
    ) -> PassResult {
        let modules = context.modules.as_ref().expect("module index should exist");
        let topo_order = context
            .module_topo_order
            .as_ref()
            .expect("module topo order should exist");
        let parsed_by_source = parsed_by_source(context);

        let mut module_part_to_module_index = HashMap::new();
        let mut project_modules = Vec::new();
        let mut part_sets = Vec::new();
        for (module_index, module_id) in topo_order.modules.iter().enumerate() {
            let module = modules
                .modules
                .get(*module_id)
                .expect("topological module id should resolve");
            let parts = module
                .parts
                .iter()
                .map(|part_id| {
                    module_part_to_module_index.insert(*part_id, module_index);
                    let part = modules
                        .parts
                        .get(*part_id)
                        .expect("module part id should resolve");
                    &parsed_by_source
                        .get(&part.source)
                        .expect("module part source should be parsed")
                        .parse
                        .value
                })
                .collect::<Vec<_>>();
            part_sets.push(parts);
        }
        for (parts, module_id) in part_sets.iter().zip(&topo_order.modules) {
            let module = &modules.modules[*module_id];
            project_modules.push(HirProjectModule {
                parts: parts.as_slice(),
                namespace: match module.origin {
                    crate::ModuleOrigin::DependencySourceOverlay { package, .. } => {
                        Some(etas_hir::HirProjectNamespace {
                            path: &module.path.segments,
                            group: package.0,
                        })
                    }
                    _ => None,
                },
            });
        }

        let mut lowering = etas_hir::HirProjectLowering::new_with_std_registry(
            &project_modules,
            context.std_registry.clone(),
        )
        .with_source_standard_types(matches!(
            context.input.options.standard_library_mode,
            crate::StandardLibraryMode::SourceBootstrap | crate::StandardLibraryMode::Artifact,
        ));
        if context.input.options.standard_library_mode
            == crate::StandardLibraryMode::SourceBootstrap
        {
            lowering = match super::source_prelude::bindings(context)
                .and_then(|bindings| lowering.with_source_prelude(bindings))
            {
                Ok(lowering) => lowering,
                Err(reason) => return PassResult::failed(reason),
            };
        }
        // Resolve effect imports before lowering requests. The general import
        // pass installs aliases later, after all HIR bodies have been built.
        let imports = context
            .resolved_imports
            .as_ref()
            .expect("resolved import targets");
        let catalog = context.module_catalog.as_ref().expect("module catalog");
        let external = context
            .validated_external_environment
            .as_ref()
            .expect("validated import targets")
            .environment();
        let mut external_actions = HashMap::<&[String], Vec<String>>::new();
        for action in external
            .external_public_metadata
            .iter()
            .flat_map(|metadata| &metadata.actions)
        {
            let (name, owner) = action.path.split_last().expect("validated action path");
            external_actions
                .entry(owner)
                .or_default()
                .push(name.clone());
        }
        let mut expose = |part, name: &str, target: &ImportTarget, wildcard| {
            let effect = match target {
                ImportTarget::SourceItem {
                    item, member: None, ..
                } if item.kind == AstItemKind::Effect => ImportedEffect::Source(
                    &parsed_by_source[&item.source].parse.value.items[item.index].item,
                ),
                ImportTarget::StdItem { symbol, .. }
                    if context.std_registry.symbol(*symbol).is_some_and(|symbol| {
                        matches!(symbol.decl, etas_std::StdDecl::Effect(_))
                    }) =>
                {
                    ImportedEffect::Standard(*symbol)
                }
                ImportTarget::ExternalItem { .. } => {
                    let path = target.catalog_path(catalog).expect("resolved import path");
                    let Some(actions) = external_actions.get(path.as_slice()) else {
                        return;
                    };
                    ImportedEffect::External(path, actions.clone())
                }
                _ => return,
            };
            lowering.import_effect(
                module_part_to_module_index[&part],
                modules.parts[part].source,
                name,
                effect,
                wildcard,
            );
        };
        for import in &imports.imports {
            expose(import.from_part, &import.local_name, &import.target, false);
        }
        for import in &imports.wildcard_imports {
            for (name, target) in &import.targets {
                expose(import.from_part, name, target, true);
            }
        }
        // Each part releases its own reference when lowered. Files shared
        // by multiple parts stay alive until the last consumer has run.
        let programs = modules
            .parts
            .iter()
            .map(|(part_id, part)| (part_id, parsed_by_source[&part.source].parse.clone()))
            .collect();
        if self.compact {
            if let Some(cache) = &mut context.fir_cache {
                cache.capture_sources(&context.parsed_sources);
            }
            context.fir_source_declarations = Some(
                crate::code::identity::SourceDeclaration::capture(&context.parsed_sources),
            );
            context.parsed_sources = Vec::new();
            context.parsed_source_reuse = Default::default();
            lowering = lowering.with_forward_origins_only();
        }
        context.hir_lowering = Some(ProjectHirLoweringState {
            lowering,
            programs,
            module_part_to_module_index,
            normalized_parts: Default::default(),
            lowered_parts: Default::default(),
            item_bindings: Default::default(),
            total_parts: modules.parts.len(),
        });
        let preserved = if self.compact {
            PreservedArtifacts::Some(
                manager
                    .available_artifacts()
                    .difference(&ArtifactSet::one(PARSED_SOURCE_SET)),
            )
        } else {
            PreservedArtifacts::All
        };
        PassResult::changed(preserved, self.outputs())
    }
}
