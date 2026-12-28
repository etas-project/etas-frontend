use std::collections::{BTreeMap, HashMap};

mod external_types;
mod resources;

use etas_code::{CallableId, DefinitionKey, DefinitionKind, MethodId, PackageKey};
use etas_hir::{HirItem, HirModuleId, SymbolId};
use etas_std::StdDecl;
use etas_types::{CheckedSpecBound, CheckedSpecRef, SymbolTypeFact, Type, TypeId};

use super::descriptor::ProjectionError;
use crate::CheckedProgramData;

pub fn standard_package_key(
    registry: &etas_std::StdRegistry,
) -> Result<PackageKey, ProjectionError> {
    let contract = &registry.version().contract;
    if contract.is_empty() || contract.contains('\0') {
        return Err(ProjectionError::Invalid(
            "standard definition package has no canonical contract version".into(),
        ));
    }
    Ok(PackageKey::from_canonical_fingerprint(
        etas_code::CodeFingerprint::of_parts(
            "etas.code.builtin-package-origin.v1",
            [b"etas.std".as_slice(), contract.as_bytes()],
        ),
    ))
}

pub fn standard_definition_key(
    registry: &etas_std::StdRegistry,
    package: PackageKey,
    symbol: &etas_std::StdSymbol,
) -> Result<Option<DefinitionKey>, ProjectionError> {
    if let Some(key) = registry.declaration_key(symbol.id) {
        return Ok(Some(key.clone()));
    }
    let kind = match &symbol.decl {
        StdDecl::Type(_) if symbol.kind == etas_std::StdSymbolKind::Constructor => {
            DefinitionKind::Flow
        }
        StdDecl::Type(decl) if decl.kind == etas_std::TypeDeclKind::Spec => DefinitionKind::Spec,
        StdDecl::Type(_) => DefinitionKind::Type,
        StdDecl::Flow(_) if symbol.enum_owner.is_some() => DefinitionKind::EnumVariant,
        StdDecl::Flow(_) => DefinitionKind::Flow,
        StdDecl::Tool(_) => DefinitionKind::Tool,
        StdDecl::Effect(_) => DefinitionKind::Effect,
        StdDecl::Value(_) => DefinitionKind::Value,
        StdDecl::Requirement(_) => DefinitionKind::Requirement,
        _ => return Ok(None),
    };
    let module = registry
        .module(symbol.module)
        .ok_or_else(|| ProjectionError::Invalid("std declaration has no owning module".into()))?;
    let declaration = symbol
        .qualified_path
        .strip_prefix(module.path.as_slice())
        .ok_or_else(|| {
            ProjectionError::Invalid("std declaration path differs from its module".into())
        })?;
    Ok(Some(DefinitionKey::new(
        package,
        module.path.clone(),
        declaration.to_vec(),
        kind,
    )?))
}

/// Package owners supply canonical origin/lock identities. No filesystem lookup
/// or conversion from a package's display name happens during projection.
#[derive(serde::Serialize, serde::Deserialize, Clone, PartialEq, Eq, etas_core::RetainedSize)]
pub struct DefinitionOrigins {
    pub source_modules: HashMap<HirModuleId, SourceModuleOrigin>,
    pub standard_package: PackageKey,
    pub external_definitions: BTreeMap<Vec<String>, DefinitionKey>,
}

#[derive(
    Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, etas_core::RetainedSize,
)]
pub struct SourceModuleOrigin {
    package: PackageKey,
    module: Vec<String>,
}

pub(crate) type ModuleOrigins = HashMap<HirModuleId, SourceModuleOrigin>;

/// Source identity proven by parsing. The module owner is validated later
/// against the checked HIR and package environment, after lowering the bodies.
pub(crate) struct SourceDeclaration {
    pub source: etas_core::SourceId,
    pub source_file: std::sync::Arc<etas_core::SourceFile>,
    pub program_source: etas_core::SourceId,
    declared_module: Option<crate::ModulePath>,
    matches_cached_declaration: bool,
}

impl SourceDeclaration {
    pub(crate) fn capture(parsed: &[crate::ParsedSource]) -> Vec<Self> {
        parsed
            .iter()
            .map(|source| {
                let program = &source.parse.value;
                let declared_module = program
                    .module
                    .as_ref()
                    .map(|module| crate::ModulePath::from_ast(&module.path));
                Self {
                    source: source.source,
                    source_file: source.source_file.clone(),
                    program_source: program.span.source,
                    matches_cached_declaration: source.declared_module == declared_module,
                    declared_module,
                }
            })
            .collect()
    }
}

impl SourceModuleOrigin {
    pub fn new(package: PackageKey, module: Vec<String>) -> Result<Self, ProjectionError> {
        if module
            .iter()
            .any(|segment| segment.is_empty() || segment.contains('\0'))
        {
            return Err(ProjectionError::Invalid(
                "invalid canonical source module origin".into(),
            ));
        }
        Ok(Self { package, module })
    }
    pub fn package(&self) -> PackageKey {
        self.package
    }
    pub fn module(&self) -> &[String] {
        &self.module
    }

    pub fn declared(
        checked: &CheckedProgramData,
        module: HirModuleId,
        package: PackageKey,
    ) -> Result<Self, ProjectionError> {
        let data = checked
            .modules_arena
            .get(module)
            .ok_or(ProjectionError::MissingModule(module))?;
        let source = checked
            .definition_sources
            .source(data.span.source)
            .ok_or_else(|| {
                ProjectionError::Invalid("source module has no immutable source archive".into())
            })?;
        let path = match &source.program.value.module {
            Some(declaration) => declaration
                .path
                .segments
                .iter()
                .map(|segment| segment.text.clone())
                .collect(),
            None if matches!(
                source.kind,
                crate::SourceKind::DependencySourceOverlay { .. }
            ) =>
            {
                return Err(ProjectionError::Invalid(
                    "dependency overlay has no canonical module declaration".into(),
                ));
            }
            None => module_path(checked, module)?,
        };
        Self::new(package, path)
    }
}

impl DefinitionOrigins {
    fn virtual_std_module_origin(
        hir: &etas_hir::HirProgram,
        index: &crate::ModuleIndex,
        module: HirModuleId,
        standard_package: PackageKey,
    ) -> Result<Option<SourceModuleOrigin>, ProjectionError> {
        let data = hir
            .modules_arena
            .get(module)
            .ok_or(ProjectionError::MissingModule(module))?;
        let info = index
            .by_source
            .get(&data.span.source)
            .and_then(|module| index.modules.get(*module))
            .ok_or_else(|| {
                ProjectionError::Invalid("checked source module has no project origin".into())
            })?;
        let crate::ModuleOrigin::VirtualStd {
            module: declared,
            source,
        } = &info.origin
        else {
            return Ok(None);
        };
        let asset = etas_std::standard_library_source(*source);
        if declared != &info.path
            || !asset
                .module_path
                .iter()
                .copied()
                .eq(declared.segments.iter().map(String::as_str))
            || module_path_in(hir, module)? != declared.segments
        {
            return Err(ProjectionError::Invalid(
                "virtual standard source module differs from its typed catalog identity".into(),
            ));
        }
        Ok(Some(SourceModuleOrigin::new(
            standard_package,
            declared.segments.clone(),
        )?))
    }

    pub(crate) fn canonicalized_for_checked(
        &self,
        checked: &CheckedProgramData,
    ) -> Result<Self, ProjectionError> {
        let mut canonical = self.clone();
        for module in &checked.hir.modules {
            if let Some(origin) = Self::virtual_std_module_origin(
                &checked.hir,
                &checked.module_index,
                *module,
                self.standard_package,
            )? {
                canonical.source_modules.insert(*module, origin);
            }
        }
        Ok(canonical)
    }

    /// Derives source module identities from the validated owner bindings and
    /// immutable parsed sources, never from import aliases or filesystem paths.
    pub fn checked_source_modules(
        checked: &CheckedProgramData,
    ) -> Result<HashMap<HirModuleId, SourceModuleOrigin>, ProjectionError> {
        if let Some(origins) = checked.definition_sources.installed_origins() {
            return origins.clone().map_err(ProjectionError::Invalid);
        }
        Self::source_modules_from_inputs(
            &checked.hir,
            &checked.module_index,
            checked.definition_sources.source_set(),
            &SourceDeclaration::capture(checked.definition_sources.parsed_sources()),
            &checked.definition_environment,
            standard_package_key(&checked.std_registry)?,
        )
    }

    pub(crate) fn source_modules_from_inputs(
        hir: &etas_hir::HirProgram,
        index: &crate::ModuleIndex,
        sources: &crate::SourceSet,
        parsed: &[SourceDeclaration],
        validated: &crate::ValidatedExternalEnvironment,
        standard_package: PackageKey,
    ) -> Result<HashMap<HirModuleId, SourceModuleOrigin>, ProjectionError> {
        let environment = validated.environment();
        let files: HashMap<_, _> = sources
            .files
            .iter()
            .map(|source| (source.id, source))
            .collect();
        let parsed_by_source: HashMap<_, _> = parsed
            .iter()
            .map(|source| (source.source, source))
            .collect();
        if files.len() != sources.files.len() || parsed_by_source.len() != parsed.len() {
            return Err(ProjectionError::Invalid(
                "source identity is duplicated".into(),
            ));
        }
        let mut modules = HashMap::new();
        for module in &hir.modules {
            if let Some(origin) =
                Self::virtual_std_module_origin(hir, index, *module, standard_package)?
            {
                modules.insert(*module, origin);
                continue;
            }
            let data = hir
                .modules_arena
                .get(*module)
                .ok_or(ProjectionError::MissingModule(*module))?;
            let info = index
                .by_source
                .get(&data.span.source)
                .and_then(|id| index.modules.get(*id))
                .ok_or_else(|| {
                    ProjectionError::Invalid("checked source module has no project origin".into())
                })?;
            let mut owner = None;
            let mut declared = None;
            for part in &info.parts {
                let part = index.parts.get(*part).ok_or_else(|| {
                    ProjectionError::Invalid("checked module part is missing".into())
                })?;
                let source = files.get(&part.source).ok_or_else(|| {
                    ProjectionError::Invalid("module part has no source file".into())
                })?;
                let parsed = parsed_by_source.get(&part.source).ok_or_else(|| {
                    ProjectionError::Invalid("module part has no parsed source".into())
                })?;
                if parsed.source_file.id != source.id
                    || parsed.source_file.path != source.path
                    || parsed.source_file.text != source.text
                {
                    return Err(ProjectionError::Invalid(
                        "parsed module source differs from the checked source file".into(),
                    ));
                }
                if !parsed.matches_cached_declaration {
                    return Err(ProjectionError::Invalid(
                        "cached module declaration differs from the parsed source".into(),
                    ));
                }
                let package = environment
                    .source_package_for(part.source, &source.kind)
                    .map_err(|error| {
                        ProjectionError::Invalid(format!(
                            "module source has no consistent checked package origin: {error:?}"
                        ))
                    })?;
                if owner.is_some_and(|previous| previous != package) {
                    return Err(ProjectionError::Invalid(
                        "source module parts have different package origins".into(),
                    ));
                }
                owner = Some(package);
                let path = match &parsed.declared_module {
                    Some(path) => path.segments.clone(),
                    None if matches!(
                        source.kind,
                        crate::SourceKind::DependencySourceOverlay { .. }
                    ) =>
                    {
                        return Err(ProjectionError::Invalid(
                            "dependency overlay has no canonical module declaration".into(),
                        ));
                    }
                    None => module_path_in(hir, *module)?,
                };
                if declared.as_ref().is_some_and(|previous| previous != &path) {
                    return Err(ProjectionError::Invalid(
                        "source module parts have different canonical declarations".into(),
                    ));
                }
                declared = Some(path);
            }
            let owner = owner.ok_or_else(|| {
                ProjectionError::Invalid("source module has no source parts".into())
            })?;
            let path = declared.ok_or_else(|| {
                ProjectionError::Invalid("source module has no canonical declaration".into())
            })?;
            modules.insert(*module, SourceModuleOrigin::new(owner, path)?);
        }
        Ok(modules)
    }

    /// Only the immutable environment that passed the frontend validation gate
    /// may seed portable definition identities.
    pub fn checked_external_definitions(
        checked: &CheckedProgramData,
    ) -> Result<BTreeMap<Vec<String>, DefinitionKey>, ProjectionError> {
        Self::external_definitions_from_environment(&checked.definition_environment)
    }

    pub(crate) fn external_definitions_from_environment(
        environment: &crate::ValidatedExternalEnvironment,
    ) -> Result<BTreeMap<Vec<String>, DefinitionKey>, ProjectionError> {
        let mut definitions = BTreeMap::new();
        for input in &environment.environment().external_definition_origins {
            for binding in &input.origins.declarations {
                if let Some(previous) =
                    definitions.insert(binding.path(), binding.definition.clone())
                    && previous != binding.definition
                {
                    return Err(ProjectionError::Invalid(
                        "conflicting checked external definition identities".into(),
                    ));
                }
            }
        }
        Ok(definitions)
    }
    /// For an embedding that explicitly owns every declared module in one
    /// package. Dependency overlays must supply their package/module origins.
    pub fn declared_source_modules(
        checked: &CheckedProgramData,
        package: PackageKey,
    ) -> Result<HashMap<HirModuleId, SourceModuleOrigin>, ProjectionError> {
        let standard_package = standard_package_key(&checked.std_registry)?;
        checked
            .hir
            .modules
            .iter()
            .map(|module| {
                if let Some(origin) = Self::virtual_std_module_origin(
                    &checked.hir,
                    &checked.module_index,
                    *module,
                    standard_package,
                )? {
                    return Ok((*module, origin));
                }
                let data = checked
                    .modules_arena
                    .get(*module)
                    .ok_or(ProjectionError::MissingModule(*module))?;
                let origin = checked
                    .module_index
                    .by_source
                    .get(&data.span.source)
                    .and_then(|module| checked.module_index.modules.get(*module))
                    .ok_or_else(|| {
                        ProjectionError::Invalid("checked module has no project origin".into())
                    })?;
                if !matches!(origin.origin, crate::ModuleOrigin::Source) {
                    return Err(ProjectionError::Invalid(
                        "dependency or virtual module requires an explicit package origin".into(),
                    ));
                }
                for part in &origin.parts {
                    let part = checked.module_index.parts.get(*part).ok_or_else(|| {
                        ProjectionError::Invalid("checked module part is missing".into())
                    })?;
                    let source =
                        checked
                            .definition_sources
                            .source(part.source)
                            .ok_or_else(|| {
                                ProjectionError::Invalid(
                                    "module part has no immutable source archive".into(),
                                )
                            })?;
                    if !matches!(
                        source.kind,
                        crate::SourceKind::SourceProjectFile | crate::SourceKind::SingleFileInput
                    ) {
                        return Err(ProjectionError::Invalid(
                            "dependency or virtual module part requires an explicit package origin"
                                .into(),
                        ));
                    }
                }
                Ok((
                    *module,
                    SourceModuleOrigin::declared(checked, *module, package)?,
                ))
            })
            .collect()
    }

    /// Rebind immutable package identities to a rebuilt HIR by exact module
    /// identity. Local arena numbers are never carried across compilations.
    pub(crate) fn rebase_hir(
        &self,
        original: &etas_hir::HirProgram,
        candidate: &etas_hir::HirProgram,
        dependency_modules: &BTreeMap<Vec<String>, SourceModuleOrigin>,
    ) -> Result<Self, ProjectionError> {
        let mut modules = BTreeMap::new();
        for module in &original.modules {
            let path = module_path_in(original, *module)?;
            let origin = self
                .source_modules
                .get(module)
                .cloned()
                .ok_or(ProjectionError::MissingPackage(*module))?;
            if modules.insert(path, origin).is_some() {
                return Err(ProjectionError::Invalid(
                    "frozen environment has duplicate canonical source modules".into(),
                ));
            }
        }
        let mut source_modules = HashMap::new();
        for module in &candidate.modules {
            let path = module_path_in(candidate, *module)?;
            let origin = match modules.remove(&path) {
                Some(origin) => origin,
                None => dependency_modules.get(&path).cloned().ok_or_else(|| {
                    ProjectionError::Invalid(
                        "candidate source module has no locked package origin".into(),
                    )
                })?,
            };
            if source_modules.insert(*module, origin).is_some() {
                return Err(ProjectionError::Invalid(
                    "candidate has duplicate module arena identities".into(),
                ));
            }
        }
        if !modules.is_empty() {
            return Err(ProjectionError::Invalid(
                "candidate removed a frozen source module".into(),
            ));
        }
        Ok(Self {
            source_modules,
            standard_package: self.standard_package,
            external_definitions: self.external_definitions.clone(),
        })
    }

    pub(crate) fn fingerprint(
        &self,
        checked: &CheckedProgramData,
    ) -> Result<etas_code::CodeFingerprint, ProjectionError> {
        use etas_code::CodeFingerprint;
        let mut bindings = vec![self.standard_package.fingerprint()];
        for (module, origin) in self.source_module_bindings(checked)? {
            let package = origin.package.fingerprint();
            let canonical = CodeFingerprint::of_parts(
                "etas.code.canonical-module-origin.v1",
                origin.module.iter().map(|segment| segment.as_bytes()),
            );
            bindings.push(CodeFingerprint::of_parts(
                "etas.code.module-package-origin.v2",
                [
                    package.as_bytes().as_slice(),
                    canonical.as_bytes().as_slice(),
                ]
                .into_iter()
                .chain(module.iter().map(|segment| segment.as_bytes())),
            ));
        }
        for (path, definition) in &self.external_definitions {
            let definition = definition.fingerprint();
            bindings.push(CodeFingerprint::of_parts(
                "etas.code.external-definition-origin.v1",
                std::iter::once(definition.as_bytes().as_slice())
                    .chain(path.iter().map(|segment| segment.as_bytes())),
            ));
        }
        Ok(CodeFingerprint::of_parts(
            "etas.code.definition-origins.v1",
            bindings.iter().map(|binding| binding.as_bytes().as_slice()),
        ))
    }

    pub(crate) fn source_module_bindings(
        &self,
        checked: &CheckedProgramData,
    ) -> Result<BTreeMap<Vec<String>, SourceModuleOrigin>, ProjectionError> {
        let mut modules = BTreeMap::new();
        for module in &checked.hir.modules {
            let path = module_path(checked, *module)?;
            let origin = self
                .source_modules
                .get(module)
                .cloned()
                .ok_or(ProjectionError::MissingPackage(*module))?;
            if modules.insert(path, origin).is_some() {
                return Err(ProjectionError::Invalid(
                    "frozen environment has duplicate canonical source modules".into(),
                ));
            }
        }
        Ok(modules)
    }
}

pub(crate) fn module_path(
    checked: &CheckedProgramData,
    module: HirModuleId,
) -> Result<Vec<String>, ProjectionError> {
    module_path_in(&checked.hir, module)
}

fn module_path_in(
    checked: &etas_hir::HirProgram,
    module: HirModuleId,
) -> Result<Vec<String>, ProjectionError> {
    let module = checked
        .modules_arena
        .get(module)
        .ok_or(ProjectionError::MissingModule(module))?;
    Ok(module
        .name
        .as_ref()
        .map(|name| {
            name.segments
                .iter()
                .map(|segment| segment.name.to_string())
                .collect()
        })
        .unwrap_or_default())
}

#[derive(serde::Serialize, serde::Deserialize, Clone, etas_core::RetainedSize)]
pub(crate) struct TypeDeclaration {
    pub identity: DefinitionKey,
    pub parameters: Vec<GenericDeclaration>,
    pub alias: Option<TypeId>,
    pub checked_type: Option<TypeId>,
    pub standard: Option<etas_std::StdSymbolId>,
}

#[derive(serde::Serialize, serde::Deserialize, Clone, PartialEq, Eq, etas_core::RetainedSize)]
pub(crate) struct GenericDeclaration {
    pub name: String,
    pub subject: Option<TypeId>,
    pub effect: bool,
    pub bounds: Vec<BoundDeclaration>,
}

impl From<&etas_types::CallableGenericParam> for GenericDeclaration {
    fn from(parameter: &etas_types::CallableGenericParam) -> Self {
        Self {
            name: parameter.name.clone(),
            subject: Some(parameter.subject),
            effect: parameter.kind == etas_types::CallableGenericParamKind::Effect,
            bounds: parameter
                .bounds
                .iter()
                .cloned()
                .map(BoundDeclaration::Checked)
                .collect(),
        }
    }
}

#[derive(serde::Serialize, serde::Deserialize, Clone, PartialEq, Eq, etas_core::RetainedSize)]
pub(crate) enum BoundDeclaration {
    Checked(CheckedSpecBound),
    Standard(etas_std::StdSpecRef),
}

#[derive(serde::Serialize, serde::Deserialize, Clone, etas_core::RetainedSize)]
pub struct DefinitionIdentityIndex {
    standard_package: PackageKey,
    module_packages: HashMap<HirModuleId, PackageKey>,
    symbols: HashMap<SymbolId, DefinitionKey>,
    paths: BTreeMap<Vec<String>, DefinitionKey>,
    methods: HashMap<SymbolId, MethodId>,
    method_owner_parameters: HashMap<MethodId, Vec<GenericDeclaration>>,
    implementation_parameters: HashMap<TypeId, etas_package_metadata::GenericTypeParameter>,
    implementations: HashMap<etas_hir::HirItemId, etas_code::ImplementationKey>,
    method_paths: BTreeMap<Vec<String>, MethodPath>,
    pub(crate) types: HashMap<TypeId, TypeDeclaration>,
    pub(crate) type_names: HashMap<String, TypeDeclaration>,
    pub(crate) type_declarations: HashMap<SymbolId, TypeDeclaration>,
    effect_tags: HashMap<etas_effects::EffectTagId, DefinitionKey>,
}

#[derive(serde::Serialize, serde::Deserialize, Clone, etas_core::RetainedSize)]
struct MethodPath {
    inherent: bool,
    callable: Option<CallableId>,
}

impl DefinitionIdentityIndex {
    pub fn standard_package(&self) -> PackageKey {
        self.standard_package
    }
    pub fn package_for_module(&self, module: HirModuleId) -> Option<PackageKey> {
        self.module_packages.get(&module).copied()
    }
    pub fn build(
        checked: &CheckedProgramData,
        origins: &DefinitionOrigins,
    ) -> Result<Self, ProjectionError> {
        Self::build_with_limits(checked, origins, Default::default())
    }

    pub fn build_with_limits(
        checked: &CheckedProgramData,
        origins: &DefinitionOrigins,
        limits: etas_code::descriptor::DescriptorLimits,
    ) -> Result<Self, ProjectionError> {
        let origins = origins.canonicalized_for_checked(checked)?;
        Self::from_input_with_limits(checked.into(), &origins, limits)
    }

    pub(crate) fn from_input_with_limits(
        checked: super::descriptor::DescriptorInput<'_>,
        origins: &DefinitionOrigins,
        limits: etas_code::descriptor::DescriptorLimits,
    ) -> Result<Self, ProjectionError> {
        let mut index = Self::declarations(checked, origins)?;
        index.bind_callable_identities(checked, origins, limits)?;
        Ok(index)
    }

    pub(crate) fn declarations(
        checked: super::descriptor::DescriptorInput<'_>,
        origins: &DefinitionOrigins,
    ) -> Result<Self, ProjectionError> {
        let mut canonical_modules = std::collections::HashSet::new();
        for module in &checked.modules {
            let origin = origins
                .source_modules
                .get(module)
                .ok_or(ProjectionError::MissingPackage(*module))?;
            if !canonical_modules.insert((origin.package(), origin.module())) {
                return Err(ProjectionError::Invalid(
                    "multiple source modules claim the same canonical origin".into(),
                ));
            }
        }
        if origins.source_modules.len() != checked.modules.len() {
            return Err(ProjectionError::Invalid(
                "source origin has no owning checked module".into(),
            ));
        }
        let mut index = Self {
            standard_package: origins.standard_package,
            module_packages: origins
                .source_modules
                .iter()
                .map(|(module, origin)| (*module, origin.package()))
                .collect(),
            symbols: HashMap::new(),
            paths: origins.external_definitions.clone(),
            methods: HashMap::new(),
            method_owner_parameters: HashMap::new(),
            implementation_parameters: HashMap::new(),
            implementations: HashMap::new(),
            method_paths: BTreeMap::new(),
            types: HashMap::new(),
            type_names: HashMap::new(),
            type_declarations: HashMap::new(),
            effect_tags: HashMap::new(),
        };
        let mut source_items = HashMap::new();
        let checked_standard_package = standard_package_key(checked.std_registry)?;
        let mut standard_origins = HashMap::new();
        for (item_id, item) in checked.items.iter() {
            let Some(symbol) = item.symbol() else {
                continue;
            };
            // Impl methods receive implementation-owned CallableIds separately.
            if checked.agent_methods.contains_key(&symbol)
                || checked.types.type_impl_methods.contains_key(&symbol)
            {
                continue;
            }
            let kind = match item {
                HirItem::Type(_) | HirItem::TypeAlias(_) | HirItem::Enum(_) => DefinitionKind::Type,
                HirItem::Spec(_) => DefinitionKind::Spec,
                HirItem::Flow(_) => DefinitionKind::Flow,
                HirItem::Agent(_) => DefinitionKind::Agent,
                HirItem::Tool(_) => DefinitionKind::Tool,
                HirItem::Effect(_) => DefinitionKind::Effect,
                HirItem::TopLevelLet(_) => DefinitionKind::Value,
                HirItem::Protocol(_) => DefinitionKind::Protocol,
                HirItem::Impl(_) | HirItem::Error { .. } => continue,
            };
            let data = checked
                .symbols
                .get(symbol)
                .ok_or(ProjectionError::MissingSymbol(symbol))?;
            let module = checked
                .modules_arena
                .get(data.defining_module)
                .ok_or(ProjectionError::MissingModule(data.defining_module))?;
            let origin = origins
                .source_modules
                .get(&data.defining_module)
                .ok_or(ProjectionError::MissingPackage(data.defining_module))?;
            let local_path: Vec<String> = module
                .name
                .as_ref()
                .map(|path| {
                    path.segments
                        .iter()
                        .map(|segment| segment.name.to_string())
                        .collect()
                })
                .unwrap_or_default();
            let mut declaration = Vec::new();
            if let Some(owner) = checked.hir.member_tool_owner(item_id) {
                let owner = checked
                    .symbols
                    .get(owner)
                    .ok_or(ProjectionError::MissingSymbol(owner))?;
                declaration.push(owner.name.to_string());
            }
            declaration.push(data.name.to_string());
            let key = DefinitionKey::new(
                origin.package(),
                origin.module().to_vec(),
                declaration,
                kind,
            )?;
            let mut path = local_path;
            path.extend_from_slice(key.declaration());
            index.insert_path(path, key.clone())?;
            if let Some(source) = checked.source_map.item_sources.get(&item_id) {
                source_items.insert(source.span(), key.clone());
            }
            index.symbols.insert(symbol, key);
        }
        let native_bindings = checked
            .symbols
            .import_aliases()
            .filter_map(|symbol| match &symbol.def {
                etas_hir::SymbolDef::ImportAlias {
                    origin: etas_hir::ImportAliasOrigin::NativeBinding,
                    ..
                } => symbol
                    .defining_item
                    .and_then(|item| checked.items.get(item))
                    .and_then(|item| item.symbol())
                    .and_then(|owner| index.symbols.get(&owner))
                    .map(|owner| {
                        owner
                            .module()
                            .iter()
                            .chain(owner.declaration())
                            .cloned()
                            .collect::<Vec<_>>()
                    }),
                _ => None,
            })
            .collect::<std::collections::HashSet<_>>();
        let role_owners = checked
            .types
            .source_type_roles
            .iter()
            .map(|(source, native)| {
                Ok((
                    *native,
                    index
                        .symbols
                        .get(source)
                        .ok_or(ProjectionError::MissingDeclaration(*source))?
                        .clone(),
                ))
            })
            .collect::<Result<HashMap<_, _>, ProjectionError>>()?;
        let execution_owners = checked
            .items
            .iter()
            .filter_map(|(_, item)| match item {
                HirItem::Flow(etas_hir::HirFlowDecl {
                    symbol,
                    body: etas_hir::HirFlowBody::Runtime { role, .. },
                    ..
                }) => role
                    .native_contract_path()
                    .map(|path| (path, index.symbols[symbol].clone())),
                _ => None,
            })
            .collect::<HashMap<_, _>>();
        for symbol in checked.std_registry.symbols() {
            let Some(mut key) =
                standard_definition_key(checked.std_registry, origins.standard_package, symbol)?
            else {
                continue;
            };
            if let Some(source) = role_owners.get(&symbol.id) {
                key = source.clone();
            } else if let Some(source) =
                execution_owners.get(symbol.qualified_path.join(".").as_str())
            {
                key = source.clone();
            } else if checked.standard_library_mode == crate::StandardLibraryMode::SourceBootstrap
                && matches!(symbol.decl, StdDecl::Type(_))
                && let Some(source) = index.paths.get(&symbol.qualified_path)
                && source.kind() == key.kind()
            {
                // A source-owned ordinary type can share a transitional query
                // name without acquiring a compiler execution role. Its source
                // package owns the descriptive identity as well as the body.
                key = source.clone();
            }
            let kind = key.kind();
            if let Some(checked_key) =
                standard_definition_key(checked.std_registry, checked_standard_package, symbol)?
            {
                standard_origins.insert(checked_key, key.clone());
            }
            // Source std declarations own their public paths. Primitive ABI
            // references are addressed separately by NativeBinding symbols.
            let source_limit = checked.standard_library_mode
                == crate::StandardLibraryMode::SourceBootstrap
                && matches!(&symbol.decl, StdDecl::Requirement(requirement)
                    if matches!(requirement.semantics, etas_std::RequirementSemantics::Limit(_)));
            // A limit requirement is the compiler's checked budget contract.
            // Source owns the enum constructor and its public re-export path.
            if !source_limit
                && (!native_bindings.contains(&symbol.qualified_path)
                    || !index.paths.contains_key(&symbol.qualified_path))
            {
                index.insert_path(symbol.qualified_path.clone(), key.clone())?;
            }
            if let StdDecl::Type(decl) = &symbol.decl
                && kind == DefinitionKind::Type
            {
                let parameters = decl
                    .params
                    .iter()
                    .map(|parameter| GenericDeclaration {
                        name: parameter.name.clone(),
                        subject: None,
                        effect: parameter.kind == etas_std::StdGenericParamKind::EffectRow,
                        bounds: parameter
                            .bounds
                            .iter()
                            .cloned()
                            .map(BoundDeclaration::Standard)
                            .collect(),
                    })
                    .collect();
                index.type_names.insert(
                    symbol.qualified_path.join("."),
                    TypeDeclaration {
                        identity: key,
                        parameters,
                        alias: None,
                        checked_type: None,
                        standard: Some(symbol.id),
                    },
                );
            }
        }
        // Re-exports keep the registry's canonical declaration identity.
        for module in checked.std_registry.modules() {
            for (name, symbol) in checked.std_registry.module_exports(module.id) {
                if let Some(key) = index.paths.get(&symbol.qualified_path).cloned() {
                    let mut path = module.path.clone();
                    path.push(name.into());
                    index.insert_path(path, key)?;
                }
            }
        }
        for (_, item) in checked.items.iter() {
            let HirItem::Enum(declaration) = item else {
                continue;
            };
            let owner = index
                .symbols
                .get(&declaration.symbol)
                .cloned()
                .ok_or(ProjectionError::MissingDeclaration(declaration.symbol))?;
            let symbol = checked
                .symbols
                .get(declaration.symbol)
                .ok_or(ProjectionError::MissingSymbol(declaration.symbol))?;
            let module = checked
                .modules_arena
                .get(symbol.defining_module)
                .ok_or(ProjectionError::MissingModule(symbol.defining_module))?;
            let local_module = module
                .name
                .as_ref()
                .map(|path| {
                    path.segments
                        .iter()
                        .map(|segment| segment.name.to_string())
                        .collect::<Vec<_>>()
                })
                .unwrap_or_default();
            for variant in &declaration.variants {
                let symbol = checked
                    .symbols
                    .get(variant.symbol)
                    .ok_or(ProjectionError::MissingSymbol(variant.symbol))?;
                let mut path = owner.declaration().to_vec();
                path.push(symbol.name.to_string());
                let identity = DefinitionKey::new(
                    owner.package(),
                    owner.module().to_vec(),
                    path.clone(),
                    DefinitionKind::EnumVariant,
                )?;
                let mut local_path = local_module.clone();
                local_path.extend(path);
                index.insert_path(local_path, identity.clone())?;
                index.symbols.insert(variant.symbol, identity);
            }
        }
        for import in &checked.resolved_imports.imports {
            if import.visibility != etas_hir::Visibility::Public {
                continue;
            }
            let identity = match &import.target {
                crate::ImportTarget::SourceItem { item, member, .. } => source_items
                    .get(&item.span)
                    .map(|owner| {
                        if let Some(member) = member {
                            let mut path = owner.declaration().to_vec();
                            path.push(member.clone());
                            DefinitionKey::new(
                                owner.package(),
                                owner.module().to_vec(),
                                path,
                                DefinitionKind::EnumVariant,
                            )
                        } else {
                            Ok(owner.clone())
                        }
                    })
                    .transpose()?,
                crate::ImportTarget::StdItem { symbol, .. } => checked
                    .std_registry
                    .symbol(*symbol)
                    .and_then(|symbol| index.paths.get(&symbol.qualified_path))
                    .cloned(),
                crate::ImportTarget::ExternalItem {
                    module_path, name, ..
                } => {
                    let mut path = module_path.segments.clone();
                    path.push(name.clone());
                    index.paths.get(&path).cloned()
                }
                crate::ImportTarget::Module(_) => None,
            };
            if let Some(identity) = identity {
                let module = checked
                    .module_index
                    .modules
                    .get(import.from)
                    .ok_or_else(|| {
                        ProjectionError::Invalid("resolved import has no source module".into())
                    })?;
                let mut path = module.path.segments.clone();
                path.push(import.local_name.clone());
                index.insert_path(path, identity)?;
            }
        }
        for import in &checked.resolved_imports.wildcard_imports {
            if import.visibility != etas_hir::Visibility::Public {
                continue;
            }
            let from = checked
                .module_index
                .modules
                .get(import.from)
                .ok_or_else(|| {
                    ProjectionError::Invalid("resolved wildcard import has no source module".into())
                })?;
            for name in &import.exported_names {
                let identity = match &import.target_module {
                    crate::ResolvedModuleTarget::Source { module, .. } => checked
                        .module_index
                        .modules
                        .get(*module)
                        .and_then(|module| module.visibility_exports.items.get(name))
                        .and_then(|export| source_items.get(&export.item.span))
                        .cloned(),
                    crate::ResolvedModuleTarget::Std { path, .. }
                    | crate::ResolvedModuleTarget::External { path, .. } => {
                        let mut path = path.segments.clone();
                        path.push(name.clone());
                        index.paths.get(&path).cloned()
                    }
                };
                if let Some(identity) = identity {
                    let mut path = from.path.segments.clone();
                    path.push(name.clone());
                    index.insert_path(path, identity)?;
                }
            }
        }
        let module_imports = checked
            .resolved_imports
            .imports
            .iter()
            .filter_map(|import| {
                if !matches!(import.target, crate::ImportTarget::Module(_)) {
                    return None;
                }
                let part = checked.module_index.parts.get(import.from_part)?;
                Some((part.source, import.local_name.clone()))
            })
            .collect::<std::collections::HashSet<_>>();
        for symbol in checked.symbols.import_aliases() {
            if let etas_hir::SymbolDef::ImportAlias { path, origin } = &symbol.def {
                if *origin == etas_hir::ImportAliasOrigin::NativeBinding {
                    let native = checked.std_registry.lookup_qualified(path).ok_or_else(|| {
                        ProjectionError::MissingIdentity("native binding ABI".into())
                    })?;
                    let key = standard_definition_key(
                        checked.std_registry,
                        checked_standard_package,
                        native,
                    )?
                    .ok_or_else(|| {
                        ProjectionError::MissingIdentity("native binding identity".into())
                    })?;
                    index.symbols.insert(symbol.id, key);
                    continue;
                }
                if module_imports
                    .contains(&(symbol.definition_span.source, symbol.name.to_string()))
                {
                    continue;
                }
                let key = if let Some(target) = checked.source_import_targets.get(&symbol.id) {
                    Some(
                        index
                            .symbols
                            .get(target)
                            .cloned()
                            .ok_or(ProjectionError::MissingDeclaration(*target))?,
                    )
                } else {
                    checked
                        .std_registry
                        .lookup_qualified(path)
                        .and_then(|symbol| index.paths.get(&symbol.qualified_path))
                        .or_else(|| index.paths.get(path))
                        .cloned()
                };
                if let Some(key) = key {
                    index.symbols.insert(symbol.id, key);
                }
            }
        }
        for (_, item) in checked.items.iter() {
            let Some(symbol) = item.symbol() else {
                continue;
            };
            let Some(identity) = index.symbols.get(&symbol).cloned() else {
                continue;
            };
            let (params, alias): (&[SymbolId], _) = match item {
                HirItem::Type(decl) => (&decl.type_params, None),
                HirItem::Enum(decl) => (&decl.type_params, None),
                HirItem::TypeAlias(decl) => (
                    &decl.type_params,
                    checked.types.type_refs.get(&decl.target).copied(),
                ),
                HirItem::Agent(_) => (&[], None),
                _ => continue,
            };
            let parameters = params
                .iter()
                .map(|param| {
                    let data = checked
                        .symbols
                        .get(*param)
                        .ok_or(ProjectionError::MissingSymbol(*param))?;
                    let checked_bounds = checked.types.type_param_bounds.get(param);
                    if let etas_hir::SymbolDef::TypeParam { bounds, .. } = &data.def
                        && bounds.len() != checked_bounds.map_or(0, Vec::len)
                    {
                        return Err(ProjectionError::Invalid(
                            "declared type binder is missing checked bound facts".into(),
                        ));
                    }
                    Ok(GenericDeclaration {
                        name: data.name.to_string(),
                        subject: match checked.types.symbol_types.get(param) {
                            Some(SymbolTypeFact::Param { ty }) => Some(*ty),
                            _ if data.kind == etas_hir::SymbolKind::EffectParam => None,
                            _ => return Err(ProjectionError::MissingDeclaration(*param)),
                        },
                        effect: data.kind == etas_hir::SymbolKind::EffectParam,
                        bounds: checked_bounds
                            .into_iter()
                            .flatten()
                            .map(|bound| {
                                BoundDeclaration::Checked(CheckedSpecBound {
                                    spec: CheckedSpecRef::Source(bound.spec_symbol),
                                    args: bound.args.clone(),
                                })
                            })
                            .collect(),
                    })
                })
                .collect::<Result<Vec<_>, ProjectionError>>()?;
            let mut declaration = TypeDeclaration {
                identity,
                parameters,
                alias,
                checked_type: None,
                standard: None,
            };
            let ty = match checked.types.symbol_types.get(&symbol) {
                Some(
                    SymbolTypeFact::Type { constructor }
                    | SymbolTypeFact::NominalType { constructor, .. },
                ) => TypeId(constructor.0),
                Some(SymbolTypeFact::Agent { signature }) => signature.component,
                Some(SymbolTypeFact::TypeAlias { target, .. }) => {
                    let compiler_constructor = matches!(item, HirItem::Type(_))
                        && checked.types.source_type_roles.get(&symbol)
                            .and_then(|native| checked.std_registry.symbol(*native))
                            .is_some_and(|native| matches!(&native.decl, StdDecl::Type(decl) if decl.canonical_type.is_some()));
                    if compiler_constructor {
                        // The source declares a compiler value layout, rather
                        // than a transparent source alias of that value family.
                        *target
                    } else {
                        // Alias declarations are projected explicitly, not installed as
                        // the identity of their transparent target (e.g. string).
                        if declaration.alias != Some(*target) {
                            return Err(ProjectionError::Invalid(
                                "alias target differs from checked declaration facts".into(),
                            ));
                        }
                        index.type_declarations.insert(symbol, declaration);
                        continue;
                    }
                }
                _ => return Err(ProjectionError::MissingDeclaration(symbol)),
            };
            declaration.checked_type = Some(ty);
            if let Some(native) = checked.types.source_type_roles.get(&symbol) {
                declaration.standard = Some(*native);
                index.type_declarations.insert(symbol, declaration.clone());
                if matches!(checked.type_store.get(ty), Some(Type::Enum(_))) {
                    index.types.insert(ty, declaration.clone());
                }
                let path = checked
                    .std_registry
                    .symbol(*native)
                    .unwrap()
                    .qualified_path
                    .join(".");
                index.type_names.insert(path, declaration);
                continue;
            }
            index.type_declarations.insert(symbol, declaration.clone());
            index.types.insert(ty, declaration.clone());
            match checked.type_store.get(ty) {
                Some(Type::Nominal(data)) => {
                    if let Some(SymbolTypeFact::NominalType { representation, .. }) =
                        checked.types.symbol_types.get(&symbol)
                        && representation != &data.representation
                    {
                        return Err(ProjectionError::Invalid(
                            "nominal descriptor representation differs from checked declaration facts".into(),
                        ));
                    }
                    index.type_names.insert(data.name.clone(), declaration);
                }
                Some(Type::Enum(data)) => {
                    index.type_names.insert(data.name.clone(), declaration);
                }
                _ => return Err(ProjectionError::MissingType(ty)),
            }
        }
        index.bind_external_types(checked, checked_standard_package)?;
        index.bind_foreign_types(checked)?;
        let declarations = index
            .type_names
            .values()
            .chain(index.type_declarations.values())
            .chain(index.types.values())
            .map(|declaration| (declaration.identity.clone(), declaration.clone()))
            .collect::<HashMap<_, _>>();
        // Checked imports/re-exports can expose another spelling of a type.
        // Native ABI references use those public paths too; retain the same
        // canonical declaration instead of treating the spelling as a binder.
        for (path, identity) in &index.paths {
            if let Some(declaration) = declarations.get(identity) {
                index.type_names.insert(path.join("."), declaration.clone());
            }
        }
        for (ty, identity) in &checked.types.reflection_type_identities {
            if identity.package() != checked_standard_package {
                continue;
            }
            if index.types.contains_key(ty)
                || !matches!(
                    checked.type_store.get(*ty),
                    Some(Type::Named(_) | Type::Nominal(_) | Type::Enum(_))
                )
            {
                continue;
            }
            let identity = standard_origins.get(identity).ok_or_else(|| {
                ProjectionError::MissingIdentity(format!(
                    "checked standard type declaration {identity:?}"
                ))
            })?;
            let mut declaration = declarations.get(identity).cloned().ok_or_else(|| {
                ProjectionError::MissingIdentity(format!("checked type declaration {identity:?}"))
            })?;
            declaration.checked_type = Some(*ty);
            index.types.insert(*ty, declaration);
        }
        for (_, item) in checked.items.iter() {
            if let HirItem::Effect(decl) = item
                && let Some(tag) = checked.effect_registry.tag_by_symbol(decl.symbol)
            {
                let identity = index
                    .symbols
                    .get(&decl.symbol)
                    .ok_or(ProjectionError::MissingDeclaration(decl.symbol))?
                    .clone();
                index.bind_effect(tag, identity)?;
            }
        }
        for symbol in checked.std_registry.symbols() {
            if let StdDecl::Effect(decl) = &symbol.decl
                && let Some(tag) = decl
                    .stable_id
                    .and_then(|id| checked.effect_registry.standard_tag_by_id(id))
                    .or_else(|| {
                        checked.std_registry.declaration_key(symbol.id)?;
                        checked
                            .effect_registry
                            .tag_by_name(&symbol.qualified_path.join("."))
                    })
            {
                let identity = index
                    .paths
                    .get(&symbol.qualified_path)
                    .ok_or_else(|| {
                        ProjectionError::MissingIdentity(symbol.qualified_path.join("."))
                    })?
                    .clone();
                index.bind_effect(tag, identity)?;
            }
        }
        for tag in checked.effect_registry.tags() {
            if let Some(path) = checked.effect_registry.dependency_tag_path(tag.id)
                && let Some(key) = index.paths.get(path)
            {
                index.bind_effect(tag.id, key.clone())?;
            }
        }
        if let Some(bindings) = checked.foreign_type_bindings {
            for (target, identity, source_identity) in bindings.effects() {
                if source_identity != Some(identity) {
                    return Err(ProjectionError::MissingIdentity(
                        "foreign checked effect".into(),
                    ));
                }
                index.bind_effect(target, identity.clone())?;
            }
        }
        Ok(index)
    }

    pub(crate) fn bind_callable_identities(
        &mut self,
        checked: super::descriptor::DescriptorInput<'_>,
        origins: &DefinitionOrigins,
        limits: etas_code::descriptor::DescriptorLimits,
    ) -> Result<(), ProjectionError> {
        // Inherent identities do not depend on projected spec arguments. Make
        // them available before projecting implementation headers that use them.
        for (symbol, id) in super::definition::inherent_method_identities(checked, self, origins)? {
            self.bind_method(checked, symbol, id)?;
        }
        for (symbol, id) in
            super::definition::method_identities_from_input(checked, self, origins, limits)?
        {
            self.bind_method(checked, symbol, id)?;
        }
        for (symbol, id) in
            super::definition::type_method_identities(checked, self, origins, limits)?
        {
            self.bind_method(checked, symbol, id)?;
        }
        for method in &checked.types.external_methods {
            self.method_owner_parameters.insert(
                method.identity.clone(),
                method
                    .owner_params
                    .iter()
                    .map(GenericDeclaration::from)
                    .collect(),
            );
        }
        for implementation in &checked.types.spec_impls {
            let Some(item) = implementation.implementation else {
                continue;
            };
            let owner = implementation
                .methods
                .first()
                .and_then(|method| self.method(method.symbol))
                .map(|method| method.implementation().clone());
            let owner = match owner {
                Some(owner) => owner,
                None if matches!(checked.items.get(item), Some(etas_hir::HirItem::Impl(decl))
                    if matches!(decl.target, etas_hir::HirImplTarget::SpecSatisfaction { .. })) =>
                {
                    super::definition::implementation_identity(
                        checked,
                        self,
                        origins,
                        limits,
                        item,
                        implementation.self_type,
                        &implementation.generic_params,
                    )?
                }
                None => continue,
            };
            for (position, parameter) in implementation.generic_params.iter().enumerate() {
                let identity = etas_package_metadata::GenericTypeParameter {
                    owner: etas_code::descriptor::GenericOwner::Implementation(owner.clone()),
                    position: position as u32,
                };
                if self
                    .implementation_parameters
                    .insert(parameter.subject, identity.clone())
                    .is_some_and(|previous| previous != identity)
                {
                    return Err(ProjectionError::Invalid(
                        "implementation parameter has conflicting canonical owners".into(),
                    ));
                }
            }
            self.implementations.insert(item, owner);
        }
        let mut overloads = Vec::new();
        for group in checked.flow_overloads.values() {
            let owner = self.symbols[&group[0]].clone();
            let mut identities = std::collections::BTreeSet::new();
            for symbol in group {
                let Some(SymbolTypeFact::Flow { signature }) = checked.compiler_symbol_type(symbol)
                else {
                    return Err(ProjectionError::MissingCallable(*symbol));
                };
                let mut projector = super::descriptor::DefinitionDescriptorProjector::from_input(
                    checked, self, limits,
                );
                let input = projector.project_overload_inputs(&owner, signature)?;
                let fingerprint = projector.finish()?.type_fingerprint(input)?;
                if !identities.insert(fingerprint) {
                    return Err(ProjectionError::Invalid(format!(
                        "duplicate overload input signature for {}",
                        owner.declaration().join(".")
                    )));
                }
                let mut declaration = owner.declaration().to_vec();
                declaration.push(format!("$overload:{fingerprint}"));
                overloads.push((
                    *symbol,
                    DefinitionKey::new(
                        owner.package(),
                        owner.module().to_vec(),
                        declaration,
                        DefinitionKind::Flow,
                    )?,
                ));
            }
            // The public spelling denotes the group; it is not a single body.
            let mut path = owner.module().to_vec();
            path.extend_from_slice(owner.declaration());
            self.paths.remove(&path);
        }
        for (symbol, identity) in overloads {
            let mut path = identity.module().to_vec();
            path.extend_from_slice(identity.declaration());
            self.insert_path(path, identity.clone())?;
            self.symbols.insert(symbol, identity);
        }
        for (alias, target) in &checked.source_import_targets {
            if let Some(identity) = self.symbols.get(target).cloned() {
                self.symbols.insert(*alias, identity);
            }
        }
        Ok(())
    }

    fn bind_method(
        &mut self,
        checked: super::descriptor::DescriptorInput<'_>,
        symbol: SymbolId,
        id: MethodId,
    ) -> Result<(), ProjectionError> {
        let inherent = if let Some(method) = checked.types.type_impl_methods.get(&symbol) {
            for (position, parameter) in method.owner_params.iter().enumerate() {
                let identity = etas_package_metadata::GenericTypeParameter {
                    owner: etas_code::descriptor::GenericOwner::Implementation(
                        id.implementation().clone(),
                    ),
                    position: position as u32,
                };
                if self
                    .implementation_parameters
                    .insert(parameter.subject, identity.clone())
                    .is_some_and(|previous| previous != identity)
                {
                    return Err(ProjectionError::Invalid(
                        "implementation parameter has conflicting canonical owners".into(),
                    ));
                }
            }
            self.method_owner_parameters.insert(
                id.clone(),
                method
                    .owner_params
                    .iter()
                    .map(GenericDeclaration::from)
                    .collect(),
            );
            method.inherent
        } else {
            checked
                .types
                .agent_methods
                .get(&symbol)
                .ok_or(ProjectionError::MissingCallable(symbol))?
                .inherent
        };
        let path = checked
            .hir
            .declaration_path(symbol)
            .ok_or(ProjectionError::MissingCallable(symbol))?;
        if self
            .methods
            .insert(symbol, id.clone())
            .is_some_and(|previous| previous != id)
        {
            return Err(ProjectionError::Invalid(
                "method has conflicting canonical identities".into(),
            ));
        }
        let callable = CallableId::method(id);
        match self.method_paths.get_mut(&path) {
            Some(previous) if previous.inherent && !inherent => {}
            Some(previous) if !previous.inherent && inherent => {
                *previous = MethodPath {
                    inherent: true,
                    callable: Some(callable),
                };
            }
            Some(previous) if previous.callable.as_ref() != Some(&callable) => {
                // Each selected source method retains its own MethodId. The
                // shared spelling requires overload/spec selection at use.
                previous.callable = None;
            }
            Some(_) => {}
            None => {
                self.method_paths.insert(
                    path,
                    MethodPath {
                        inherent,
                        callable: Some(callable),
                    },
                );
            }
        }
        Ok(())
    }

    pub(crate) fn method(&self, symbol: SymbolId) -> Option<&MethodId> {
        self.methods.get(&symbol)
    }

    pub(crate) fn method_subject(
        &self,
        store: &etas_types::TypeStore,
        ty: TypeId,
    ) -> Result<(&TypeDeclaration, Vec<TypeId>), ProjectionError> {
        use etas_std::StdSourceRole as R;
        if let Some(Type::Primitive(primitive)) = store.get(ty) {
            return self
                .type_names
                .get(&format!("std.core.{}", primitive.source_name()))
                .map(|declaration| (declaration, Vec::new()))
                .ok_or(ProjectionError::MissingType(ty));
        }
        let role = match store.get(ty) {
            Some(Type::Array(item)) => Some((R::Array, vec![*item])),
            Some(Type::List(item)) => Some((R::List, vec![*item])),
            Some(Type::Map { key, value }) => Some((R::Map, vec![*key, *value])),
            Some(Type::Set(item)) => Some((R::Set, vec![*item])),
            Some(Type::Range { index }) => Some((R::Range, vec![*index])),
            Some(Type::Slice(item)) => Some((R::Slice, vec![*item])),
            Some(Type::Option(item)) => Some((R::Option, vec![*item])),
            Some(Type::Result { ok, err }) => Some((R::Result, vec![*ok, *err])),
            _ => None,
        };
        if let Some((role, arguments)) = role {
            return self
                .type_names
                .get(role.path())
                .map(|declaration| (declaration, arguments))
                .ok_or(ProjectionError::MissingType(ty));
        }
        let (constructor, arguments) = match store.get(ty) {
            Some(Type::Applied { constructor, args }) => (TypeId(constructor.0), args.clone()),
            Some(_) => (ty, Vec::new()),
            None => return Err(ProjectionError::MissingType(ty)),
        };
        self.types
            .get(&constructor)
            .map(|declaration| (declaration, arguments))
            .ok_or(ProjectionError::MissingType(constructor))
    }

    pub(crate) fn implementation_parameters(
        &self,
    ) -> impl Iterator<Item = (TypeId, &etas_package_metadata::GenericTypeParameter)> {
        self.implementation_parameters
            .iter()
            .map(|(&id, parameter)| (id, parameter))
    }

    pub(crate) fn implementation_parameter(
        &self,
        ty: TypeId,
    ) -> Option<&etas_package_metadata::GenericTypeParameter> {
        self.implementation_parameters.get(&ty)
    }

    pub(crate) fn implementation(
        &self,
        item: etas_hir::HirItemId,
    ) -> Option<&etas_code::ImplementationKey> {
        self.implementations.get(&item)
    }

    pub(crate) fn method_owner_parameters(
        &self,
        method: &MethodId,
    ) -> Option<&[GenericDeclaration]> {
        self.method_owner_parameters.get(method).map(Vec::as_slice)
    }

    pub(crate) fn callable_path(
        &self,
        path: &[String],
    ) -> Result<Option<&CallableId>, ProjectionError> {
        self.method_paths
            .get(path)
            .map(|path| {
                path.callable.as_ref().ok_or_else(|| {
                    ProjectionError::Invalid(
                        "static callable path requires a selected method implementation".into(),
                    )
                })
            })
            .transpose()
    }

    fn bind_effect(
        &mut self,
        tag: etas_effects::EffectTagId,
        identity: DefinitionKey,
    ) -> Result<(), ProjectionError> {
        if let Some(existing) = self.effect_tags.get(&tag)
            && existing != &identity
        {
            return Err(ProjectionError::Invalid(format!(
                "checked effect tag {tag:?} has conflicting package identities: existing={existing:?}, incoming={identity:?}"
            )));
        }
        self.effect_tags.insert(tag, identity);
        Ok(())
    }

    pub(crate) fn effect_target(
        &self,
        checked: &super::descriptor::DescriptorInput<'_>,
        name: &str,
    ) -> Result<etas_code::descriptor::EffectTargetInfo, ProjectionError> {
        if let Some(action) = checked.effect_registry.action_by_name(name) {
            let action_name = checked
                .effect_registry
                .action_name(action.tag, action.action)
                .ok_or_else(|| ProjectionError::MissingIdentity(name.into()))?;
            let effect = self
                .effect_tags
                .get(&action.tag)
                .ok_or_else(|| ProjectionError::MissingIdentity(name.into()))?
                .clone();
            return Ok(etas_code::descriptor::EffectTargetInfo::Action {
                effect,
                name: action_name.into(),
            });
        }
        let key = checked
            .effect_registry
            .tag_by_name(name)
            .and_then(|tag| self.effect_tags.get(&tag))
            .ok_or_else(|| ProjectionError::MissingIdentity(name.into()))?;
        Ok(etas_code::descriptor::EffectTargetInfo::Effect(key.clone()))
    }

    pub(crate) fn effect_tag(
        &self,
        tag: etas_effects::EffectTagId,
    ) -> Result<&DefinitionKey, ProjectionError> {
        self.effect_tags
            .get(&tag)
            .ok_or_else(|| ProjectionError::MissingIdentity(format!("checked effect tag {tag:?}")))
    }

    fn insert_path(
        &mut self,
        path: Vec<String>,
        key: DefinitionKey,
    ) -> Result<(), ProjectionError> {
        if let Some(previous) = self.paths.get(&path)
            && previous != &key
        {
            return Err(ProjectionError::Invalid(format!(
                "conflicting definition identities for {}: existing={previous:?}, incoming={key:?}",
                path.join(".")
            )));
        }
        self.paths.insert(path, key);
        Ok(())
    }

    pub fn symbol(&self, symbol: SymbolId) -> Option<&DefinitionKey> {
        self.symbols.get(&symbol)
    }
    pub fn path(&self, path: &[String]) -> Option<&DefinitionKey> {
        self.paths.get(path)
    }
}

#[cfg(test)]
mod source_identity_tests {
    use super::*;

    #[test]
    fn pre_effect_source_identity_rejects_stale_or_duplicate_inputs() {
        let mut input = crate::ProjectInput::single_source(crate::SourceInput::anonymous(
            "module app.main; flow main() -> unit { return; }",
        ));
        input.environment.local_source_package = Some(PackageKey::from_canonical_fingerprint(
            etas_code::CodeFingerprint::from_bytes([7; 32]),
        ));
        let checked = crate::Frontend.check_project(input).checked.unwrap();
        let sources = checked.definition_sources.source_set();
        let parsed = checked.definition_sources.parsed_sources();
        let derive = |sources: &crate::SourceSet, parsed: &[crate::ParsedSource]| {
            DefinitionOrigins::source_modules_from_inputs(
                &checked.hir,
                &checked.module_index,
                sources,
                &crate::code::identity::SourceDeclaration::capture(parsed),
                &checked.definition_environment,
                standard_package_key(&checked.std_registry).unwrap(),
            )
        };
        assert!(derive(sources, parsed).is_ok());
        let mut stale = sources.as_ref().clone();
        stale.files[0].text = std::sync::Arc::from("different source");
        assert!(
            matches!(derive(&stale, parsed), Err(ProjectionError::Invalid(reason)) if reason.contains("differs"))
        );
        let mut duplicates = parsed.to_vec();
        duplicates.push(duplicates[0].clone());
        assert!(
            matches!(derive(sources, &duplicates), Err(ProjectionError::Invalid(reason)) if reason.contains("duplicated"))
        );
        let mut stale_module = parsed.to_vec();
        stale_module[0].declared_module = None;
        assert!(
            matches!(derive(sources, &stale_module), Err(ProjectionError::Invalid(reason)) if reason.contains("module declaration differs"))
        );
    }
}
