use super::*;
use crate::run_cache::compiler::{CatalogImage, CompilerContextReader, CompilerContextWriter};
use serde::{Deserialize, Serialize};

#[derive(Serialize, Deserialize)]
pub(in crate::code::definition::objects) struct ReflectionBindingsImage {
    program: usize,
    source: CatalogImage,
    applications: CatalogImage,
    limits: super::super::NativeDefinitionLimits,
    bindings: Vec<u8>,
    graphs: HashMap<HirExprId, etas_code::descriptor::DescriptorGraphInput>,
}
impl FrozenReflectionBindings {
    pub(in crate::code::definition::objects) fn compiler_image(
        &self,
        writer: &mut CompilerContextWriter,
    ) -> Result<ReflectionBindingsImage, String> {
        let mut bindings = Vec::new();
        ciborium::ser::into_writer(&self.bindings, &mut bindings)
            .map_err(|error| error.to_string())?;
        let graphs = self
            .bindings
            .iter()
            .filter_map(|(expr, binding)| {
                let graph = match &binding.target {
                    SourceTarget::ExternalCallable(callable) => &callable.graph,
                    SourceTarget::ExternalAgent(agent) => &agent.graph,
                    _ => return None,
                };
                Some((*expr, graph.data().clone()))
            })
            .collect();
        Ok(ReflectionBindingsImage {
            program: writer.program(&self.program)?,
            source: writer.catalog(&self.source.catalog)?,
            applications: writer.catalog(&self.source_applications.catalog)?,
            limits: self.source.limits,
            bindings,
            graphs,
        })
    }
}
impl ReflectionBindingsImage {
    pub(in crate::code::definition::objects) fn restore(
        self,
        reader: &mut CompilerContextReader,
    ) -> Result<FrozenReflectionBindings, String> {
        let program = reader.program(self.program)?;
        let source = Arc::new(NativeDefinitionStore::new(
            reader.catalog(self.source)?,
            reader.syntax.clone(),
            self.limits,
        ));
        let source_applications = Arc::new(NativeDefinitionStore::new(
            reader.catalog(self.applications)?,
            reader.syntax.clone(),
            self.limits,
        ));
        let mut bindings: HashMap<HirExprId, Binding> =
            ciborium::de::from_reader(self.bindings.as_slice())
                .map_err(|error| error.to_string())?;
        for (expr, graph) in self.graphs {
            let graph = etas_code::descriptor::DescriptorGraph::new(graph, Default::default())
                .map_err(|error| error.to_string())?;
            let binding = bindings
                .get_mut(&expr)
                .ok_or("reflection graph has no binding")?;
            match &mut binding.target {
                SourceTarget::ExternalCallable(callable) => callable.graph = graph,
                SourceTarget::ExternalAgent(agent) => agent.graph = graph,
                _ => return Err("reflection graph is not an external binding".into()),
            }
        }
        Ok(FrozenReflectionBindings {
            program,
            source,
            source_applications,
            bindings,
        })
    }
}
