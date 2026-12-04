//! An execution image keeps revision-local slots alongside their owning HIR.
//! Many external headers share the same descriptor graph. Encode each allocation once.
use super::{DefinitionCatalog, store::DefinitionCatalogData};
use crate::CheckedProgram;
use etas_code::descriptor::{DescriptorGraph, DescriptorGraphInput};
use serde::{Deserialize, Serialize};
use std::{collections::HashMap, sync::Arc};

#[derive(Serialize, Deserialize)]
struct Image<D, G> {
    data: D,
    graphs: Vec<G>,
    graph_refs: Vec<usize>,
}

impl DefinitionCatalog {
    pub(crate) fn run_image(&self) -> Option<Vec<u8>> {
        let data = self.data.as_ref();
        let mut indexes = HashMap::new();
        let mut graphs = Vec::new();
        let graph_refs = std::iter::once(&data.graph)
            .chain(data.external_callables.values().map(|c| &c.graph))
            .chain(data.external_agents.values().map(|a| &a.graph))
            .map(|graph| {
                *indexes
                    .entry(std::ptr::from_ref(graph.data()))
                    .or_insert_with(|| {
                        graphs.push(graph.data());
                        graphs.len() - 1
                    })
            })
            .collect();
        let mut bytes = Vec::new();
        ciborium::ser::into_writer(
            &Image {
                data,
                graphs,
                graph_refs,
            },
            &mut bytes,
        )
        .ok()?;
        Some(bytes)
    }

    pub(crate) fn decode_run_image(bytes: &[u8]) -> Option<DefinitionCatalogData> {
        let Image {
            mut data,
            graphs,
            graph_refs,
        }: Image<DefinitionCatalogData, DescriptorGraphInput> =
            etas_code::DefinitionKey::with_shared_decoding(|| ciborium::de::from_reader(bytes))
                .ok()?;
        let graphs = graphs
            .into_iter()
            .map(|input| DescriptorGraph::new(input, Default::default()))
            .collect::<Result<Vec<_>, _>>()
            .ok()?;
        let mut slots = std::iter::once(&mut data.graph)
            .chain(data.external_callables.values_mut().map(|c| &mut c.graph))
            .chain(data.external_agents.values_mut().map(|a| &mut a.graph));
        for index in graph_refs {
            *slots.next()? = graphs.get(index)?.clone();
        }
        if slots.next().is_some() {
            return None;
        }
        Some(data)
    }

    pub(crate) fn with_run_data(checked: CheckedProgram, data: DefinitionCatalogData) -> Self {
        Self {
            checked,
            data: Arc::new(data),
        }
    }
}
