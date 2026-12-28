//! A manifest-authenticated directory separates declarations, type lookup,
//! encoded type pages and layouts. New images place execution proofs with
//! each definition. The previous module proof directory remains readable.
//! Random type lookup is infallible after installation. Keep a small verified
//! encoded backing for dynamic reads and inflate only visited type pages.
use super::*;
use etas_utils::{CompilerExecutor, ProfileHandle};
use std::io::{Read, Seek, SeekFrom};

const MAGIC: &[u8; 8] = b"ETASSHR7";

#[derive(Clone, Debug, Serialize, Deserialize)]
struct Block {
    offset: u64,
    size: u32,
    raw: u32,
    digest: [u8; 32],
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub(super) struct Directory {
    image: Block,
    types: Block,
    payload: Block,
    layouts: Block,
    facts: BTreeMap<ModuleId, Block>,
    size: u64,
}

fn inflate(bytes: &[u8], len: usize) -> Result<Vec<u8>, String> {
    zstd::bulk::decompress(bytes, len).map_err(|e| e.to_string())
}

impl Block {
    fn append(
        out: &mut Vec<u8>,
        bytes: Vec<u8>,
        compress: bool,
    ) -> Result<Self, LibraryHirImageError> {
        let raw = u32::try_from(bytes.len()).map_err(error)?;
        let bytes = if compress {
            let coded = zstd::bulk::compress(&bytes, 1).map_err(error)?;
            if coded.len() < bytes.len() {
                coded
            } else {
                bytes
            }
        } else {
            bytes
        };
        let block = Self {
            offset: out.len() as u64,
            raw,
            size: u32::try_from(bytes.len()).map_err(error)?,
            digest: *blake3::hash(&bytes).as_bytes(),
        };
        out.extend_from_slice(&bytes);
        Ok(block)
    }

    fn read<T>(
        &self,
        source: &mut (impl Read + Seek),
        total: &mut u64,
        decode: impl FnOnce(&[u8]) -> Result<T, LibraryHirImageError>,
    ) -> Result<T, LibraryHirImageError> {
        let compressed = self.size < self.raw;
        let scratch = self.size as usize + if compressed { self.raw as usize } else { 0 };
        let _lease = CompilerExecutor::current_budget().map(|b| {
            b.reserve_batch_for(etas_utils::compiler_memory::Owner::Sdk, scratch.max(1), 1)
        });
        source.seek(SeekFrom::Start(self.offset)).map_err(error)?;
        let mut bytes = vec![0; self.size as usize];
        source.read_exact(&mut bytes).map_err(error)?;
        if *blake3::hash(&bytes).as_bytes() != self.digest {
            return Err(error("invalid installed shared page digest"));
        }
        *total += self.size as u64;
        if compressed {
            let raw = inflate(&bytes, self.raw as usize).map_err(error)?;
            if raw.len() != self.raw as usize {
                return Err(error("inconsistent installed shared page length"));
            }
            drop(bytes);
            decode(&raw)
        } else {
            decode(&bytes)
        }
    }
}

// Same owners as into_execution_slice. Each binding proof is authenticated
// in the same page as its owning body. Data with no definition owner remains
// in the shared image for the final conservative projection.
pub(super) fn split_proofs(
    program: &HirProgram,
    effects: &mut etas_effects::EffectFacts,
    parts: &mut BTreeMap<HirItemId, ModuleBodies>,
) {
    let owners = program
        .items
        .iter()
        .filter_map(|(id, item)| item.symbol().map(|symbol| (symbol, id)))
        .collect::<BTreeMap<_, _>>();
    macro_rules! split {
        ($field:ident $(.$child:ident)?, $owner:expr) => {
            for (id, value) in std::mem::take(&mut effects.$field$(.$child)?) {
                if let Some(body) = ($owner)(id).and_then(|item| parts.get_mut(&item)) {
                    body.effects.$field$(.$child)?.insert(id, value);
                } else {
                    effects.$field$(.$child)?.insert(id, value);
                }
            }
        };
    }
    split!(requirements.items, Some);
    split!(interpreter_support.items, Some);
    split!(requirements.symbols, |id| owners.get(&id).copied());
    split!(symbol_effects, |id| owners.get(&id).copied());
    split!(
        inferred_parameter_effects,
        |id| match program.symbols.get(id).map(|s| &s.def) {
            Some(SymbolDef::Param { owner, .. }) => Some(*owner),
            _ => None,
        }
    );
}

pub(super) fn encode(
    mut image: LibraryHirImage,
) -> Result<(Directory, Vec<u8>), LibraryHirImageError> {
    let store = std::mem::take(&mut image.type_store);
    let layouts = std::mem::take(&mut Arc::make_mut(&mut image.types).enum_layouts);
    let mut bytes = MAGIC.to_vec();
    let image = Block::append(&mut bytes, image.encode_prepared()?, true)?;
    let mut compressor = zstd::bulk::Compressor::new(1).map_err(error)?;
    let (dir, pages) = store
        .encode_packed_sdk_pages(
            |buf| compressor.compress(buf).map_err(|e| e.to_string()),
            inflate,
        )
        .map_err(error)?;
    let types = Block::append(&mut bytes, dir, true)?;
    let payload = Block::append(&mut bytes, pages, false)?;
    let layouts = Block::append(&mut bytes, layouts.encode_sdk_pages().map_err(error)?, true)?;
    Ok((
        Directory {
            image,
            types,
            payload,
            layouts,
            facts: BTreeMap::new(),
            size: bytes.len() as u64,
        },
        bytes,
    ))
}

impl Directory {
    pub(super) fn validate(&self, index: &LibraryObjectIndex) -> Result<(), LibraryHirImageError> {
        let mut next = MAGIC.len() as u64;
        for page in [&self.image, &self.types, &self.payload, &self.layouts]
            .into_iter()
            .chain(self.facts.values())
        {
            if page.offset != next || page.size > page.raw || page.raw > (512 << 20) {
                return Err(error("inconsistent installed shared object directory"));
            }
            next += page.size as u64;
        }
        if next != self.size
            || (index.definition_proofs && !self.facts.is_empty())
            || self.facts.keys().any(|m| !index.modules.contains_key(m))
        {
            return Err(error("incomplete installed shared object directory"));
        }
        Ok(())
    }

    pub(super) fn load(
        &self,
        mut source: impl Read + Seek,
        index: &LibraryObjectIndex,
        definitions: &BTreeSet<HirItemId>,
        profile: &ProfileHandle,
    ) -> Result<(LibraryHirImage, usize), LibraryHirImageError> {
        let mut header = [0; 8];
        source.read_exact(&mut header).map_err(error)?;
        let expected = if index.definition_proofs {
            MAGIC
        } else {
            b"ETASSHR6"
        };
        if &header != expected || source.seek(SeekFrom::End(0)).map_err(error)? != self.size {
            return Err(error("incompatible installed shared object"));
        }
        let mut total = header.len() as u64;
        let mut image =
            self.image
                .read(&mut source, &mut total, LibraryHirImage::decode_prepared)?;
        if !image.type_store.is_empty() || !image.types.enum_layouts.is_empty() {
            return Err(error("unexpected inline data in installed type catalog"));
        }
        {
            let _span = profile.span("std.open_type_pages", "std");
            // Open the directory and page ranges separately. No disk I/O is
            // possible from a checked program after the SDK file is closed.
            let dir = self
                .types
                .read(&mut source, &mut total, |bytes| Ok(bytes.to_vec()))?;
            image.type_store = Arc::new(self.payload.read(&mut source, &mut total, |bytes| {
                etas_types::TypeStore::from_packed_sdk_pages(&dir, bytes, inflate, profile)
                    .map_err(error)
            })?);
            drop(dir);
            Arc::make_mut(&mut image.types).enum_layouts =
                self.layouts.read(&mut source, &mut total, |bytes| {
                    etas_types::facts::EnumLayouts::from_sdk_pages(
                        bytes,
                        image.type_store.len(),
                        profile,
                    )
                    .map_err(error)
                })?;
        }
        let effects = Arc::make_mut(&mut image.effects);
        let mut count = 0;
        if !self.facts.is_empty() {
            for id in index.selected_modules(definitions) {
                let Some(block) = self.facts.get(&id) else {
                    continue;
                };
                let group: etas_effects::EffectFacts =
                    block.read(&mut source, &mut total, |bytes| {
                        decode_prepared_value(bytes)
                    })?;
                effects.requirements.items.extend(group.requirements.items);
                effects
                    .requirements
                    .symbols
                    .extend(group.requirements.symbols);
                effects.symbol_effects.extend(group.symbol_effects);
                effects
                    .inferred_parameter_effects
                    .extend(group.inferred_parameter_effects);
                effects
                    .interpreter_support
                    .items
                    .extend(group.interpreter_support.items);
                count += 1;
            }
        }
        profile.counter("std.shared.total_bytes", self.size);
        profile.counter("std.shared.read_bytes", total);
        profile.counter("std.shared.module_pages", self.facts.len() as u64);
        profile.counter("std.shared.read_module_pages", count);
        profile.counter("std.shared.image_bytes", self.image.size as u64);
        profile.counter("std.shared.type_directory_bytes", self.types.size as u64);
        profile.counter("std.shared.type_pages_bytes", self.payload.size as u64);
        profile.counter("std.shared.layout_bytes", self.layouts.size as u64);
        Ok((image, total as usize))
    }
}

impl LibraryObjectIndex {
    pub fn has_shared_pages(&self) -> bool {
        self.shared.is_some()
    }
}

impl LibraryHirImage {
    pub fn from_indexed_objects(
        shared: impl Read + Seek,
        index: &LibraryObjectIndex,
        modules: impl IntoIterator<Item = Result<impl AsRef<[u8]>, impl std::fmt::Display>>,
        definitions: &BTreeSet<HirItemId>,
        profile: &ProfileHandle,
        usage: ObjectUse,
    ) -> Result<(Self, usize), LibraryHirImageError> {
        let (image, bytes) = {
            let _span = profile.span("std.decode_shared_object", "std");
            index
                .shared
                .as_ref()
                .ok_or_else(|| error("missing shared directory"))?
                .load(shared, index, definitions, profile)?
        };
        Ok((
            Self::attach_definitions(image, index, modules, definitions, profile, usage)?,
            bytes,
        ))
    }
}
