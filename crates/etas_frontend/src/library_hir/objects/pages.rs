//! The authenticated index binds each definition to its module, span of
//! canonical bytes and digest. Unrelated bodies need neither I/O nor decoding.
use super::*;
use std::io::{Read, Seek, SeekFrom};

// Persist the owner so public callers can pass modules in any order.
const HEADER: u32 = size_of::<u32>() as u32;

#[derive(Clone, Debug, Serialize, Deserialize)]
pub(super) struct Page {
    offset: u32,
    size: u32,
    uncompressed: u32,
    digest: [u8; 32],
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub(super) struct Module {
    len: u32,
    pages: BTreeMap<HirItemId, Page>,
}

impl Module {
    pub(super) fn empty() -> Self {
        Self {
            len: HEADER,
            pages: BTreeMap::new(),
        }
    }
    pub(super) fn count(&self) -> usize {
        self.pages.len()
    }

    pub(super) fn validate(
        &self,
        module: ModuleId,
        definitions: &BTreeMap<HirItemId, ModuleId>,
    ) -> Result<(), LibraryHirImageError> {
        let mut end = HEADER;
        for (id, page) in &self.pages {
            if definitions.get(id) != Some(&module)
                || page.offset != end
                || page.size == 0
                || page.uncompressed < page.size
                || page.uncompressed > 512 << 20
            {
                return Err(error("invalid installed definition page"));
            }
            end = page
                .offset
                .checked_add(page.size)
                .ok_or_else(|| error("definition page too large"))?;
        }
        if end != self.len {
            return Err(error("inconsistent definition page directory"));
        }
        Ok(())
    }

    pub(super) fn append(
        &mut self,
        module: &mut Vec<u8>,
        compressor: &mut zstd::bulk::Compressor<'_>,
        id: HirItemId,
        body: &ModuleBodies,
    ) -> Result<(), LibraryHirImageError> {
        let bytes = encode_prepared_value(body)?;
        let uncompressed = u32::try_from(bytes.len()).map_err(error)?;
        let encoded = if bytes.len() > 1024 {
            let compressed = compressor.compress(&bytes).map_err(error)?;
            if compressed.len() < bytes.len() {
                compressed
            } else {
                bytes
            }
        } else {
            bytes
        };
        self.pages.insert(
            id,
            Page {
                offset: self.len,
                size: u32::try_from(encoded.len()).map_err(error)?,
                uncompressed,
                digest: *blake3::hash(&encoded).as_bytes(),
            },
        );
        module.extend_from_slice(&encoded);
        self.len = u32::try_from(module.len()).map_err(error)?;
        Ok(())
    }

    pub(super) fn selected<'a>(
        &self,
        bytes: &'a [u8],
        definitions: &BTreeSet<HirItemId>,
    ) -> Result<ModuleObject<&'a [u8]>, LibraryHirImageError> {
        let complete = bytes.len() == self.len as usize;
        let mut bodies = BTreeMap::new();
        let mut pos = HEADER as usize;
        for (&item, page) in &self.pages {
            if !definitions.contains(&item) {
                continue;
            }
            if complete {
                pos = page.offset as usize;
            }
            let end = pos + page.size as usize;
            let payload = bytes
                .get(pos..end)
                .ok_or_else(|| error("truncated installed definition page"))?;
            if page.digest != *blake3::hash(payload).as_bytes() {
                return Err(error(format!(
                    "invalid installed definition digest for {item:?}"
                )));
            }
            bodies.insert(item, payload);
            pos = end;
        }
        if !complete && pos != bytes.len() {
            return Err(error("unexpected bytes in installed definition pages"));
        }
        Ok(ModuleObject {
            bodies,
            source_map: SourceMap::default(),
        })
    }

    pub(super) fn decode(
        &self,
        id: HirItemId,
        encoded: &[u8],
        decompressor: &mut zstd::bulk::Decompressor<'_>,
    ) -> Result<ModuleBodies, LibraryHirImageError> {
        let size = self.pages[&id].uncompressed as usize;
        if encoded.len() == size {
            return decode_prepared_value(encoded);
        }
        let _lease = etas_utils::CompilerExecutor::current_budget()
            .map(|b| b.reserve_batch_for(etas_utils::compiler_memory::Owner::Sdk, size, 1));
        let payload = decompressor.decompress(encoded, size).map_err(error)?;
        if payload.len() != size {
            return Err(error("truncated decompressed definition page"));
        }
        decode_prepared_value(&payload)
    }
}

impl LibraryObjectIndex {
    pub fn has_definition_pages(&self) -> bool {
        self.pages.is_some()
    }

    /// Copy only demanded ranges. Adjacent definitions are read together.
    /// Module::selected verifies each digest before the data can be decoded.
    pub fn read_selected_definitions(
        &self,
        module: ModuleId,
        definitions: &BTreeSet<HirItemId>,
        mut file: impl Read + Seek,
    ) -> Result<Vec<u8>, LibraryHirImageError> {
        let directory = self
            .pages
            .as_ref()
            .and_then(|pages| pages.get(&module))
            .ok_or_else(|| error("missing installed module directory"))?;
        if file.seek(SeekFrom::End(0)).map_err(error)? != u64::from(directory.len) {
            return Err(error("inconsistent installed module length"));
        }
        let mut ranges = vec![0..HEADER];
        let mut bytes = HEADER as usize;
        for (item, page) in &directory.pages {
            if !definitions.contains(item) {
                continue;
            }
            bytes += page.size as usize;
            if let Some(last) = ranges.last_mut()
                && last.end == page.offset
            {
                last.end += page.size;
            } else {
                ranges.push(page.offset..page.offset + page.size);
            }
        }
        let mut result = vec![0; bytes];
        let mut used = 0;
        for range in ranges {
            file.seek(SeekFrom::Start(u64::from(range.start)))
                .map_err(error)?;
            let end = used + range.len();
            file.read_exact(&mut result[used..end]).map_err(error)?;
            used = end;
        }
        if result[..HEADER as usize] != module.0.to_le_bytes() {
            return Err(error("mismatched installed module identity"));
        }
        Ok(result)
    }
}
