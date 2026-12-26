//! Immutable, independently compressed pages of runtime layout records.
//! The program owns the archive. Concurrent calls materialize each touched page once.
use serde::{Deserialize, Serialize, de::DeserializeOwned};
use std::sync::OnceLock;

const DEFAULT_PAGE: usize = 64;
// Tiny rows already benefit from the outer entry frame. A zero decoded length
// identifies inline bytes, so decoding them needs no second zstd context.
const INLINE_BYTES: usize = 1024;
const MAX_BYTES: usize = 512 * 1024 * 1024;

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(bound = "")]
pub struct PagedTable<T, const PAGE: usize = DEFAULT_PAGE> {
    pages: Vec<Page<T>>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(bound = "")]
struct Page<T> {
    raw_len: u32,
    data: ByteBuffer,
    #[serde(skip)]
    decoded: OnceLock<Option<Box<[T]>>>,
}

impl<T: Serialize, const PAGE: usize> PagedTable<T, PAGE> {
    pub fn encode<'a>(mut rows: impl ExactSizeIterator<Item = &'a T>) -> Result<Self, String>
    where
        T: 'a,
    {
        let mut pages = Vec::with_capacity(rows.len().div_ceil(PAGE));
        let mut compressor = None;
        let mut batch = Vec::with_capacity(PAGE);
        let mut raw = Vec::new();
        while rows.len() > 0 {
            batch.clear();
            batch.extend(rows.by_ref().take(PAGE));
            raw.clear();
            crate::with_hir_image_mode(crate::HirImageMode::Compiler, || {
                bincode::serde::encode_into_std_write(&batch, &mut raw, bincode::config::standard())
            })
            .map_err(|e| e.to_string())?;
            if raw.len() > MAX_BYTES {
                return Err("runtime layout page exceeds the artifact size limit".into());
            }
            let (raw_len, data) = if raw.len() <= INLINE_BYTES {
                (0, raw.clone())
            } else {
                let compressor = match &mut compressor {
                    Some(c) => c,
                    None => compressor
                        .insert(zstd::bulk::Compressor::new(1).map_err(|e| e.to_string())?),
                };
                (
                    raw.len() as u32,
                    compressor.compress(&raw).map_err(|e| e.to_string())?,
                )
            };
            pages.push(Page {
                raw_len,
                data: ByteBuffer(data),
                decoded: OnceLock::new(),
            });
        }
        Ok(Self { pages })
    }
}

/// A traversal visits independent zstd frames. Keep the scratch space local
/// to the traversal, including when decoding a row recursively loads a table.
#[derive(Default)]
struct PageDecoder {
    context: Option<zstd::bulk::Decompressor<'static>>,
    raw: Vec<u8>,
}

impl PageDecoder {
    fn unpack(&mut self, data: &[u8], len: usize) -> Option<&[u8]> {
        if len > MAX_BYTES {
            return None;
        }
        if self.context.is_none() {
            self.context = Some(zstd::bulk::Decompressor::new().ok()?);
        }
        if self.raw.len() < len {
            self.raw.resize(len, 0);
        }
        // The last page can be shorter than earlier pages. Keep the checked
        // output bound independent of the reusable buffer's capacity.
        let size = self
            .context
            .as_mut()?
            .decompress_to_buffer(data, &mut self.raw[..len])
            .ok()?;
        (size == len).then_some(&self.raw[..len])
    }
}

impl<T: DeserializeOwned> Page<T> {
    fn decode<const PAGE: usize>(&self, decoder: &mut PageDecoder) -> Option<Box<[T]>> {
        let raw = match self.raw_len {
            0 if self.data.0.len() <= INLINE_BYTES => self.data.0.as_slice(),
            0 => return None,
            len => decoder.unpack(&self.data.0, len as usize)?,
        };
        let (values, used): (Box<[T]>, _) =
            crate::with_hir_image_mode(crate::HirImageMode::Compiler, || {
                let _operands = crate::hir::arguments::OperandScope::enter();
                bincode::serde::decode_from_slice(
                    raw,
                    bincode::config::standard().with_limit::<MAX_BYTES>(),
                )
            })
            .ok()?;
        (used == raw.len() && values.len() <= PAGE).then_some(values)
    }
}

impl<T: DeserializeOwned, const PAGE: usize> PagedTable<T, PAGE> {
    pub fn get(&self, slot: usize) -> Option<&T> {
        self.page(slot / PAGE)?.get(slot % PAGE)
    }

    pub(crate) fn page(&self, index: usize) -> Option<&[T]> {
        let page = self.pages.get(index)?;
        page.decoded
            .get_or_init(|| page.decode::<PAGE>(&mut PageDecoder::default()))
            .as_deref()
    }

    // Arenas also provide infallible indexing and iteration. Validate their
    // pages at the load boundary. Keep a single small page so the first lookup
    // can reuse the rows already decoded by validation.
    pub(crate) fn validate(&self, valid: impl Fn(usize, &[T]) -> bool) -> Option<usize> {
        if let [page] = self.pages.as_slice()
            && page.raw_len == 0
        {
            let rows = self.page(0)?;
            return (!rows.is_empty() && valid(0, rows)).then_some(rows.len());
        }
        let mut decoder = PageDecoder::default();
        let mut len = 0usize;
        for (i, page) in self.pages.iter().enumerate() {
            let values = page.decode::<PAGE>(&mut decoder)?;
            let count = values.len();
            if !valid(i, &values) {
                return None;
            }
            if count == 0 || (i + 1 < self.pages.len() && count != PAGE) {
                return None;
            }
            len = len.checked_add(count)?;
        }
        Some(len)
    }

    /// Consume decoded pages in order. All non-final pages have the wire width.
    pub fn into_pages(self) -> impl ExactSizeIterator<Item = Option<Box<[T]>>> {
        let count = self.pages.len();
        let mut decoder = PageDecoder::default();
        self.pages.into_iter().enumerate().map(move |(i, page)| {
            let rows = page.decode::<PAGE>(&mut decoder)?;
            (!rows.is_empty() && (i + 1 == count || rows.len() == PAGE)).then_some(rows)
        })
    }

    /// Validate and consume the ordered rows without decoding their pages twice.
    pub(crate) fn into_checked_rows(self, valid: impl Fn(usize, &[T]) -> bool) -> Option<Vec<T>> {
        let pages = self.into_pages();
        let count = pages.len();
        let mut rows = Vec::new();
        for (i, page) in pages.enumerate() {
            let values = page?;
            if !valid(i, &values) {
                return None;
            }
            if i == 0 {
                rows.reserve_exact(count.checked_mul(values.len())?);
            }
            rows.extend(Vec::from(values));
        }
        Some(rows)
    }

    pub(crate) fn into_vec(self) -> Vec<T> {
        let mut values = Vec::new();
        let mut decoder = PageDecoder::default();
        for mut page in self.pages {
            let nodes = page
                .decoded
                .take()
                .unwrap_or_else(|| page.decode::<PAGE>(&mut decoder))
                .expect("validated HIR arena");
            values.extend(Vec::from(nodes));
        }
        values
    }
}

impl<T, const PAGE: usize> PagedTable<T, PAGE> {
    pub fn backing_bytes(&self) -> usize {
        self.pages.capacity() * std::mem::size_of::<Page<T>>()
            + self
                .pages
                .iter()
                .map(|page| {
                    page.data.0.capacity()
                        + page
                            .decoded
                            .get()
                            .and_then(Option::as_ref)
                            .map_or(0, |v| std::mem::size_of_val(&**v))
                })
                .sum::<usize>()
    }
}

/// Byte-buffer encoding lets the SDK decoder copy the records without visiting
/// every byte as a serde sequence element.
#[derive(Clone, Debug)]
struct ByteBuffer(Vec<u8>);
impl serde::Serialize for ByteBuffer {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_bytes(&self.0)
    }
}
impl<'de> serde::Deserialize<'de> for ByteBuffer {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct Bytes;
        impl<'de> serde::de::Visitor<'de> for Bytes {
            type Value = ByteBuffer;
            fn expecting(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                out.write_str("encoded ABI records")
            }
            fn visit_bytes<E: serde::de::Error>(self, bytes: &[u8]) -> Result<Self::Value, E> {
                Ok(ByteBuffer(bytes.to_vec()))
            }
            fn visit_byte_buf<E: serde::de::Error>(self, bytes: Vec<u8>) -> Result<Self::Value, E> {
                Ok(ByteBuffer(bytes))
            }
            fn visit_seq<A: serde::de::SeqAccess<'de>>(
                self,
                mut input: A,
            ) -> Result<Self::Value, A::Error> {
                let mut bytes = Vec::with_capacity(input.size_hint().unwrap_or(0));
                while let Some(byte) = input.next_element()? {
                    bytes.push(byte);
                }
                Ok(ByteBuffer(bytes))
            }
        }
        deserializer.deserialize_byte_buf(Bytes)
    }
}

impl<T: etas_core::memory::RetainedSize> etas_core::memory::RetainedSize for Page<T> {
    fn visit_retained<'a>(&'a self, visitor: &mut etas_core::memory::MemoryVisitor<'a>) {
        self.data.0.visit_retained(visitor);
        if let Some(Some(values)) = self.decoded.get() {
            values.visit_retained(visitor);
        }
    }
}

impl<T: etas_core::memory::RetainedSize, const PAGE: usize> etas_core::memory::RetainedSize
    for PagedTable<T, PAGE>
{
    fn visit_retained<'a>(&'a self, visitor: &mut etas_core::memory::MemoryVisitor<'a>) {
        self.pages.visit_retained(visitor);
    }
}
