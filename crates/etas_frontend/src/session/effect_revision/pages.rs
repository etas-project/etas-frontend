//! Independent Zstd frames with per-frame integrity checks. Bincode sees a
//! continuous stream, so a large summary can span frames without losing its
//! shared rows or trace DAG. Only one expanded frame is live at a time.
use bincode::{
    de::read::Reader,
    enc::write::Writer,
    error::{DecodeError, EncodeError},
};
use etas_utils::{CompilerExecutor, MemoryLease, compiler_memory};
use serde::{Serialize, de::DeserializeOwned};

use super::EFFECT_BUDGET;

const VERSION: &[u8] = b"ETASeff2";
const MAX_EXPANDED: usize = 64 << 20;
const MAX_PAGE: usize = 1 << 20;
const MIN_PAGE: usize = 256 << 10;
const HEADER: usize = 4 + 32;

struct Encoder {
    codec: zstd::bulk::Compressor<'static>,
    raw: Vec<u8>,
    output: Vec<u8>,
    expanded: usize,
    _lease: Option<MemoryLease>,
}

impl Encoder {
    fn flush(&mut self) -> Option<()> {
        if self.raw.is_empty() {
            return Some(());
        }
        let _stage = compiler_memory::stage("effects.cache.compress");
        self.expanded += self.raw.len();
        let header = self.output.len();
        let start = header + HEADER;
        let bound = (start + zstd::zstd_safe::compress_bound(self.raw.len())).min(EFFECT_BUDGET);
        if self.expanded > MAX_EXPANDED || start >= bound {
            return None;
        }
        // Write into the final immutable segment, without another encoded
        // page buffer. The segment has its own fixed on-disk size budget.
        self.output.resize(bound, 0);
        let len = self
            .codec
            .compress_to_buffer(&self.raw, &mut self.output[start..])
            .ok()?;
        self.output.truncate(start + len);
        let digest = blake3::hash(&self.output[start..]);
        self.output[header..header + 4].copy_from_slice(&(len as u32).to_le_bytes());
        self.output[header + 4..start].copy_from_slice(digest.as_bytes());
        self.raw.clear();
        Some(())
    }
}

impl Writer for Encoder {
    #[inline]
    fn write(&mut self, mut bytes: &[u8]) -> Result<(), EncodeError> {
        while !bytes.is_empty() {
            if self.raw.len() == self.raw.capacity() {
                self.flush().ok_or(EncodeError::UnexpectedEnd)?;
            }
            let n = bytes.len().min(self.raw.capacity() - self.raw.len());
            self.raw.extend_from_slice(&bytes[..n]);
            bytes = &bytes[n..];
        }
        Ok(())
    }
}

pub(super) fn append(output: Vec<u8>, value: impl Serialize) -> Option<Vec<u8>> {
    let budget = CompilerExecutor::current_budget();
    let size = budget
        .as_ref()
        .map_or(MAX_PAGE, |b| b.available().clamp(MIN_PAGE, MAX_PAGE));
    let lease = budget.map(|b| b.reserve_page_for(etas_utils::compiler_memory::Owner::Cache, size));
    let mut writer = Encoder {
        codec: zstd::bulk::Compressor::new(3).ok()?,
        raw: Vec::with_capacity(size),
        output,
        expanded: 0,
        _lease: lease,
    };
    writer.output.extend_from_slice(VERSION);
    let _stage = compiler_memory::stage("effects.cache.serialize");
    bincode::serde::encode_into_writer(value, &mut writer, bincode::config::standard()).ok()?;
    writer.flush()?;
    compiler_memory::count(
        "effects.cache.encode_workspace_bytes",
        writer.raw.capacity(),
    );
    compiler_memory::count("effects.cache.encode_expanded_bytes", writer.expanded);
    Some(writer.output)
}

struct Decoder<'a> {
    codec: zstd::bulk::Decompressor<'static>,
    input: &'a [u8],
    page: Vec<u8>,
    offset: usize,
    expanded: usize,
    _lease: Option<MemoryLease>,
}

impl Decoder<'_> {
    fn refill(&mut self) -> Option<()> {
        let _stage = compiler_memory::stage("effects.cache.decompress");
        let (header, input) = self.input.split_at_checked(HEADER)?;
        let len = u32::from_le_bytes(header[..4].try_into().ok()?) as usize;
        let (frame, rest) = input.split_at_checked(len)?;
        if blake3::hash(frame).as_bytes() != &header[4..] {
            return None;
        }
        let size = usize::try_from(zstd::zstd_safe::get_frame_content_size(frame).ok()??).ok()?;
        if !(1..=MAX_PAGE).contains(&size) || size > MAX_EXPANDED - self.expanded {
            return None;
        }
        if self.page.capacity() < size {
            self.page = Vec::new();
            self._lease = None;
            self._lease = CompilerExecutor::current_budget()
                .map(|b| b.reserve_page_for(etas_utils::compiler_memory::Owner::Cache, size));
            self.page = Vec::with_capacity(size);
        }
        self.page.clear();
        if self
            .codec
            .decompress_to_buffer(frame, &mut self.page)
            .ok()?
            != size
        {
            return None;
        }
        self.input = rest;
        self.offset = 0;
        self.expanded += size;
        Some(())
    }
}

impl Reader for Decoder<'_> {
    #[inline]
    fn read(&mut self, mut out: &mut [u8]) -> Result<(), DecodeError> {
        while !out.is_empty() {
            if self.offset == self.page.len() {
                self.refill()
                    .ok_or(DecodeError::Other("invalid Effect page"))?;
            }
            let n = out.len().min(self.page.len() - self.offset);
            out[..n].copy_from_slice(&self.page[self.offset..self.offset + n]);
            self.offset += n;
            out = &mut out[n..];
        }
        Ok(())
    }

    #[inline]
    fn peek_read(&mut self, n: usize) -> Option<&[u8]> {
        self.page[self.offset..].get(..n)
    }

    #[inline]
    fn consume(&mut self, n: usize) {
        self.offset += n;
    }
}

pub(super) fn decode<T: DeserializeOwned>(bytes: &[u8]) -> Option<T> {
    let _stage = compiler_memory::stage("effects.cache.deserialize");
    let mut reader = Decoder {
        codec: zstd::bulk::Decompressor::new().ok()?,
        input: bytes.strip_prefix(VERSION)?,
        page: Vec::new(),
        offset: 0,
        expanded: 0,
        _lease: None,
    };
    // Bincode charges decoded primitives in addition to their varint bytes.
    let value = bincode::serde::decode_from_reader(
        &mut reader,
        bincode::config::standard().with_limit::<{ 2 * MAX_EXPANDED }>(),
    )
    .ok()?;
    compiler_memory::count(
        "effects.cache.decode_workspace_bytes",
        reader.page.capacity(),
    );
    compiler_memory::count("effects.cache.decode_expanded_bytes", reader.expanded);
    (reader.input.is_empty() && reader.offset == reader.page.len()).then_some(value)
}
