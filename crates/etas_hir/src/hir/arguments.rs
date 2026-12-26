//! Source calls own their arguments. Loaded expression pages share an operand
//! array; a suspended call keeps its range alive independently of the program.
use super::HirArg;
use etas_core::memory::{MemoryVisitor, RetainedSize};
use serde::{
    Deserialize, Deserializer, Serialize, Serializer,
    de::{SeqAccess, Visitor},
};
use std::{
    cell::RefCell,
    fmt,
    ops::{Deref, DerefMut},
    sync::{Arc, OnceLock},
};

#[derive(Clone, Default)]
pub struct HirArguments {
    block: Option<Arc<ArgumentBlock>>,
    first: u32,
    count: u32,
}

enum ArgumentBlock {
    Source(Arc<[HirArg]>),
    Image(OnceLock<Box<[HirArg]>>),
}

impl HirArguments {
    pub fn as_slice(&self) -> &[HirArg] {
        match self.block.as_deref() {
            None => &[],
            Some(ArgumentBlock::Source(args)) => args,
            Some(ArgumentBlock::Image(rows)) => {
                let first = self.first as usize;
                &rows.get().expect("decoded argument block")[first..first + self.count as usize]
            }
        }
    }

    /// Obtain an independently owned slice for clients that require an Arc slice.
    /// Interpreter continuations clone the indexed handle itself.
    pub fn shared(&self) -> Arc<[HirArg]> {
        match self.block.as_deref() {
            Some(ArgumentBlock::Source(args)) => args.clone(),
            _ => Arc::from(self.as_slice()),
        }
    }
}

impl From<Arc<[HirArg]>> for HirArguments {
    fn from(args: Arc<[HirArg]>) -> Self {
        if args.is_empty() {
            return Self::default();
        }
        Self {
            block: Some(Arc::new(ArgumentBlock::Source(args))),
            first: 0,
            count: 0,
        }
    }
}
impl From<Vec<HirArg>> for HirArguments {
    fn from(values: Vec<HirArg>) -> Self {
        if values.is_empty() {
            Self::default()
        } else {
            Self::from(Arc::<[HirArg]>::from(values))
        }
    }
}
impl FromIterator<HirArg> for HirArguments {
    fn from_iter<I: IntoIterator<Item = HirArg>>(iter: I) -> Self {
        Self::from(iter.into_iter().collect::<Vec<_>>())
    }
}
impl Deref for HirArguments {
    type Target = [HirArg];
    fn deref(&self) -> &[HirArg] {
        self.as_slice()
    }
}
impl DerefMut for HirArguments {
    fn deref_mut(&mut self) -> &mut [HirArg] {
        if self.block.is_none() {
            return &mut [];
        }
        if !matches!(
            self.block.as_mut().and_then(Arc::get_mut),
            Some(ArgumentBlock::Source(_))
        ) {
            *self = Self::from(self.as_slice().to_vec());
        }
        let Some(ArgumentBlock::Source(rows)) = self.block.as_mut().and_then(Arc::get_mut) else {
            unreachable!()
        };
        Arc::make_mut(rows)
    }
}
impl fmt::Debug for HirArguments {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.as_slice().fmt(f)
    }
}
impl<'a> IntoIterator for &'a HirArguments {
    type Item = &'a HirArg;
    type IntoIter = std::slice::Iter<'a, HirArg>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}
impl RetainedSize for ArgumentBlock {
    fn visit_retained<'a>(&'a self, v: &mut MemoryVisitor<'a>) {
        match self {
            Self::Source(rows) => rows.visit_retained(v),
            Self::Image(block) => {
                if let Some(rows) = block.get() {
                    rows.visit_retained(v)
                }
            }
        }
    }
}
impl RetainedSize for HirArguments {
    fn visit_retained<'a>(&'a self, v: &mut MemoryVisitor<'a>) {
        self.block.visit_retained(v);
    }
}
impl Serialize for HirArguments {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        self.as_slice().serialize(s)
    }
}

#[derive(Default)]
struct BlockReader {
    block: Option<Arc<ArgumentBlock>>,
    rows: Vec<HirArg>,
}
thread_local! {
    static READER: RefCell<Option<BlockReader>> = const { RefCell::new(None) };
}

/// Installed page deserialization may nest while decoding a checked table.
pub(crate) struct OperandScope(Option<BlockReader>);

impl OperandScope {
    #[inline(never)]
    pub(crate) fn enter() -> Self {
        Self(READER.replace(Some(BlockReader::default())))
    }
}
impl Drop for OperandScope {
    #[inline(never)]
    fn drop(&mut self) {
        if let Some(BlockReader {
            block: Some(owner),
            rows,
        }) = READER.replace(self.0.take())
        {
            let ArgumentBlock::Image(data) = owner.as_ref() else {
                unreachable!()
            };
            let _ = data.set(rows.into_boxed_slice());
        }
    }
}

impl<'de> Deserialize<'de> for HirArguments {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        struct Arguments;
        impl<'de> Visitor<'de> for Arguments {
            type Value = HirArguments;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("call arguments in evaluation order")
            }
            fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
                let Some(first) = seq.next_element::<HirArg>()? else {
                    return Ok(HirArguments::default());
                };
                READER.with_borrow_mut(|reader| {
                    if let Some(r) = reader {
                        let start = r.rows.len();
                        r.rows.push(first);
                        while let Some(arg) = seq.next_element()? {
                            r.rows.push(arg);
                        }
                        let first = u32::try_from(start).map_err(serde::de::Error::custom)?;
                        let count = u32::try_from(r.rows.len() - start)
                            .map_err(serde::de::Error::custom)?;
                        let owner = r
                            .block
                            .get_or_insert_with(|| Arc::new(ArgumentBlock::Image(OnceLock::new())));
                        Ok(HirArguments {
                            block: Some(owner.clone()),
                            first,
                            count,
                        })
                    } else {
                        let mut rows = vec![first];
                        while let Some(arg) = seq.next_element()? {
                            rows.push(arg);
                        }
                        Ok(rows.into())
                    }
                })
            }
        }
        d.deserialize_seq(Arguments)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::HirExprId;

    #[test]
    fn decoded_calls_share_a_block_and_modify_only_their_own_slice() {
        let arg = |id| HirArg::Positional(HirExprId(id));
        let calls = [vec![arg(9), arg(4)], vec![], vec![arg(3)]];
        let format = bincode::config::standard();
        let wire = bincode::serde::encode_to_vec(&calls, format).unwrap();
        let (mut decoded, _): ([HirArguments; 3], _) = {
            let _scope = OperandScope::enter();
            bincode::serde::decode_from_slice(&wire, format).unwrap()
        };
        assert!(Arc::ptr_eq(
            decoded[0].block.as_ref().unwrap(),
            decoded[2].block.as_ref().unwrap()
        ));
        assert_eq!(
            bincode::serde::encode_to_vec(&decoded, format).unwrap(),
            wire
        );
        let suspended = decoded[0].clone();
        decoded[0][0] = arg(7);
        assert!(matches!(suspended[0], HirArg::Positional(HirExprId(9))));
        assert!(matches!(decoded[2][0], HirArg::Positional(HirExprId(3))));
    }
}
