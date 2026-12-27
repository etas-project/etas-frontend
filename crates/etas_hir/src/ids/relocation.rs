//! Typed relocation during decoding of a verified incremental record. Only
//! HIR expression references and source anchors participate. In particular,
//! an equal integer in an external graph or a TypeId is never rewritten.
use etas_core::{Span, TextSize};
use serde::{Deserialize, Deserializer, de::Error};
use std::{cell::RefCell, collections::BTreeMap};

#[derive(
    Clone,
    Copy,
    Debug,
    PartialEq,
    Eq,
    PartialOrd,
    Ord,
    Hash,
    serde::Serialize,
    etas_core::RetainedSize,
)]
#[serde(transparent)]
pub struct HirExprId(pub u32);

impl HirExprId {
    pub fn index(self) -> usize {
        self.0 as usize
    }
}
impl etas_core::Idx for HirExprId {
    fn from_u32(value: u32) -> Self {
        Self(value)
    }
    fn into_usize(self) -> usize {
        self.index()
    }
}
impl From<u32> for HirExprId {
    fn from(value: u32) -> Self {
        Self(value)
    }
}
impl From<HirExprId> for usize {
    fn from(value: HirExprId) -> Self {
        value.index()
    }
}

/// Only changed files need anchor tables. The two sides of a token boundary
/// are distinct, since whitespace can be inserted between adjacent tokens.
#[derive(Default)]
pub struct RevisionRelocation {
    pub expressions: Vec<HirExprId>,
    pub anchors: BTreeMap<u32, BTreeMap<(u32, bool), u32>>,
    pub types_changed: bool,
}

thread_local! {
    static ACTIVE: RefCell<Option<RevisionRelocation>> = const { RefCell::new(None) };
}

impl RevisionRelocation {
    /// Derived identities may include spans, expression IDs and local type IDs.
    pub fn changes_identity() -> bool {
        ACTIVE.with_borrow(|map| {
            map.as_ref().is_some_and(|map| {
                map.types_changed || !map.expressions.is_empty() || !map.anchors.is_empty()
            })
        })
    }

    /// Scope the relocation to this decoder, restoring the prior binding on
    /// both ordinary and unwinding exits. There is no process-wide ID map.
    pub fn decode<T>(self, read: impl FnOnce() -> T) -> T {
        struct Restore(Option<RevisionRelocation>);
        impl Drop for Restore {
            fn drop(&mut self) {
                ACTIVE.set(self.0.take());
            }
        }
        let _guard = Restore(ACTIVE.replace(Some(self)));
        read()
    }
}

impl<'de> Deserialize<'de> for HirExprId {
    fn deserialize<D: Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        let raw = u32::deserialize(decoder)?;
        ACTIVE.with_borrow(|map| match map {
            Some(map) if !map.expressions.is_empty() => map
                .expressions
                .get(raw as usize)
                .copied()
                .ok_or_else(|| D::Error::custom("unbound revision expression")),
            _ => Ok(Self(raw)),
        })
    }
}

pub fn deserialize_revision_span<'de, D: Deserializer<'de>>(decoder: D) -> Result<Span, D::Error> {
    let mut span = Span::deserialize(decoder)?;
    ACTIVE.with_borrow(|map| {
        if let Some(points) = map.as_ref().and_then(|map| map.anchors.get(&span.source.0)) {
            let point = |n: TextSize, end: bool| {
                points
                    .get(&(n.0, end))
                    .copied()
                    .map(TextSize)
                    .ok_or_else(|| D::Error::custom("unbound revision anchor"))
            };
            let empty = span.range.start == span.range.end;
            span.range.start = point(span.range.start, false)?;
            span.range.end = if empty {
                span.range.start
            } else {
                point(span.range.end, true)?
            };
        }
        Ok(span)
    })
}
