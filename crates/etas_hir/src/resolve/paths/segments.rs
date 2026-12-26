//! A single name usually spans the whole path. Store that span once. Ordinary qualified
//! paths cover their first and last segments. Keep an explicit outer span and
//! authored spelling for expansions and aliases that need them.
use super::PathSegment;
use etas_core::Span;
use etas_syntax::ast;
use serde::{Serialize, Serializer};
use std::ops::Deref;

#[derive(Clone, PartialEq, Eq, etas_core::RetainedSize)]
pub struct PathSegments(Storage);

#[derive(Clone, Debug, PartialEq, Eq, etas_core::RetainedSize)]
enum Storage {
    One(PathSegment),
    Covered(Vec<PathSegment>),
    Full(Box<PathData>),
}

#[derive(Clone, Debug, PartialEq, Eq, etas_core::RetainedSize)]
pub(super) struct PathData {
    pub segments: Vec<PathSegment>,
    pub span: Span,
    pub authored: Option<Box<ast::Path>>,
}

impl PathSegments {
    pub(super) fn new(
        mut segments: Vec<PathSegment>,
        span: Span,
        authored: Option<Box<ast::Path>>,
    ) -> Self {
        if authored.is_none() && Self::segment_span(&segments) == Some(span) {
            if segments.len() == 1 {
                return Self(Storage::One(segments.pop().unwrap()));
            }
            return Self(Storage::Covered(segments));
        }
        Self(Storage::Full(Box::new(PathData {
            segments,
            span,
            authored,
        })))
    }

    fn segment_span(segments: &[PathSegment]) -> Option<Span> {
        Some(segments.first()?.span.cover(segments.last()?.span))
    }

    fn compact_full(&mut self) {
        let Storage::Full(full) = &mut self.0 else {
            return;
        };
        if full.authored.is_none() && Self::segment_span(&full.segments) == Some(full.span) {
            *self = Self::new(std::mem::take(&mut full.segments), full.span, None);
        }
    }

    pub fn as_slice(&self) -> &[PathSegment] {
        match &self.0 {
            Storage::One(segment) => std::slice::from_ref(segment),
            Storage::Covered(parts) => parts,
            Storage::Full(full) => &full.segments,
        }
    }

    pub(super) fn span(&self) -> Span {
        match &self.0 {
            Storage::One(segment) => segment.span,
            Storage::Covered(parts) => parts[0].span.cover(parts.last().unwrap().span),
            Storage::Full(full) => full.span,
        }
    }

    pub(super) fn authored(&self) -> Option<&ast::Path> {
        match &self.0 {
            Storage::One(_) | Storage::Covered(_) => None,
            Storage::Full(full) => full.authored.as_deref(),
        }
    }

    pub(super) fn take_authored(&mut self) -> Option<Box<ast::Path>> {
        match &mut self.0 {
            Storage::One(_) | Storage::Covered(_) => None,
            Storage::Full(full) => full.authored.take(),
        }
    }

    pub(super) fn push(
        &mut self,
        segment: PathSegment,
        span: Span,
        authored: Option<Box<ast::Path>>,
    ) {
        match &mut self.0 {
            Storage::One(first) => {
                *self = Self::new(vec![first.clone(), segment], span, authored);
            }
            Storage::Covered(parts) => {
                let covered = parts[0].span.cover(segment.span) == span && authored.is_none();
                parts.push(segment);
                if !covered {
                    *self = Self::new(std::mem::take(parts), span, authored);
                }
            }
            Storage::Full(full) => {
                full.segments.push(segment);
                full.span = span;
                full.authored = authored;
                self.compact_full();
            }
        }
    }

    pub(super) fn rename_root(&mut self, name: String) {
        match &mut self.0 {
            Storage::One(segment) => segment.name = name.into(),
            Storage::Covered(parts) => parts[0].name = name.into(),
            Storage::Full(full) => {
                if let Some(path) = &mut full.authored {
                    path.segments[0].text = name.clone();
                }
                full.segments[0].name = name.into();
                if full.authored.as_ref().is_some_and(|p| {
                    p.span == full.span && super::ResolvedPath::same_segments(p, &full.segments)
                }) {
                    full.authored = None;
                }
                self.compact_full();
            }
        }
    }
}
impl Deref for PathSegments {
    type Target = [PathSegment];
    fn deref(&self) -> &Self::Target {
        self.as_slice()
    }
}
impl<'a> IntoIterator for &'a PathSegments {
    type Item = &'a PathSegment;
    type IntoIter = std::slice::Iter<'a, PathSegment>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}
impl Serialize for PathSegments {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        self.as_slice().serialize(s)
    }
}

impl std::fmt::Debug for PathSegments {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(self.as_slice(), f)
    }
}
