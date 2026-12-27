//! Preserve the published path wire shape while storing common path segments once.
use super::{PathSegment, ResolveResult, ResolvedPath, ast};
use etas_core::Span;
use serde::{Deserialize, Serialize, Serializer, ser::SerializeStruct};

#[derive(Serialize)]
struct Name<'a> {
    text: &'a str,
    span: Span,
}

struct Names<'a>(&'a [PathSegment]);
impl Serialize for Names<'_> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_seq(self.0.iter().map(|s| Name {
            text: &s.name,
            span: s.span,
        }))
    }
}

// Keep the HIR contract independent of syntax-only fields such as Path::member.
#[derive(Serialize, Deserialize)]
#[serde(rename = "Path")]
struct SyntaxPath<T> {
    segments: T,
    span: Span,
}

impl Serialize for ResolvedPath {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut output = serializer.serialize_struct("ResolvedPath", 4)?;
        if let Some(path) = self.segments.authored() {
            output.serialize_field(
                "syntax_path",
                &SyntaxPath {
                    segments: &path.segments,
                    span: path.span,
                },
            )?;
        } else {
            output.serialize_field(
                "syntax_path",
                &SyntaxPath {
                    segments: Names(&self.segments),
                    span: self.span(),
                },
            )?;
        }
        output.serialize_field("segments", &self.segments)?;
        output.serialize_field("resolution", &self.resolution)?;
        output.serialize_field("span", &self.span())?;
        output.end()
    }
}

impl<'de> Deserialize<'de> for ResolvedPath {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        #[derive(Deserialize)]
        #[serde(rename = "ResolvedPath")]
        struct Stored {
            syntax_path: SyntaxPath<Vec<ast::Name>>,
            segments: Vec<PathSegment>,
            resolution: ResolveResult,
            span: Span,
        }
        let value = Stored::deserialize(deserializer)?;
        Ok(Self::new(
            &ast::Path {
                segments: value.syntax_path.segments,
                span: value.syntax_path.span,
                member: false,
            },
            value.segments,
            value.resolution,
            value.span,
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use etas_core::{SourceId, TextRange, TextSize};

    #[test]
    fn compact_paths_preserve_legacy_wire_and_authored_namespace_names() {
        #[derive(Serialize, Deserialize)]
        struct LegacyPath {
            syntax_path: SyntaxPath<Vec<ast::Name>>,
            segments: Vec<PathSegment>,
            resolution: ResolveResult,
            span: Span,
        }
        let span = Span::new(SourceId(1), TextRange::new(TextSize(0), TextSize(6)));
        let syntax = ast::Path {
            member: false,
            segments: vec![ast::Name {
                text: "widget".into(),
                span,
            }],
            span,
        };
        for names in [vec!["widget"], vec!["company", "widget"], vec!["candidate"]] {
            let legacy = LegacyPath {
                syntax_path: SyntaxPath {
                    segments: syntax.segments.clone(),
                    span,
                },
                segments: names
                    .iter()
                    .map(|name| PathSegment {
                        name: (*name).into(),
                        span,
                    })
                    .collect(),
                resolution: ResolveResult::Unresolved,
                span,
            };
            let wire = bincode::serde::encode_to_vec(&legacy, bincode::config::standard()).unwrap();
            let (mut path, used): (ResolvedPath, _) =
                bincode::serde::decode_from_slice(&wire, bincode::config::standard()).unwrap();
            assert_eq!(used, wire.len());
            assert_eq!(path.source_text(), "widget");
            assert_eq!(path.segments.as_slice(), legacy.segments);
            assert_eq!(path.syntax_path(), syntax);
            assert_eq!(
                bincode::serde::encode_to_vec(&path, bincode::config::standard()).unwrap(),
                wire
            );
            path.rename_root("renamed".into());
            let updated =
                bincode::serde::encode_to_vec(&path, bincode::config::standard()).unwrap();
            let (restored, _): (ResolvedPath, _) =
                bincode::serde::decode_from_slice(&updated, bincode::config::standard()).unwrap();
            assert_eq!(restored, path);
        }
    }
}
