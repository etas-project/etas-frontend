//! Compiler-service syntax archives preserve their original envelope and spans.
//! They are data for reparsing, never checked implementation evidence.
use super::*;
use serde::{Deserialize, Serialize};

#[derive(Serialize, Deserialize, Clone, Debug, etas_core::RetainedSize)]
struct SourceImage {
    id: SourceId,
    path: Option<std::path::PathBuf>,
    text: Arc<str>,
}
impl SourceImage {
    fn capture(source: &SourceFile) -> Self {
        Self {
            id: source.id,
            path: source.path.clone(),
            text: source.text.clone(),
        }
    }
    fn restore(self) -> SourceFile {
        SourceFile::new(self.id, self.path, self.text)
    }
}
#[derive(Serialize, Deserialize, Clone, Debug, etas_core::RetainedSize)]
enum Payload {
    Source {
        source: SourceImage,
        item: usize,
        member: Option<usize>,
    },
    Fragment(SourceImage),
    Retained {
        source: SourceImage,
        origin: retained::RetainedBodyOrigin,
    },
}
#[derive(Serialize, Deserialize, Clone, Debug, etas_core::RetainedSize)]
pub(crate) struct NativeSyntaxImage {
    source: CodeFingerprint,
    content: CodeFingerprint,
    payload: Payload,
}
impl NativeCodeSyntaxOperations {
    pub(crate) fn archive_body(
        &self,
        body: &SyntaxBlockRef,
    ) -> Result<NativeSyntaxImage, SyntaxOperationError> {
        let lease = self.resolve(body)?;
        let payload = match &lease.0.syntax {
            NativeSyntaxPayload::Source(syntax) => {
                let selection = syntax.selection();
                Payload::Source {
                    source: SourceImage::capture(syntax.source()),
                    item: selection.item,
                    member: selection.impl_member,
                }
            }
            NativeSyntaxPayload::Fragment(syntax) => {
                Payload::Fragment(SourceImage::capture(syntax.source()))
            }
            NativeSyntaxPayload::Retained { syntax, origin } => Payload::Retained {
                source: SourceImage::capture(syntax.source()),
                origin: origin.clone(),
            },
        };
        Ok(NativeSyntaxImage {
            source: body.identity().source(),
            content: body.identity().content(),
            payload,
        })
    }
    pub(crate) fn restore_body_image(
        &self,
        image: NativeSyntaxImage,
    ) -> Result<SyntaxBlockRef, SyntaxOperationError> {
        let identity = SyntaxIdentity::new(image.source, image.content);
        let syntax = match image.payload {
            Payload::Source {
                source,
                item,
                member,
            } => {
                let source = Arc::new(source.restore());
                let parsed = Arc::new(etas_syntax::parse_program(source.as_ref().clone()));
                NativeSyntaxPayload::Source(
                    SourceBodySyntax::new(
                        source,
                        parsed,
                        ProgramBodySelection {
                            item,
                            impl_member: member,
                        },
                        self.limits.parse,
                    )
                    .map_err(retained_body_error)?,
                )
            }
            Payload::Fragment(source) => NativeSyntaxPayload::Fragment(
                BodySyntax::parse(source.restore())
                    .map_err(|_| retained::invalid("archived body has invalid syntax"))?,
            ),
            Payload::Retained { source, origin } => {
                let form = retained::fragment_form(origin.form);
                let syntax = etas_syntax::RetainedBodyFragment::parse_controlled(
                    source.restore(),
                    form,
                    self.limits.parse,
                    &|| Ok::<_, std::convert::Infallible>(()),
                )
                .map_err(|_| retained::invalid("archived retained body has invalid syntax"))?;
                NativeSyntaxPayload::Retained { syntax, origin }
            }
        };
        self.publish(identity, syntax)
    }
}
