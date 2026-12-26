//! Keep the checked HIR wire fields and their order independent of the in-memory operands.
use super::*;
use serde::{Deserialize, ser::SerializeStruct};

pub(super) fn serialize<S: serde::Serializer>(
    receiver: &HirExprId,
    selection: &HirSpecMethodTypes,
    method: &HirMethodName,
    args: &HirArguments,
    span: &Span,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    let mut record = serializer.serialize_struct("SpecMethodCall", 7)?;
    record.serialize_field("receiver", receiver)?;
    record.serialize_field("spec_path", &selection.spec_path)?;
    record.serialize_field("spec_args", &selection.spec_args)?;
    record.serialize_field("method", method)?;
    record.serialize_field("generic_args", &selection.generic_args)?;
    record.serialize_field("args", args)?;
    record.serialize_field("span", span)?;
    record.end()
}
type Operands = (
    HirExprId,
    Box<HirSpecMethodTypes>,
    HirMethodName,
    HirArguments,
    Span,
);
pub(super) fn deserialize<'de, D: serde::Deserializer<'de>>(d: D) -> Result<Operands, D::Error> {
    #[derive(Deserialize)]
    struct Fields {
        receiver: HirExprId,
        spec_path: ResolvedPath,
        spec_args: crate::CompactSlice<HirTypeId>,
        method: HirMethodName,
        generic_args: crate::CompactSlice<HirGenericArg>,
        args: HirArguments,
        span: Span,
    }
    let f = Fields::deserialize(d)?;
    let types = HirSpecMethodTypes {
        spec_path: f.spec_path,
        spec_args: f.spec_args,
        generic_args: f.generic_args,
    };
    Ok((f.receiver, Box::new(types), f.method, f.args, f.span))
}
