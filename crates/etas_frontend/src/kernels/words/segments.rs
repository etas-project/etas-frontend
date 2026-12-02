use super::*;

// A chain of modular add / XOR-rotate pairs needs one dispatch for the
// entire run. Its SSA destinations (including intermediate results) stay live.
#[derive(Clone, Debug, etas_core::RetainedSize, Serialize, Deserialize)]
pub enum Segment {
    Scalar {
        start: Reg,
        ops: Vec<Op>,
    },
    AddRotates {
        start: Reg,
        groups: Vec<AddRotateGroup>,
    },
}

#[derive(Clone, Debug, etas_core::RetainedSize, Serialize, Deserialize)]
pub struct AddRotateGroup {
    pub left: Reg,
    pub right: Reg,
    pub extra: Reg,
    pub xor1: Reg,
    pub add: Reg,
    pub xor2: Reg,
    pub shift1: u32,
    pub shift2: u32,
}
impl AddRotateGroup {
    fn select(ops: &[Op], i: usize) -> Option<Self> {
        let [
            Op::WrapAdd3(left, right, extra),
            Op::XorRotate(a, b, shift1),
            Op::WrapAdd(c, d),
            Op::XorRotate(e, f, shift2),
        ] = *ops.get(i..i + 4)?
        else {
            return None;
        };
        let other = |a, b, dest| {
            if a == dest {
                Some(b)
            } else if b == dest {
                Some(a)
            } else {
                None
            }
        };
        let first = i as Reg;
        Some(Self {
            left,
            right,
            extra,
            xor1: other(a, b, first)?,
            add: other(c, d, first + 1)?,
            xor2: other(e, f, first + 2)?,
            shift1,
            shift2,
        })
    }
}
pub(super) fn segments(ops: &[Op]) -> Vec<Segment> {
    let mut segments = Vec::new();
    let mut i = 0;
    while i < ops.len() {
        let start = i as Reg;
        if let Some(group) = AddRotateGroup::select(ops, i) {
            let mut groups = vec![group];
            i += 4;
            while let Some(next) = AddRotateGroup::select(ops, i) {
                groups.push(next);
                i += 4;
            }
            segments.push(Segment::AddRotates { start, groups });
        } else {
            i += 1;
            while i < ops.len() && AddRotateGroup::select(ops, i).is_none() {
                i += 1;
            }
            segments.push(Segment::Scalar {
                start,
                ops: ops[start as usize..i].to_vec(),
            });
        }
    }
    segments
}
