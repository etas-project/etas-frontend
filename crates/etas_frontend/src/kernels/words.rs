//! Straight-line word code generated from checked numeric flows. Tuple construction,
//! destructuring and argument passing only rename registers during lowering.
mod expressions;
mod segments;
mod statements;
use segments::segments;
pub use segments::{AddRotateGroup, Segment};

use std::collections::{HashMap, HashSet};

use super::{ArithmeticPrograms, CheckedHir};
use etas_hir::{
    HirArg, HirBinaryOp as Bin, HirBlockId, HirElseBranch, HirExpr, HirExprId, HirItem, HirItemId,
    HirPat, HirPatId, HirStmt, ResolveResult, SymbolId,
};
use etas_types::{ItemSignature, PrimitiveType as P, Type};
use serde::{Deserialize, Serialize};

use super::{ArithmeticBody, Instruction, NumericLiterals, Output};
use etas_types::numeric::NumericValue as N;
pub type Reg = u16;
pub const MAX_REGS: usize = 1024;
const MAX_EXPANSION: usize = 8192;

#[derive(Clone, Copy, Debug, etas_core::RetainedSize, Serialize, Deserialize)]
pub enum Op {
    Read(u16),
    LoadLe32 { bytes: usize, offset: Reg },
    Const(u32),
    Index,
    Equal(Reg, Reg),
    Add(Reg, Reg),
    Mul(Reg, Reg),
    WrapAdd(Reg, Reg),
    WrapAdd3(Reg, Reg, Reg),
    Xor(Reg, Reg),
    Rotate(Reg, u32),
    XorRotate(Reg, Reg, u32),
    Mask(Reg, u32),
    Shr(Reg, u32),
    Select(Reg, u32, u32),
}

#[derive(Clone, Debug, PartialEq, Eq, etas_core::RetainedSize, Serialize, Deserialize)]
pub enum Step {
    Element(usize),
    Tuple(usize, usize),
}

#[derive(Clone, Debug, PartialEq, Eq, etas_core::RetainedSize, Serialize, Deserialize)]
pub struct Input {
    pub arg: usize,
    pub steps: Vec<Step>,
}

#[derive(Clone, Debug, etas_core::RetainedSize, Serialize, Deserialize)]
pub struct Kernel {
    pub inputs: Vec<(Input, P)>,
    pub code: Vec<Segment>,
    pub output: Shape,
    pub fold: Option<Fold>,
    pub callees: Vec<HirItemId>,
}

#[derive(Clone, Debug, etas_core::RetainedSize, Serialize, Deserialize)]
pub enum Shape {
    Word(Reg),
    Bytes(Vec<Reg>),
    Tuple(Vec<Reg>),
    Array(Vec<Reg>),
}

// Sum and XOR stay symbolic until their consumer is known. Each sum holds two
// or three word operands, whose exact sum always fits the source u128.
#[derive(Clone)]
enum Val {
    Reg(Reg),
    Const(u128),
    Byte(Reg),
    Bytes(Vec<Reg>),
    Input(Input),
    Tuple(Vec<Val>),
    Array(Vec<Val>),
    Sum(Reg, Reg, Option<Reg>),
    Xor(Reg, Reg),
}

pub const MAX_CARRY: usize = 32;

#[derive(Clone, Debug, etas_core::RetainedSize, Serialize, Deserialize)]
pub struct Fold {
    pub count: usize,
    pub seed: usize,
}
struct FoldForm {
    fold: Fold,
    acc: SymbolId,
    i: SymbolId,
    body: HirBlockId,
}

type Locals = HashMap<SymbolId, Val>;

struct Compiler<'a> {
    project: &'a CheckedHir<'a>,
    literals: &'a NumericLiterals,
    leaves: &'a ArithmeticPrograms,
    agents: &'a HashSet<HirItemId>,
    stack: Vec<HirItemId>,
    callees: Vec<HirItemId>,
    ops: Vec<Op>,
    inputs: Vec<(Input, P)>,
    reads: Vec<Reg>,
    work: usize,
    fold: Option<Fold>,
}

pub(super) fn prepare(
    project: &CheckedHir,
    literals: &NumericLiterals,
    bodies: &mut ArithmeticPrograms,
) {
    let agents = project
        .types
        .agent_methods
        .values()
        .map(|m| m.body)
        .collect();
    let additions: Vec<_> = project
        .hir
        .items
        .iter()
        .filter_map(|(id, item)| {
            let HirItem::Flow(flow) = item else {
                return None;
            };
            let ItemSignature::Flow(sig) = project.types.item_signatures.get(&id)? else {
                return None;
            };
            if bodies.contains_key(&id) {
                return None;
            }
            let is_word = |ty| matches!(project.type_store.get(ty), Some(Type::Primitive(P::U128)));
            match project.type_store.get(sig.output)? {
                Type::Tuple(ts) if ts.iter().all(|t| is_word(*t)) => (),
                Type::Array(t) if is_word(*t) => (),
                Type::Primitive(P::U128 | P::Bytes) => (),
                _ => return None,
            }
            let mut c = Compiler {
                project,
                literals,
                leaves: bodies,
                agents: &agents,
                stack: vec![],
                callees: vec![],
                ops: vec![],
                inputs: vec![],
                reads: vec![],
                work: 0,
                fold: None,
            };
            let args = (0..flow.params.len())
                .map(|arg| Val::Input(Input { arg, steps: vec![] }))
                .collect();
            let result = c.call(id, args)?;
            // Scalar leaf plans already handle ordinary arithmetic. Select word code
            // for fused arithmetic and for aggregates with executable numeric work.
            if c.ops.is_empty() && !matches!(result, Val::Array(_) | Val::Tuple(_)) {
                return None;
            }
            let output = match (project.type_store.get(sig.output)?, result) {
                (Type::Tuple(ts), Val::Tuple(xs)) if ts.len() == xs.len() => {
                    Shape::Tuple(c.registers(xs)?)
                }
                (Type::Array(_), Val::Array(xs)) => Shape::Array(c.registers(xs)?),
                (Type::Primitive(P::Bytes), Val::Bytes(xs)) => Shape::Bytes(xs),
                (Type::Primitive(P::U128), x) => Shape::Word(c.reg(x)?),
                _ => return None,
            };
            if c.ops.len() < 2 {
                return None;
            }
            let work = c.work as u64;
            let words = Kernel {
                code: segments(&c.ops),
                inputs: c.inputs,
                output,
                fold: c.fold,
                callees: c.callees,
            };
            Some((
                id,
                ArithmeticBody {
                    inputs: vec![],
                    instructions: vec![],
                    work,
                    output: Output::Words(Box::new(words)),
                },
            ))
        })
        .collect();
    bodies.extend(additions);
}

impl Compiler<'_> {
    fn op(&mut self, op: Op) -> Option<Reg> {
        let slot = self.ops.len();
        if slot >= MAX_REGS {
            return None;
        }
        self.ops.push(op);
        Some(slot as Reg)
    }
    fn reg_kind(&mut self, val: Val, kind: P) -> Option<Reg> {
        match val {
            Val::Const(x) => self.op(Op::Const(x.try_into().ok()?)),
            Val::Reg(r) => Some(r),
            Val::Input(i) => {
                if let Some(n) = self
                    .inputs
                    .iter()
                    .position(|(src, k)| src == &i && *k == kind)
                {
                    return Some(self.reads[n]);
                }
                let n = self.inputs.len();
                let r = self.op(Op::Read(n.try_into().ok()?))?;
                self.inputs.push((i, kind));
                self.reads.push(r);
                Some(r)
            }
            Val::Xor(a, b) => self.op(Op::Xor(a, b)),
            Val::Sum(a, b, c) => {
                let sum = self.op(Op::Add(a, b))?;
                match c {
                    Some(c) => self.op(Op::Add(sum, c)),
                    None => Some(sum),
                }
            }
            _ => None,
        }
    }
    fn reg(&mut self, val: Val) -> Option<Reg> {
        self.reg_kind(val, P::U128)
    }
    fn registers(&mut self, vals: Vec<Val>) -> Option<Vec<Reg>> {
        vals.into_iter().map(|v| self.reg(v)).collect()
    }
    fn xor(&mut self, a: Val, b: Val) -> Option<Val> {
        Some(Val::Xor(self.reg(a)?, self.reg(b)?))
    }
    fn add(&mut self, a: Val, b: Val) -> Option<Val> {
        if let (Val::Const(x), Val::Const(y)) = (&a, &b) {
            return Some(Val::Const(x.checked_add(*y)?));
        }
        let b = self.reg(b)?;
        Some(match a {
            Val::Sum(x, y, None) => Val::Sum(x, y, Some(b)),
            a => Val::Sum(self.reg(a)?, b, None),
        })
    }
    fn mask(&mut self, v: Val, mask: u128) -> Option<Val> {
        if mask == u32::MAX as u128
            && let Val::Sum(a, b, c) = v
        {
            return Some(Val::Reg(self.op(match c {
                Some(c) => Op::WrapAdd3(a, b, c),
                None => Op::WrapAdd(a, b),
            })?));
        }
        let r = self.reg(v)?;
        if mask >= u32::MAX as u128 {
            Some(Val::Reg(r))
        } else {
            Some(Val::Reg(self.op(Op::Mask(r, mask as u32))?))
        }
    }

    fn leaf(&mut self, body: &ArithmeticBody, mut vals: Vec<Val>) -> Option<Val> {
        if !body.inputs.iter().all(|k| *k == P::U128) {
            return None;
        }
        for op in &body.instructions {
            let v = match *op {
                Instruction::Literal(N::U128(x)) => Val::Const(x),
                Instruction::Binary(Bin::Add, a, b) => {
                    self.add(vals[a].clone(), vals[b].clone())?
                }
                Instruction::Binary(Bin::BitXor, a, b) => {
                    self.xor(vals[a].clone(), vals[b].clone())?
                }
                Instruction::MaskU128 { input, mask } => self.mask(vals[input].clone(), mask)?,
                Instruction::ShiftRightU128 { input, shift } => {
                    let r = self.reg(vals[input].clone())?;
                    Val::Reg(self.op(Op::Shr(r, shift))?)
                }
                Instruction::RotateRight32 { input, shift } => {
                    let op = match vals[input].clone() {
                        Val::Xor(a, b) => Op::XorRotate(a, b, shift),
                        x => Op::Rotate(self.reg(x)?, shift),
                    };
                    Val::Reg(self.op(op)?)
                }
                _ => return None,
            };
            vals.push(v);
        }
        self.work += body.work as usize;
        match &body.output {
            Output::Number(i) => Some(vals[*i].clone()),
            Output::Tuple(is) => Some(Val::Tuple(is.iter().map(|i| vals[*i].clone()).collect())),
            _ => None,
        }
    }
}
