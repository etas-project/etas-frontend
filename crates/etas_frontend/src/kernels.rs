//! Typed, optional execution forms lowered from verified source HIR at O2.
pub mod byte_cursor;
mod byte_sum;
pub mod control;
pub mod words;
pub use byte_sum::{ByteTableSum, ByteWeightSum};
mod pass;
use etas_hir::{
    HirBinaryOp, HirExpr, HirExprId, HirItem, HirItemId, HirLiteral, HirPat, HirStmt,
    ResolveResult, SymbolId,
};
use etas_types::{ItemSignature, PrimitiveType, Type, numeric::NumericValue};
pub(crate) use pass::LowerCheckedKernelsPass;
use std::collections::{HashMap, HashSet};
struct CheckedHir<'a> {
    hir: &'a etas_hir::HirRevision,
    types: &'a etas_types::TypeFacts,
    type_store: &'a etas_types::TypeStore,
    specs: etas_types::SpecFacts,
}
pub fn numeric_literals(
    hir: &etas_hir::HirRevision,
    types: &etas_types::TypeFacts,
    store: &etas_types::TypeStore,
) -> NumericLiterals {
    hir.exprs
        .iter()
        .filter_map(|(expr, value)| {
            let HirExpr::Literal(literal) = value else {
                return None;
            };
            Some((expr, numeric_literal(expr, literal, types, store)?))
        })
        .collect()
}

pub fn numeric_literal(
    expr: HirExprId,
    literal: &HirLiteral,
    types: &etas_types::TypeFacts,
    store: &etas_types::TypeStore,
) -> Option<(etas_types::TypeId, NumericValue)> {
    let ty = types.expression_producer_type(expr)?;
    let kind = match store.get(ty)? {
        Type::Primitive(kind) => *kind,
        Type::IntegerLiteral { .. } => PrimitiveType::I32,
        _ => return None,
    };
    let number = match literal {
        HirLiteral::Int { text, .. } => NumericValue::parse_integer(text, kind).ok()?,
        HirLiteral::Float { text, .. } => NumericValue::parse_float(text, kind).ok()?,
        _ => return None,
    };
    Some((ty, number))
}
const MAX_NODES: usize = 128;

#[derive(serde::Serialize, serde::Deserialize, Clone, Debug, etas_core::RetainedSize)]
pub enum Instruction {
    Literal(NumericValue),
    Binary(HirBinaryOp, usize, usize),
    MaskU128 { input: usize, mask: u128 },
    ShiftRightU128 { input: usize, shift: u32 },
    RotateRight32 { input: usize, shift: u32 },
}

#[derive(serde::Serialize, serde::Deserialize, Clone, Debug, etas_core::RetainedSize)]
pub enum Output {
    Number(usize),
    Tuple(Vec<usize>),
    Words(Box<words::Kernel>),
    Calls(control::Calls),
    ByteWeightSum(ByteWeightSum),
    BytePiece(byte_cursor::BytePiece),
    ByteCursor(byte_cursor::ByteCursor),
    Reductions(Vec<byte_cursor::Reduction>),
    ByteTableSum(ByteTableSum),
}

#[derive(serde::Serialize, serde::Deserialize, Clone, Debug, etas_core::RetainedSize)]
pub struct ArithmeticBody {
    pub inputs: Vec<PrimitiveType>,
    pub instructions: Vec<Instruction>,
    pub output: Output,
    pub work: u64,
}

pub type ArithmeticPrograms = std::collections::BTreeMap<HirItemId, ArithmeticBody>;

pub type NumericLiterals = HashMap<HirExprId, (etas_types::TypeId, NumericValue)>;

fn prepare(project: &CheckedHir, literals: &NumericLiterals) -> ArithmeticPrograms {
    let agent_methods: HashSet<_> = project
        .types
        .agent_methods
        .values()
        .map(|method| method.body)
        .collect();
    project
        .hir
        .items
        .iter()
        .filter_map(|(id, item)| {
            let HirItem::Flow(flow) = item else {
                return None;
            };
            let ItemSignature::Flow(signature) = project.types.item_signatures.get(&id)? else {
                return None;
            };
            if agent_methods.contains(&id)
                || project.hir.item_annotations.contains_key(&id)
                || flow.params.len() != signature.params.len()
                || !signature.generic_params.is_empty()
                || !flow.type_params.is_empty()
                || flow.receiver_mode != etas_hir::HirReceiverMode::None
                || signature.params.len() > MAX_NODES
            {
                return None;
            }
            if let Some(kernel) = byte_sum::lower(project, literals, flow, signature) {
                return Some((
                    id,
                    ArithmeticBody {
                        inputs: vec![],
                        instructions: vec![],
                        output: kernel,
                        work: 0,
                    },
                ));
            }
            let inputs = flow
                .params
                .iter()
                .zip(&signature.params)
                .map(|(symbol, ty)| {
                    let Type::Primitive(kind) = project.type_store.get(*ty)? else {
                        return None;
                    };
                    Some((*symbol, *kind))
                })
                .collect::<Option<Vec<_>>>()?;
            let block = &project.hir.blocks[flow.body.as_block()?];
            let mut builder = Builder {
                project,
                literals,
                locals: inputs
                    .iter()
                    .enumerate()
                    .map(|(i, (symbol, _))| (*symbol, i))
                    .collect(),
                input_len: inputs.len(),
                instructions: Vec::new(),
                nodes: 0,
                saved_instructions: 0,
            };
            let (last, lets) = match block.final_expr {
                Some(value) => (value, block.stmts.as_slice()),
                None => {
                    let (last, prior) = block.stmts.split_last()?;
                    let HirStmt::Return {
                        value: Some(value), ..
                    } = project.hir.stmts[*last]
                    else {
                        return None;
                    };
                    (value, prior)
                }
            };
            for stmt in lets {
                let HirStmt::Let { pat, value, .. } = project.hir.stmts[*stmt] else {
                    return None;
                };
                let HirPat::Binding { symbol, .. } = project.hir.pats[pat] else {
                    return None;
                };
                let index = builder.expr(value)?;
                builder.locals.insert(symbol, index);
            }
            if project.types.expression_producer_type(last) != Some(signature.output)
                || project.types.existential_packs.contains_key(&last)
            {
                return None;
            }
            let output = match &project.hir.exprs[last] {
                HirExpr::Tuple { elems, .. } => Output::Tuple(
                    elems
                        .iter()
                        .map(|e| builder.expr(*e))
                        .collect::<Option<_>>()?,
                ),
                _ => Output::Number(builder.expr(last)?),
            };
            if builder.instructions.is_empty() || builder.nodes > MAX_NODES {
                return None;
            }
            Some((
                id,
                ArithmeticBody {
                    inputs: inputs.into_iter().map(|(_, kind)| kind).collect(),
                    work: (builder.instructions.len() + builder.saved_instructions) as u64,
                    instructions: builder.instructions,
                    output,
                },
            ))
        })
        .collect()
}

struct Builder<'a> {
    project: &'a CheckedHir<'a>,
    literals: &'a NumericLiterals,
    locals: HashMap<SymbolId, usize>,
    input_len: usize,
    instructions: Vec<Instruction>,
    nodes: usize,
    saved_instructions: usize,
}

impl Builder<'_> {
    fn power_of_two(&self, expr: HirExprId) -> Option<u32> {
        let (_, NumericValue::U128(n)) = self.literals.get(&expr)? else {
            return None;
        };
        n.is_power_of_two().then(|| n.trailing_zeros())
    }

    fn binary(&self, expr: HirExprId, operator: HirBinaryOp) -> Option<(HirExprId, HirExprId)> {
        let HirExpr::Binary { op, lhs, rhs, .. } = self.project.hir.exprs[expr] else {
            return None;
        };
        (op == operator && !self.project.types.existential_packs.contains_key(&expr))
            .then_some((lhs, rhs))
    }

    // x / 2^s + (x % 2^s) * 2^(32-s), with both reads of the same local.
    fn rotate32(&self, left: HirExprId, right: HirExprId) -> Option<(usize, u32)> {
        let (x, divisor) = self.binary(left, HirBinaryOp::Div)?;
        let (low, scale) = self.binary(right, HirBinaryOp::Mul)?;
        let (y, modulus) = self.binary(low, HirBinaryOp::Rem)?;
        let shift = self.power_of_two(divisor)?;
        if !(1..32).contains(&shift)
            || self.power_of_two(modulus)? != shift
            || self.power_of_two(scale)? != 32 - shift
        {
            return None;
        }
        let symbol = |expr| match &self.project.hir.exprs[expr] {
            HirExpr::Path(path) => match path.resolution {
                ResolveResult::Resolved(sym) => Some(sym),
                _ => None,
            },
            _ => None,
        };
        let source = symbol(x)?;
        if source != symbol(y)? {
            return None;
        }
        Some((*self.locals.get(&source)?, shift))
    }

    fn expr(&mut self, expr: HirExprId) -> Option<usize> {
        self.nodes += 1;
        if self.nodes > MAX_NODES || self.project.types.existential_packs.contains_key(&expr) {
            return None;
        }
        if !matches!(
            self.project
                .type_store
                .get(self.project.types.expression_producer_type(expr)?),
            Some(Type::Primitive(_) | Type::IntegerLiteral { .. })
        ) {
            return None;
        }
        let instruction = match &self.project.hir.exprs[expr] {
            HirExpr::Path(path) => {
                let ResolveResult::Resolved(symbol) = path.resolution else {
                    return None;
                };
                return self.locals.get(&symbol).copied();
            }
            HirExpr::Literal(_) => Instruction::Literal(self.literals.get(&expr)?.1),
            HirExpr::Binary { op, lhs, rhs, .. }
                if matches!(
                    op,
                    HirBinaryOp::Add
                        | HirBinaryOp::Sub
                        | HirBinaryOp::Mul
                        | HirBinaryOp::Div
                        | HirBinaryOp::Rem
                        | HirBinaryOp::BitXor
                ) =>
            {
                if *op == HirBinaryOp::Add
                    && let Some((input, shift)) = self.rotate32(*lhs, *rhs)
                {
                    self.saved_instructions += 6;
                    self.nodes += 8;
                    Instruction::RotateRight32 { input, shift }
                } else if matches!(op, HirBinaryOp::Div | HirBinaryOp::Rem)
                    && let Some(shift) = self.power_of_two(*rhs)
                {
                    let input = self.expr(*lhs)?;
                    self.saved_instructions += 1;
                    self.nodes += 1;
                    if *op == HirBinaryOp::Rem {
                        Instruction::MaskU128 {
                            input,
                            mask: (1u128 << shift) - 1,
                        }
                    } else {
                        Instruction::ShiftRightU128 { input, shift }
                    }
                } else {
                    Instruction::Binary(*op, self.expr(*lhs)?, self.expr(*rhs)?)
                }
            }
            _ => return None,
        };
        let register = self.input_len + self.instructions.len();
        self.instructions.push(instruction);
        Some(register)
    }
}

fn direct_target(project: &CheckedHir, id: HirExprId, argc: usize) -> Option<HirItemId> {
    use etas_types::method::{MethodReceiver, MethodTarget};
    let simple_instantiation = |f: &etas_types::GenericInstantiationFact| {
        f.type_bindings.is_empty()
            && f.effect_row_bindings.is_empty()
            && f.deferred_effect_row_obligations.is_empty()
    };
    if let Some(fact) = project.types.checked_method_calls.get(&id) {
        if fact.receiver != MethodReceiver::Associated
            || !fact.defaults.is_empty()
            || !fact.argument_slots.iter().copied().eq(0..argc as u32)
            || !fact.owner_bindings.is_empty()
            || !simple_instantiation(&fact.instantiation)
            || !matches!(fact.evidence, etas_types::method::MethodEvidence::Inherent)
        {
            return None;
        }
        return match fact.target {
            MethodTarget::Source { callable, .. } => Some(callable),
            _ => None,
        };
    }
    if project
        .types
        .declared_call_arguments
        .get(&id)
        .is_some_and(|b| {
            !b.defaults.is_empty() || !b.argument_slots.iter().copied().eq(0..argc as u32)
        })
        || project
            .types
            .generic_instantiations
            .get(&id)
            .is_some_and(|f| !simple_instantiation(f))
    {
        return None;
    }
    let HirExpr::Call { callee, .. } = project.hir.exprs[id] else {
        return None;
    };
    let HirExpr::Path(ref p) = project.hir.exprs[callee] else {
        return None;
    };
    let ResolveResult::Resolved(symbol) = p.resolution else {
        return None;
    };
    let etas_hir::SymbolDef::Item { item } = project.hir.symbols.get(symbol)?.def else {
        return None;
    };
    Some(item)
}
