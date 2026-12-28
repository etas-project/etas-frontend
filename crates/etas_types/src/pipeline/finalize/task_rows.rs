use std::{
    collections::{HashMap, HashSet},
    sync::Arc,
};

use etas_hir::{HirArg, HirExpr, HirExprId, HirProgram, ResolveResult, SymbolDef};

use crate::{
    CallableGenericParamKind, CallableSignature, EffectRowRef, SymbolTypeFact, Type, TypeId,
    TypeOutput,
};

use super::ResolvedEffectRowInstantiation;

/// All edits made by a task-row refinement. Two expressions can share the
/// original TypeId and acquire different payload rows at different call sites.
#[derive(Default, Debug)]
pub struct TaskRowChanges {
    pub expressions: HashMap<HirExprId, (TypeId, TypeId)>,
    pub locals: HashMap<etas_hir::SymbolId, (TypeId, TypeId)>,
    pub bindings: HashSet<HirExprId>,
    pub signatures: HashSet<HirExprId>,
    /// A nested payload substitution can change the representation consumed
    /// by alias analysis, even though the outer Task row was only closed.
    pub payload_abi_changed: bool,
}

impl TaskRowChanges {
    fn expression(&self, facts: &crate::TypeFacts, id: HirExprId) -> Option<TypeId> {
        self.expressions
            .get(&id)
            .map(|&(_, next)| next)
            .or_else(|| facts.expr_types.get(&id).copied())
    }

    pub fn is_empty(&self) -> bool {
        self.expressions.is_empty() && self.locals.is_empty() && self.bindings.is_empty()
    }
}

/// Private until all argument and owner checks succeed. Project facts are
/// ordinarily unique here. Only an independently retained caller snapshot
/// requires copy-on-write at publication.
#[derive(Default)]
struct CallEdits {
    bindings: HashMap<HirExprId, crate::GenericInstantiationFact>,
    signatures: HashMap<HirExprId, CallableSignature>,
    receivers: HashMap<HirExprId, TypeId>,
    callables: HashMap<HirExprId, TypeId>,
}

impl CallEdits {
    fn publish(self, facts: &mut crate::TypeFacts, changes: &TaskRowChanges) {
        for (&id, &(_, ty)) in &changes.expressions {
            facts.expr_types.insert(id, ty);
        }
        for (&id, &(_, ty)) in &changes.locals {
            if let Some(SymbolTypeFact::Local { ty: slot, .. }) = facts.symbol_types.get_mut(&id) {
                *slot = ty;
            }
        }
        for (call, signature) in self.signatures {
            if let Some(action) = facts.action_calls.get_mut(&call) {
                action.signature = signature;
            } else if let Some(method) = facts.checked_method_calls.get_mut(&call) {
                method.signature = signature;
                if let Some(&receiver) = self.receivers.get(&call) {
                    method.receiver_type = receiver;
                }
                let fact = &self.bindings[&call];
                method
                    .instantiation
                    .effect_row_bindings
                    .clone_from(&fact.effect_row_bindings);
                method
                    .instantiation
                    .deferred_effect_row_obligations
                    .clone_from(&fact.deferred_effect_row_obligations);
            } else if let Some(native) = facts.std_intrinsic_calls.get_mut(&call) {
                native.signature = signature;
                native.callable_type = self.callables[&call];
            }
        }
        for (call, binding) in self.bindings {
            facts.generic_instantiations.insert(call, binding);
        }
    }
}

pub fn refine_task_value_rows(
    hir: &HirProgram,
    output: &mut TypeOutput,
    solved: &[ResolvedEffectRowInstantiation],
) -> Result<bool, String> {
    refine_task_value_rows_with_changes(hir, output, solved).map(|changes| !changes.is_empty())
}

/// A nominal value may carry one declared effect-row argument, represented
/// by a handler type. Never infer row semantics from an ordinary type slot.
pub fn value_row<'a>(
    store: &'a crate::TypeStore,
    facts: &crate::TypeFacts,
    ty: TypeId,
) -> Option<&'a EffectRowRef> {
    if let Some(task) = crate::source_execution::task(store, &facts.known_std_types, ty) {
        return Some(task.effects);
    }
    let Type::Applied { constructor, args } = store.get(ty)? else {
        return None;
    };
    let params = facts.type_generics.get(&TypeId(constructor.0))?;
    let mut rows = params
        .iter()
        .zip(args)
        .filter(|(param, _)| param.kind == CallableGenericParamKind::Effect);
    let (_, argument) = rows.next()?;
    if params.len() != args.len() || rows.next().is_some() {
        return None;
    }
    let Type::Handler(row) = store.get(*argument)? else {
        return None;
    };
    Some(&row.handled)
}

/// Publish solved result rows along their checked local value bindings.
/// A template TypeId may be shared by different starts; refinements therefore
/// belong to expressions and symbols, never a global `E` or TypeId replacement.
pub fn refine_task_value_rows_with_changes(
    hir: &HirProgram,
    output: &mut TypeOutput,
    solved: &[ResolvedEffectRowInstantiation],
) -> Result<TaskRowChanges, String> {
    let mut changes = TaskRowChanges::default();
    let mut edits = CallEdits::default();
    refine_into(
        hir,
        &output.facts,
        &mut output.store,
        &mut changes,
        &mut edits,
        solved,
    )?;
    if !changes.is_empty() {
        edits.publish(Arc::make_mut(&mut output.facts), &changes);
    }
    Ok(changes)
}

/// A validated snapshot step. Type positions refer to the preceding step's
/// staged store and cannot be rebased independently.
pub struct TaskRowReplay {
    pub before: usize,
    pub derived: Vec<Type>,
    pub solutions: Option<Vec<ResolvedEffectRowInstantiation>>,
}

/// Hold a private suffix of the paged arena and sparse edits for the entire
/// replay. A bad coordinate or failed call check drops both. Each later round
/// reads earlier edits, without retaining a second owner of all TypeFacts.
pub fn replay_task_value_rows(
    hir: &HirProgram,
    output: &mut TypeOutput,
    steps: impl IntoIterator<Item = TaskRowReplay>,
) -> Result<(), String> {
    let mut store = output.store.clone();
    let mut changes = TaskRowChanges::default();
    let mut edits = CallEdits::default();
    for step in steps {
        if step.before != store.len() {
            return Err("task replay type position changed".into());
        }
        for ty in step.derived {
            Arc::make_mut(&mut store).intern(ty);
        }
        if let Some(solved) = step.solutions {
            refine_into(
                hir,
                &output.facts,
                &mut store,
                &mut changes,
                &mut edits,
                &solved,
            )?;
        }
    }
    if !changes.is_empty() {
        edits.publish(Arc::make_mut(&mut output.facts), &changes);
    }
    output.store = store;
    Ok(())
}

fn refine_into(
    hir: &HirProgram,
    facts: &crate::TypeFacts,
    store: &mut Arc<crate::TypeStore>,
    changes: &mut TaskRowChanges,
    edits: &mut CallEdits,
    solved: &[ResolvedEffectRowInstantiation],
) -> Result<(), String> {
    if !facts.generic_instantiations.keys().any(|call| {
        changes
            .expression(facts, *call)
            .is_some_and(|ty| value_row(store, facts, ty).is_some())
    }) {
        return Ok(());
    }
    let known = &facts.known_std_types;
    let mut interner = crate::TypeInterner::from_checked_store(store);
    let mut any_changes = false;
    let solved = solved
        .iter()
        .map(|value| (value.call, &value.bindings))
        .collect::<HashMap<_, _>>();
    let mut calls = facts
        .generic_instantiations
        .keys()
        .copied()
        .collect::<Vec<_>>();
    calls.sort();
    let mut uses = RowUses::default();
    let mut first = true;
    let mut active = HashSet::new();
    let mut full_scan = false;
    loop {
        let mut changed = false;
        let mut updated = Vec::new();
        for call in &calls {
            if !first && !full_scan && !active.contains(call) {
                continue;
            }
            let Some(old) = changes.expression(facts, *call) else {
                continue;
            };
            if !value_row(interner.store(), facts, old).is_some_and(|row| row.tail.is_some()) {
                continue;
            }
            let fact = edits
                .bindings
                .get(call)
                .unwrap_or(&facts.generic_instantiations[call]);
            let mut rows = fact
                .effect_row_bindings
                .iter()
                .cloned()
                .collect::<HashMap<_, _>>();
            if let Some(solved) = solved.get(call) {
                rows.extend(solved.iter().filter(|(_, row)| row.tail.is_none()).cloned());
            }
            let names = HashMap::new();
            let ty = crate::TypeSubstitutionEngine::materializing(&mut interner, &names, None)
                .with_effect_arguments(&rows)
                .substitute(old)
                .map_err(|error| error.to_string())?;
            if value_row(interner.store(), facts, ty).is_some_and(|row| row.tail.is_none())
                && ty != old
            {
                changes.payload_abi_changed |= !value_refines(interner.store(), facts, old, ty);
                changes.expressions.insert(*call, (old, ty));
                updated.push(*call);
                changed = true;
            }
        }
        if first {
            let before = changes.expressions.len();
            uses.seed_aliases(hir, facts, interner.store(), changes, &mut updated);
            changed |= before != changes.expressions.len();
        }
        changed |= uses.propagate(facts, interner.store(), changes, &mut updated, &mut active);
        let mut next = HashSet::new();
        for &call in &calls {
            if !first && !full_scan && !active.contains(&call) {
                continue;
            }
            let Some((mut signature, args)) = call_signature(hir, facts, edits, call) else {
                // Unknown argument mapping prevents proving a complete chain.
                full_scan = true;
                continue;
            };
            if first {
                // Argument mapping is taken from the same checked signature
                // as inference, including method receivers and callbacks.
                for &arg in &args {
                    if changes.expression(facts, arg).is_some_and(|ty| {
                        value_row(interner.store(), facts, ty).is_some_and(|row| row.tail.is_some())
                    }) {
                        uses.consumers.entry(arg).or_default().push(call);
                    }
                }
            }
            // A producer may already have its final row before this pass.
            // Its action consumers still need their own declaration binders
            // solved from that closed Task value.
            let receiver = facts.checked_method_calls.get(&call).and_then(|method| {
                let slot = method.receiver.value_slot()? as usize;
                let actual = changes.expression(facts, *args.get(slot)?)?;
                if crate::source_execution::task(interner.store(), known, actual).is_some()
                    || value_row(interner.store(), facts, actual)?.tail.is_some()
                {
                    return None;
                }
                let declaration = facts
                    .methods
                    .declaration(&method.target, &method.evidence)?;
                declaration
                    .owner_params
                    .iter()
                    .any(|param| param.kind == CallableGenericParamKind::Effect)
                    .then_some((slot, actual, declaration))
            });
            if receiver.is_none()
                && !args.iter().any(|expr| {
                    changes.expression(facts, *expr).is_some_and(|ty| {
                        crate::source_execution::task(interner.store(), known, ty)
                            .is_some_and(|task| task.effects.tail.is_none())
                    })
                })
            {
                continue;
            }
            let mut pairs = signature
                .params
                .iter()
                .copied()
                .zip(
                    args.iter()
                        .filter_map(|expr| changes.expression(facts, *expr)),
                )
                .collect::<Vec<_>>();
            if pairs.len() != signature.params.len() {
                return Err("task row refinement lost its checked argument ABI".into());
            }
            // Re-infer the impl row from the original receiver contract,
            // not a provisional callee label retained by an earlier call.
            if let Some((slot, actual, declaration)) = receiver {
                pairs[slot] = (declaration.receiver_type, actual);
            }
            let params = signature
                .generic_params
                .iter()
                .chain(
                    receiver
                        .into_iter()
                        .flat_map(|(_, _, method)| &method.owner_params),
                )
                .filter(|param| param.kind == CallableGenericParamKind::Effect)
                .map(|param| param.name.clone())
                .collect::<Vec<_>>();
            if params.is_empty() {
                continue;
            }
            let fact = edits
                .bindings
                .get(&call)
                .unwrap_or(&facts.generic_instantiations[&call]);
            let names = fact.type_bindings.iter().cloned().collect();
            let mut rows = fact
                .effect_row_bindings
                .iter()
                .filter(|(_, row)| row.tail.is_none())
                .cloned()
                .collect();
            let inference = crate::solver::effect_row::infer_bindings_from_type_pairs(
                interner.store(),
                &pairs,
                &names,
                &crate::Substitution::default(),
                crate::solver::effect_row::EffectRowParameterScopes {
                    inferred: &params,
                    lexical: &[],
                },
                &mut rows,
            );
            if inference.iter().any(|value| !value.matches) {
                return Err("refined effect row conflicts with its checked call contract".into());
            }
            let deferred = inference
                .iter()
                .flat_map(|value| &value.deferred)
                .collect::<HashSet<_>>();
            let rows = rows
                .into_iter()
                .filter(|(name, row)| row.tail.is_none() && !deferred.contains(name))
                .collect::<HashMap<String, EffectRowRef>>();
            if rows.is_empty() {
                continue;
            }
            let mut fact = fact.clone();
            let mut binding_change = false;
            for name in &params {
                let Some(row) = rows.get(name) else { continue };
                if let Some((_, old)) = fact
                    .effect_row_bindings
                    .iter_mut()
                    .find(|(bound, _)| bound == name)
                {
                    if old != row {
                        *old = row.clone();
                        binding_change = true;
                    }
                } else {
                    fact.effect_row_bindings.push((name.clone(), row.clone()));
                    binding_change = true;
                }
            }
            let before = fact.deferred_effect_row_obligations.len();
            fact.deferred_effect_row_obligations
                .retain(|obligation| !rows.contains_key(&obligation.param));
            binding_change |= before != fact.deferred_effect_row_obligations.len();
            if !binding_change {
                continue;
            }
            edits.bindings.insert(call, fact);
            changes.bindings.insert(call);
            next.insert(call);
            let mut engine =
                crate::TypeSubstitutionEngine::materializing(&mut interner, &names, None)
                    .with_effect_arguments(&rows);
            for ty in signature
                .params
                .iter_mut()
                .chain(std::iter::once(&mut signature.output))
            {
                *ty = engine.substitute(*ty).map_err(|error| error.to_string())?;
            }
            signature.effects = signature
                .effects
                .map(|row| engine.substitute_effect_row(row))
                .transpose()
                .map_err(|error| error.to_string())?;
            signature.requested_actions = signature
                .requested_actions
                .map(|row| engine.substitute_effect_row(row))
                .transpose()
                .map_err(|error| error.to_string())?;
            let mut record_signature = |old: &CallableSignature| {
                if old != &signature {
                    changes.signatures.insert(call);
                    fn abi(sig: &CallableSignature) -> impl Iterator<Item = TypeId> + '_ {
                        sig.params
                            .iter()
                            .copied()
                            .chain(std::iter::once(sig.output))
                    }
                    changes.payload_abi_changed |= old.params.len() != signature.params.len()
                        || abi(old).zip(abi(&signature)).any(|(old, new)| {
                            old != new && !value_refines(interner.store(), facts, old, new)
                        });
                }
            };
            if let Some(old) = edits
                .signatures
                .get(&call)
                .or_else(|| facts.action_calls.get(&call).map(|f| &f.signature))
                .or_else(|| facts.checked_method_calls.get(&call).map(|f| &f.signature))
                .or_else(|| facts.std_intrinsic_calls.get(&call).map(|f| &f.signature))
            {
                record_signature(old);
                if let Some((_, actual, _)) = receiver {
                    edits.receivers.insert(call, actual);
                }
                if facts.std_intrinsic_calls.contains_key(&call)
                    && !facts.action_calls.contains_key(&call)
                    && !facts.checked_method_calls.contains_key(&call)
                {
                    edits.callables.insert(
                        call,
                        interner.intern(Type::Function(crate::FlowType {
                            input: signature.params.clone(),
                            output: signature.output,
                            effects: signature.effects.clone(),
                        })),
                    );
                }
                edits.signatures.insert(call, signature);
            }
            changed = true;
        }
        any_changes |= changed;
        if next.is_empty() {
            break;
        }
        first = false;
        active = next;
    }
    if any_changes {
        *store = Arc::new(interner.into_store());
    }
    Ok(())
}

/// Only an open row can change. Index those aliases once per refinement,
/// then follow changed definitions to their path reads and direct consumers.
/// A new round starts with a complete scan, including pre-closed producers.
#[derive(Default)]
struct RowUses {
    definitions: HashMap<HirExprId, Vec<(etas_hir::SymbolId, TypeId)>>,
    reads: HashMap<etas_hir::SymbolId, Vec<(HirExprId, TypeId)>>,
    consumers: HashMap<HirExprId, Vec<HirExprId>>,
}

impl RowUses {
    fn seed_aliases(
        &mut self,
        hir: &HirProgram,
        facts: &crate::TypeFacts,
        store: &crate::TypeStore,
        changes: &mut TaskRowChanges,
        pending: &mut Vec<HirExprId>,
    ) {
        for symbol in hir.symbols.iter() {
            let SymbolDef::Local {
                initializer: Some(source),
                ..
            } = symbol.def
            else {
                continue;
            };
            if let Some(SymbolTypeFact::Local { ty, mutable: false }) =
                facts.symbol_types.get(&symbol.id)
                && !changes.locals.contains_key(&symbol.id)
                && value_row(store, facts, *ty).is_some_and(|row| row.tail.is_some())
            {
                self.definitions
                    .entry(source)
                    .or_default()
                    .push((symbol.id, *ty));
                pending.push(source);
            }
        }
        for (expr, node) in hir.exprs.iter() {
            let HirExpr::Path(path) = node else { continue };
            let ResolveResult::Resolved(symbol) = path.resolution else {
                continue;
            };
            let Some(SymbolTypeFact::Local { ty, .. }) = facts.symbol_types.get(&symbol) else {
                continue;
            };
            let Some(old) = changes.expression(facts, expr) else {
                continue;
            };
            if !value_row(store, facts, old).is_some_and(|row| row.tail.is_some()) {
                continue;
            }
            let ty = changes.locals.get(&symbol).map_or(*ty, |&(_, next)| next);
            if value_refines(store, facts, old, ty) {
                changes.expressions.insert(expr, (old, ty));
                pending.push(expr);
            } else if !changes.locals.contains_key(&symbol) {
                self.reads.entry(symbol).or_default().push((expr, old));
            }
        }
    }

    fn propagate(
        &self,
        facts: &crate::TypeFacts,
        store: &crate::TypeStore,
        changes: &mut TaskRowChanges,
        pending: &mut Vec<HirExprId>,
        active: &mut HashSet<HirExprId>,
    ) -> bool {
        let mut changed = false;
        while let Some(source) = pending.pop() {
            if let Some(calls) = self.consumers.get(&source) {
                active.extend(calls);
            }
            let Some(definitions) = self.definitions.get(&source) else {
                continue;
            };
            let Some(ty) = changes.expression(facts, source) else {
                continue;
            };
            for &(symbol, old) in definitions {
                if changes.locals.contains_key(&symbol) || !value_refines(store, facts, old, ty) {
                    continue;
                }
                changes.locals.insert(symbol, (old, ty));
                changed = true;
                for &(expr, original) in self.reads.get(&symbol).into_iter().flatten() {
                    if value_refines(store, facts, original, ty) {
                        changes.expressions.insert(expr, (original, ty));
                        pending.push(expr);
                    }
                }
            }
        }
        changed
    }
}

fn value_refines(
    store: &crate::TypeStore,
    facts: &crate::TypeFacts,
    old: TypeId,
    new: TypeId,
) -> bool {
    if old == new {
        return false;
    }
    let known = &facts.known_std_types;
    if let (
        Some(Type::Applied {
            constructor: a,
            args: left,
        }),
        Some(Type::Applied {
            constructor: b,
            args: right,
        }),
    ) = (store.get(old), store.get(new))
        && a == b
        && known.execution.task != Some(TypeId(a.0))
        && let Some(params) = facts.type_generics.get(&TypeId(a.0))
    {
        return value_row(store, facts, old).is_some_and(|row| row.tail.is_some())
            && value_row(store, facts, new).is_some_and(|row| row.tail.is_none())
            && params
                .iter()
                .zip(left.iter().zip(right))
                .all(|(param, (before, after))| {
                    param.kind == CallableGenericParamKind::Effect || before == after
                });
    }
    if matches!(store.get(old), Some(Type::Task(_)))
        != matches!(store.get(new), Some(Type::Task(_)))
    {
        return false;
    }
    matches!((crate::source_execution::task(store, known, old), crate::source_execution::task(store, known, new)),
        (Some(old), Some(new)) if old.output == new.output && old.effects.tail.is_some() && new.effects.tail.is_none())
}

fn call_signature(
    hir: &HirProgram,
    facts: &crate::TypeFacts,
    edits: &CallEdits,
    call: HirExprId,
) -> Option<(CallableSignature, Vec<HirExprId>)> {
    let current =
        |original: &CallableSignature| edits.signatures.get(&call).unwrap_or(original).clone();
    if let Some(method) = facts.checked_method_calls.get(&call) {
        let args = (0..method.signature.params.len())
            .map(|slot| crate::method::argument_expression(hir, call, method, slot as u32))
            .collect::<Option<Vec<_>>>()?;
        return Some((current(&method.signature), args));
    }
    let args = match hir.exprs.get(call)? {
        HirExpr::Call { args, .. } | HirExpr::Perform { args, .. } => args,
        _ => return None,
    };
    let args = args
        .iter()
        .map(|arg| match arg {
            HirArg::Positional(expr) => Some(*expr),
            HirArg::Named { .. } => None,
        })
        .collect::<Option<Vec<_>>>()?;
    let signature = if let Some(action) = facts.action_calls.get(&call) {
        current(&action.signature)
    } else if let Some(native) = facts.std_intrinsic_calls.get(&call) {
        // The checked payload ABI may already contain a closed producer row
        // while its generic obligation still refers to the original argument.
        // Infer that binder from the declaration, before effect analysis can
        // reconstruct an equivalent row with a different registry spelling.
        flow_signature(hir, facts, call).unwrap_or_else(|| current(&native.signature))
    } else if let HirExpr::Perform { action, .. } = hir.exprs.get(call)? {
        let ResolveResult::Resolved(symbol) = action.action_symbol else {
            return None;
        };
        let action = facts.action_signatures.get(&symbol)?;
        CallableSignature {
            parameter_interface: action.parameter_interface.clone(),
            generic_params: action.generic_params.clone(),
            params: action.params.clone(),
            output: action.output,
            effects: action.default_handler_effects.clone(),
            requested_actions: None,
        }
    } else {
        flow_signature(hir, facts, call)?
    };
    Some((signature, args))
}

fn flow_signature(
    hir: &HirProgram,
    facts: &crate::TypeFacts,
    call: HirExprId,
) -> Option<CallableSignature> {
    let HirExpr::Call { callee, .. } = hir.exprs[call] else {
        return None;
    };
    let HirExpr::Path(path) = &hir.exprs[callee] else {
        return None;
    };
    let ResolveResult::Resolved(symbol) = path.resolution else {
        return None;
    };
    let symbol = hir.canonical_source_symbol(symbol).unwrap_or(symbol);
    let SymbolTypeFact::Flow { signature } = facts.symbol_types.get(&symbol)? else {
        return None;
    };
    Some(signature.as_ref().clone())
}
