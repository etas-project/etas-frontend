use std::{
    collections::{HashMap, HashSet},
    ops::{Deref, DerefMut},
};

use crate::{
    ConstraintOrigin, Type, TypeId, TypeStore,
    solver::{
        TypeUnifier,
        assignability::is_assignable,
        report::{SolverFailure, SolverReport},
    },
    ty::display_type,
};

// Native signatures carry binder names without source symbols. Keep the
// callable's declared binders alongside inferred values so inference does not
// depend on whether a generic happens to have a one-letter name.
struct TypeBindings {
    values: HashMap<String, TypeId>,
    parameters: HashSet<String>,
}

impl TypeBindings {
    fn new(values: HashMap<String, TypeId>, parameters: &[String]) -> Self {
        Self {
            values,
            parameters: parameters.iter().cloned().collect(),
        }
    }

    fn is_parameter(&self, name: &crate::NamedTypeRef) -> bool {
        self.parameters.contains(&name.name) || is_source_or_legacy_parameter(name)
    }
}

impl Deref for TypeBindings {
    type Target = HashMap<String, TypeId>;
    fn deref(&self) -> &Self::Target {
        &self.values
    }
}

impl DerefMut for TypeBindings {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.values
    }
}

pub fn solve_callable(
    store: &TypeStore,
    callee: TypeId,
    args: &[TypeId],
    output: TypeId,
    origin: ConstraintOrigin,
) -> SolverReport {
    solve_callable_with_named_substitutions(
        store,
        CallableSolveInput {
            argument_slots: None,
            callee,
            generic_param_names: &[],
            explicit_generic_args: &[],
            args,
            output,
            origin,
            initial_named_substitutions: HashMap::new(),
            initial_substitutions: crate::Substitution::default(),
        },
    )
}

pub struct CallableSolveInput<'a> {
    pub argument_slots: Option<&'a [u32]>,
    pub callee: TypeId,
    pub generic_param_names: &'a [String],
    pub explicit_generic_args: &'a [TypeId],
    pub args: &'a [TypeId],
    pub output: TypeId,
    pub origin: ConstraintOrigin,
    pub initial_named_substitutions: HashMap<String, TypeId>,
    pub initial_substitutions: crate::Substitution,
}

pub fn solve_callable_with_named_substitutions(
    store: &TypeStore,
    input: CallableSolveInput<'_>,
) -> SolverReport {
    let CallableSolveInput {
        argument_slots,
        callee,
        generic_param_names,
        explicit_generic_args,
        args,
        output,
        origin,
        initial_named_substitutions,
        initial_substitutions,
    } = input;
    let mut report = SolverReport {
        substitutions: initial_substitutions,
        ..SolverReport::default()
    };
    if let Some(constructor) = nominal_constructor_signature(store, callee, explicit_generic_args) {
        return solve_nominal_constructor_call(store, constructor, args, output, origin, report);
    }
    let Some(Type::Function(flow)) = store.get(callee) else {
        report.push(SolverFailure {
            code: etas_core::TypeDiagnosticCode::NonCallableCallee,
            span: origin.span,
            message: "callee is not callable".to_owned(),
        });
        return report;
    };
    if argument_slots.is_none() && flow.input.len() != args.len() {
        report.push(SolverFailure {
            code: etas_core::TypeDiagnosticCode::ArityMismatch,
            span: origin.span,
            message: format!(
                "call expects {} argument(s), got {}",
                flow.input.len(),
                args.len()
            ),
        });
        return report;
    }
    let inputs = match argument_slots {
        Some(slots) => slots
            .iter()
            .map(|slot| flow.input.get(*slot as usize).copied())
            .collect::<Option<Vec<_>>>(),
        None => Some(flow.input.clone()),
    };
    let Some(inputs) = inputs.filter(|inputs| inputs.len() == args.len()) else {
        report.push(SolverFailure {
            code: etas_core::TypeDiagnosticCode::ArityMismatch,
            span: origin.span,
            message: "call arguments differ from their checked parameter positions".into(),
        });
        return report;
    };
    let mut type_substitutions =
        TypeBindings::new(initial_named_substitutions, generic_param_names);
    apply_explicit_generic_args(
        store,
        flow,
        generic_param_names,
        explicit_generic_args,
        &mut type_substitutions,
    );
    for (actual, expected) in args.iter().copied().zip(inputs.iter().copied()) {
        infer_type_substitution(store, expected, actual, &mut type_substitutions);
    }
    for (actual, expected) in args.iter().copied().zip(inputs.iter().copied()) {
        let mut arg_unifier = TypeUnifier::with_substitution(store, report.substitutions.clone());
        let unified = unify_schematic_type(
            store,
            expected,
            actual,
            &type_substitutions,
            &mut arg_unifier,
        );
        let solved = if unified {
            arg_unifier.substitution()
        } else {
            &report.substitutions
        };
        if !is_assignable_to_schematic(store, actual, expected, &mut type_substitutions, solved) {
            report.push(SolverFailure {
                code: etas_core::TypeDiagnosticCode::TypeMismatch,
                span: origin.span,
                message: format!(
                    "call argument type `{}` does not match parameter type `{}`",
                    display_type(store, actual),
                    display_type(store, expected)
                ),
            });
        } else if unified {
            merge_substitution_or_report(store, &mut report, arg_unifier.substitution(), origin);
        }
    }
    infer_type_substitution(store, flow.output, output, &mut type_substitutions);
    if generic_param_names.iter().any(|name| {
        !type_substitutions.contains_key(name) && contains_schematic_name(store, flow.output, name)
    }) && !unresolved_output_schematics_are_input_bound(
        store,
        flow.output,
        &inputs,
        &type_substitutions,
    ) && !inputs_contain_fresh_type_var(store, &inputs)
        && (matches!(store.get(output), Some(Type::Var(_))) || output == flow.output)
    {
        report.push(SolverFailure {
            code: etas_core::TypeDiagnosticCode::TypeMismatch,
            span: origin.span,
            message: "constructor output requires an expected result type".to_owned(),
        });
        return report;
    }
    let mut output_unifier = TypeUnifier::with_substitution(store, report.substitutions.clone());
    if unify_schematic_type(
        store,
        flow.output,
        output,
        &type_substitutions,
        &mut output_unifier,
    ) {
        merge_substitution_or_report(store, &mut report, output_unifier.substitution(), origin);
    } else if !is_schematic_assignable_to(
        store,
        flow.output,
        output,
        &mut type_substitutions,
        &report.substitutions,
    ) {
        report.push(SolverFailure {
            code: etas_core::TypeDiagnosticCode::TypeMismatch,
            span: origin.span,
            message: format!(
                "call result type `{}` does not match expected output `{}`",
                display_type(store, flow.output),
                display_type(store, output)
            ),
        });
    }
    report.named_substitutions = type_substitutions.values;
    report
}

// The selected error can occur solely in the callback row, e.g. race's
// Error<X> or collect's Error<X> inside Array<() -> T>. A unique concrete
// family supplies evidence for X. Keep ambiguous rows for explicit selection.
fn callback_error_pair(
    expected: &crate::FlowType,
    actual: &crate::FlowType,
) -> Option<(TypeId, TypeId)> {
    fn unique_error(row: &crate::EffectRowRef) -> Option<TypeId> {
        let mut errors = row.effects.iter().filter(|effect| effect.name == "Error");
        let [crate::EffectArgRef::Type(ty)] = errors.next()?.args.as_slice() else {
            return None;
        };
        errors.next().is_none().then_some(*ty)
    }
    let row = expected.declared_effects()?;
    row.tail.as_ref()?;
    Some((
        unique_error(row)?,
        unique_error(actual.declared_effects()?)?,
    ))
}

fn unify_schematic_type(
    store: &TypeStore,
    schematic: TypeId,
    actual: TypeId,
    named_substitutions: &TypeBindings,
    unifier: &mut TypeUnifier<'_>,
) -> bool {
    if let Some(Type::Named(name)) = store.get(schematic)
        && store.parameter_identity(schematic).is_none()
        && named_substitutions.is_parameter(name)
    {
        return match named_substitutions.get(&name.name) {
            Some(bound) => unifier.unify(*bound, actual).is_ok(),
            // A callable value can refer to its enclosing declaration's rigid
            // type parameter without introducing a new generic instantiation.
            None => unifier.unify(schematic, actual).is_ok(),
        };
    }

    match (store.get(schematic), store.get(actual)) {
        (Some(Type::Array(lhs)), Some(Type::Array(rhs)))
        | (Some(Type::List(lhs)), Some(Type::List(rhs)))
        | (Some(Type::Set(lhs)), Some(Type::Set(rhs)))
        | (Some(Type::Slice(lhs)), Some(Type::Slice(rhs)))
        | (Some(Type::Option(lhs)), Some(Type::Option(rhs)))
        | (Some(Type::Schema(lhs)), Some(Type::Schema(rhs)))
        | (Some(Type::Message(lhs)), Some(Type::Message(rhs)))
        | (Some(Type::MemorySelection(lhs)), Some(Type::MemorySelection(rhs)))
        | (Some(Type::MemoryRegion(lhs)), Some(Type::MemoryRegion(rhs))) => {
            unify_schematic_type(store, *lhs, *rhs, named_substitutions, unifier)
        }
        (Some(Type::Range { index: lhs }), Some(Type::Range { index: rhs })) => {
            unify_schematic_type(store, *lhs, *rhs, named_substitutions, unifier)
        }
        (
            Some(Type::Trust {
                wrapper: lhs_wrapper,
                inner: lhs,
            }),
            Some(Type::Trust {
                wrapper: rhs_wrapper,
                inner: rhs,
            }),
        ) if lhs_wrapper == rhs_wrapper => {
            unify_schematic_type(store, *lhs, *rhs, named_substitutions, unifier)
        }
        (
            Some(Type::Map {
                key: lhs_key,
                value: lhs_value,
            }),
            Some(Type::Map {
                key: rhs_key,
                value: rhs_value,
            }),
        ) => {
            unify_schematic_type(store, *lhs_key, *rhs_key, named_substitutions, unifier)
                && unify_schematic_type(store, *lhs_value, *rhs_value, named_substitutions, unifier)
        }
        (
            Some(Type::Store {
                key: lhs_key,
                value: lhs_value,
            }),
            Some(Type::Store {
                key: rhs_key,
                value: rhs_value,
            }),
        ) => {
            unify_schematic_type(store, *lhs_key, *rhs_key, named_substitutions, unifier)
                && unify_schematic_type(store, *lhs_value, *rhs_value, named_substitutions, unifier)
        }
        (
            Some(Type::Result {
                ok: lhs_ok,
                err: lhs_err,
            }),
            Some(Type::Result {
                ok: rhs_ok,
                err: rhs_err,
            }),
        ) => {
            unify_schematic_type(store, *lhs_ok, *rhs_ok, named_substitutions, unifier)
                && unify_schematic_type(store, *lhs_err, *rhs_err, named_substitutions, unifier)
        }
        (Some(Type::Tuple(lhs)), Some(Type::Tuple(rhs))) if lhs.len() == rhs.len() => lhs
            .iter()
            .copied()
            .zip(rhs.iter().copied())
            .all(|(lhs, rhs)| unify_schematic_type(store, lhs, rhs, named_substitutions, unifier)),
        (Some(Type::Record(lhs)), Some(Type::Record(rhs)))
            if lhs.fields.len() == rhs.fields.len() =>
        {
            lhs.fields.iter().all(|field| {
                rhs.fields
                    .iter()
                    .find(|other| other.name == field.name)
                    .is_some_and(|other| {
                        unify_schematic_type(
                            store,
                            field.ty,
                            other.ty,
                            named_substitutions,
                            unifier,
                        )
                    })
            })
        }
        (Some(Type::Task(lhs)), Some(Type::Task(rhs))) => {
            // The row solver checks the latent row after value-type inference.
            unify_schematic_type(store, lhs.output, rhs.output, named_substitutions, unifier)
        }
        (Some(Type::Handler(lhs)), Some(Type::Handler(rhs))) => {
            // Effect arguments of source constructors use Handler row types.
            // Their rows are solved with function/task rows after value types.
            match (lhs.result, rhs.result) {
                (Some(lhs), Some(rhs)) => {
                    unify_schematic_type(store, lhs, rhs, named_substitutions, unifier)
                }
                _ => true,
            }
        }
        (Some(Type::Continuation(expected)), Some(Type::Continuation(actual))) => {
            // Continuation<T> names the action result. The captured answer and
            // residual row stay on the actual binder; an unspelled formal
            // context does not replace or manufacture either one.
            continuation_context_accepts(expected, actual)
                && unify_schematic_type(
                    store,
                    expected.action_output,
                    actual.action_output,
                    named_substitutions,
                    unifier,
                )
                && match (expected.handled_answer, actual.handled_answer) {
                    (Some(expected), Some(actual)) => {
                        unify_schematic_type(store, expected, actual, named_substitutions, unifier)
                    }
                    (None, _) => true,
                    _ => false,
                }
        }
        (Some(Type::Function(lhs)), Some(Type::Function(rhs)))
            if lhs.input.len() == rhs.input.len() =>
        {
            lhs.input
                .iter()
                .copied()
                .zip(rhs.input.iter().copied())
                .all(|(lhs, rhs)| {
                    unify_schematic_type(store, lhs, rhs, named_substitutions, unifier)
                })
                && unify_schematic_type(store, lhs.output, rhs.output, named_substitutions, unifier)
                && callback_error_pair(lhs, rhs).is_none_or(|(expected, actual)| {
                    unify_schematic_type(store, expected, actual, named_substitutions, unifier)
                })
        }
        (
            Some(Type::Applied {
                constructor: lhs_constructor,
                args: lhs_args,
            }),
            Some(Type::Applied {
                constructor: rhs_constructor,
                args: rhs_args,
            }),
        ) if constructors_match(store, *lhs_constructor, *rhs_constructor)
            && lhs_args.len() == rhs_args.len() =>
        {
            lhs_args
                .iter()
                .copied()
                .zip(rhs_args.iter().copied())
                .all(|(lhs, rhs)| {
                    unify_schematic_type(store, lhs, rhs, named_substitutions, unifier)
                })
        }
        _ => unifier.unify(schematic, actual).is_ok(),
    }
}

fn continuation_context_accepts(
    expected: &crate::ContinuationType,
    actual: &crate::ContinuationType,
) -> bool {
    expected.residual_effects.as_ref().is_none_or(|expected| {
        actual.residual_effects.as_ref().is_some_and(|actual| {
            expected.tail == actual.tail
                && expected
                    .effects
                    .iter()
                    .all(|effect| actual.effects.contains(effect))
                && actual
                    .effects
                    .iter()
                    .all(|effect| expected.effects.contains(effect))
        })
    })
}

fn unresolved_output_schematics_are_input_bound(
    store: &TypeStore,
    output: TypeId,
    inputs: &[TypeId],
    substitutions: &TypeBindings,
) -> bool {
    let mut output_vars = Vec::new();
    collect_unresolved_schematic_names(store, output, substitutions, &mut output_vars);
    if output_vars.is_empty() {
        return true;
    }
    output_vars.into_iter().all(|name| {
        inputs
            .iter()
            .any(|input| contains_schematic_name(store, *input, &name))
    })
}

fn collect_unresolved_schematic_names(
    store: &TypeStore,
    ty: TypeId,
    substitutions: &TypeBindings,
    out: &mut Vec<String>,
) {
    match store.get(ty) {
        Some(Type::Named(name))
            if store.parameter_identity(ty).is_none() && substitutions.is_parameter(name) =>
        {
            if !substitutions.contains_key(&name.name) && !out.contains(&name.name) {
                out.push(name.name.clone());
            }
        }
        Some(Type::Array(inner))
        | Some(Type::List(inner))
        | Some(Type::Set(inner))
        | Some(Type::Slice(inner))
        | Some(Type::Option(inner))
        | Some(Type::Message(inner))
        | Some(Type::Schema(inner))
        | Some(Type::MemorySelection(inner))
        | Some(Type::MemoryRegion(inner))
        | Some(Type::Range { index: inner })
        | Some(Type::Trust { inner, .. }) => {
            collect_unresolved_schematic_names(store, *inner, substitutions, out);
        }
        Some(Type::Task(task)) => {
            collect_unresolved_schematic_names(store, task.output, substitutions, out)
        }
        Some(Type::Map { key, value }) | Some(Type::Store { key, value }) => {
            collect_unresolved_schematic_names(store, *key, substitutions, out);
            collect_unresolved_schematic_names(store, *value, substitutions, out);
        }
        Some(Type::Result { ok, err }) => {
            collect_unresolved_schematic_names(store, *ok, substitutions, out);
            collect_unresolved_schematic_names(store, *err, substitutions, out);
        }
        Some(Type::Tuple(elements)) => {
            for element in elements {
                collect_unresolved_schematic_names(store, *element, substitutions, out);
            }
        }
        Some(Type::Function(flow)) => {
            for input in &flow.input {
                collect_unresolved_schematic_names(store, *input, substitutions, out);
            }
            collect_unresolved_schematic_names(store, flow.output, substitutions, out);
        }
        Some(Type::Applied { args, .. }) => {
            for arg in args {
                collect_unresolved_schematic_names(store, *arg, substitutions, out);
            }
        }
        _ => {}
    }
}

fn contains_schematic_name(store: &TypeStore, ty: TypeId, needle: &str) -> bool {
    match store.get(ty) {
        Some(Type::Named(name))
            if store.parameter_identity(ty).is_none() && name.name == needle =>
        {
            true
        }
        Some(Type::Array(inner))
        | Some(Type::List(inner))
        | Some(Type::Set(inner))
        | Some(Type::Slice(inner))
        | Some(Type::Option(inner))
        | Some(Type::Message(inner))
        | Some(Type::Schema(inner))
        | Some(Type::MemorySelection(inner))
        | Some(Type::MemoryRegion(inner))
        | Some(Type::Range { index: inner })
        | Some(Type::Trust { inner, .. }) => contains_schematic_name(store, *inner, needle),
        Some(Type::Task(task)) => contains_schematic_name(store, task.output, needle),
        Some(Type::Map { key, value }) | Some(Type::Store { key, value }) => {
            contains_schematic_name(store, *key, needle)
                || contains_schematic_name(store, *value, needle)
        }
        Some(Type::Result { ok, err }) => {
            contains_schematic_name(store, *ok, needle)
                || contains_schematic_name(store, *err, needle)
        }
        Some(Type::Tuple(elements)) => elements
            .iter()
            .any(|element| contains_schematic_name(store, *element, needle)),
        Some(Type::Function(flow)) => {
            flow.input
                .iter()
                .any(|input| contains_schematic_name(store, *input, needle))
                || contains_schematic_name(store, flow.output, needle)
        }
        Some(Type::Applied { args, .. }) => args
            .iter()
            .any(|arg| contains_schematic_name(store, *arg, needle)),
        _ => false,
    }
}

fn inputs_contain_fresh_type_var(store: &TypeStore, inputs: &[TypeId]) -> bool {
    inputs
        .iter()
        .any(|input| contains_fresh_type_var(store, *input))
}

fn contains_fresh_type_var(store: &TypeStore, ty: TypeId) -> bool {
    match store.get(ty) {
        Some(Type::Var(_)) => true,
        Some(Type::Array(inner))
        | Some(Type::List(inner))
        | Some(Type::Set(inner))
        | Some(Type::Slice(inner))
        | Some(Type::Option(inner))
        | Some(Type::Message(inner))
        | Some(Type::Schema(inner))
        | Some(Type::MemorySelection(inner))
        | Some(Type::MemoryRegion(inner))
        | Some(Type::Range { index: inner })
        | Some(Type::Trust { inner, .. }) => contains_fresh_type_var(store, *inner),
        Some(Type::Map { key, value }) | Some(Type::Store { key, value }) => {
            contains_fresh_type_var(store, *key) || contains_fresh_type_var(store, *value)
        }
        Some(Type::Result { ok, err }) => {
            contains_fresh_type_var(store, *ok) || contains_fresh_type_var(store, *err)
        }
        Some(Type::Tuple(elements)) => elements
            .iter()
            .any(|element| contains_fresh_type_var(store, *element)),
        Some(Type::Function(flow)) => {
            flow.input
                .iter()
                .any(|input| contains_fresh_type_var(store, *input))
                || contains_fresh_type_var(store, flow.output)
        }
        _ => false,
    }
}

struct NominalConstructorCall {
    target: TypeId,
    representation: TypeId,
    substitutions: TypeBindings,
}

fn nominal_constructor_signature(
    store: &TypeStore,
    callee: TypeId,
    explicit_generic_args: &[TypeId],
) -> Option<NominalConstructorCall> {
    match store.get(callee)? {
        Type::Nominal(nominal) => Some(NominalConstructorCall {
            target: callee,
            representation: nominal.representation?,
            substitutions: explicit_nominal_constructor_substitutions(
                &nominal.params,
                explicit_generic_args,
            ),
        }),
        Type::Applied { constructor, args } => {
            let constructor_type = TypeId(constructor.0);
            let Type::Nominal(nominal) = store.get(constructor_type)? else {
                return None;
            };
            let representation = nominal.representation?;
            Some(NominalConstructorCall {
                target: callee,
                representation,
                substitutions: explicit_nominal_constructor_substitutions(&nominal.params, args),
            })
        }
        _ => None,
    }
}

fn explicit_nominal_constructor_substitutions(
    params: &[String],
    explicit_generic_args: &[TypeId],
) -> TypeBindings {
    TypeBindings::new(
        params
            .iter()
            .cloned()
            .zip(explicit_generic_args.iter().copied())
            .collect(),
        params,
    )
}

fn solve_nominal_constructor_call(
    store: &TypeStore,
    constructor: NominalConstructorCall,
    args: &[TypeId],
    output: TypeId,
    origin: ConstraintOrigin,
    mut report: SolverReport,
) -> SolverReport {
    if args.len() != 1 {
        report.push(SolverFailure {
            code: etas_core::TypeDiagnosticCode::ArityMismatch,
            span: origin.span,
            message: format!("nominal constructor expects 1 argument, got {}", args.len()),
        });
        return report;
    }
    let mut substitutions = constructor.substitutions;
    if !is_assignable_to_schematic(
        store,
        args[0],
        constructor.representation,
        &mut substitutions,
        &report.substitutions,
    ) {
        report.push(SolverFailure {
            code: etas_core::TypeDiagnosticCode::TypeMismatch,
            span: origin.span,
            message: "nominal constructor argument does not match representation type".to_owned(),
        });
        return report;
    }
    let mut argument_unifier = TypeUnifier::with_substitution(store, report.substitutions.clone());
    if unify_schematic_type(
        store,
        constructor.representation,
        args[0],
        &substitutions,
        &mut argument_unifier,
    ) {
        merge_substitution_or_report(store, &mut report, argument_unifier.substitution(), origin);
    }
    let mut output_unifier = TypeUnifier::with_substitution(store, report.substitutions.clone());
    if output_unifier.unify(constructor.target, output).is_ok() {
        merge_substitution_or_report(store, &mut report, output_unifier.substitution(), origin);
    } else {
        report.push(SolverFailure {
            code: etas_core::TypeDiagnosticCode::TypeMismatch,
            span: origin.span,
            message: format!(
                "nominal constructor result type `{}` does not match expected output `{}`",
                display_type(store, constructor.target),
                display_type(store, output)
            ),
        });
    }
    report
}

fn merge_substitution_or_report(
    store: &TypeStore,
    report: &mut SolverReport,
    incoming: &crate::Substitution,
    origin: ConstraintOrigin,
) {
    for (var, incoming_ty) in incoming.iter() {
        if let Some(existing_ty) = report.substitutions.get(var) {
            let mut unifier = TypeUnifier::new(store);
            if unifier.unify(existing_ty, incoming_ty).is_err() {
                report.push(SolverFailure {
                    code: etas_core::TypeDiagnosticCode::TypeMismatch,
                    span: origin.span,
                    message: format!(
                        "inferred generic type constraints are inconsistent: `{}` conflicts with `{}`",
                        display_type(store, existing_ty),
                        display_type(store, incoming_ty)
                    ),
                });
                continue;
            }
            report.substitutions.extend(unifier.substitution());
            report.substitutions.insert(var, existing_ty);
            continue;
        }
        report.substitutions.insert(var, incoming_ty);
    }
}

fn apply_explicit_generic_args(
    store: &TypeStore,
    flow: &crate::FlowType,
    generic_param_names: &[String],
    explicit_generic_args: &[TypeId],
    substitutions: &mut TypeBindings,
) {
    if explicit_generic_args.is_empty() {
        return;
    }
    if !generic_param_names.is_empty() {
        for (name, ty) in generic_param_names
            .iter()
            .cloned()
            .zip(explicit_generic_args.iter().copied())
        {
            substitutions.entry(name).or_insert(ty);
        }
        return;
    }
    let mut params = Vec::<String>::new();
    for ty in flow
        .input
        .iter()
        .copied()
        .chain(std::iter::once(flow.output))
    {
        collect_schematic_type_vars(store, ty, &mut params);
    }
    for (name, ty) in params
        .into_iter()
        .zip(explicit_generic_args.iter().copied())
    {
        substitutions.entry(name).or_insert(ty);
    }
}

fn collect_schematic_type_vars(store: &TypeStore, ty: TypeId, out: &mut Vec<String>) {
    match store.get(ty) {
        Some(Type::Named(name))
            if store.parameter_identity(ty).is_none() && is_source_or_legacy_parameter(name) =>
        {
            if !out.contains(&name.name) {
                out.push(name.name.clone());
            }
        }
        Some(Type::Array(inner))
        | Some(Type::List(inner))
        | Some(Type::Set(inner))
        | Some(Type::Slice(inner))
        | Some(Type::Option(inner))
        | Some(Type::Message(inner))
        | Some(Type::Schema(inner))
        | Some(Type::MemorySelection(inner))
        | Some(Type::MemoryRegion(inner))
        | Some(Type::Range { index: inner })
        | Some(Type::Trust { inner, .. }) => collect_schematic_type_vars(store, *inner, out),
        Some(Type::Map { key, value }) | Some(Type::Store { key, value }) => {
            collect_schematic_type_vars(store, *key, out);
            collect_schematic_type_vars(store, *value, out);
        }
        Some(Type::Result { ok, err }) => {
            collect_schematic_type_vars(store, *ok, out);
            collect_schematic_type_vars(store, *err, out);
        }
        Some(Type::Tuple(elements)) => {
            for element in elements {
                collect_schematic_type_vars(store, *element, out);
            }
        }
        Some(Type::Record(record)) => {
            for field in &record.fields {
                collect_schematic_type_vars(store, field.ty, out);
            }
        }
        Some(Type::Function(flow)) => {
            for input in &flow.input {
                collect_schematic_type_vars(store, *input, out);
            }
            collect_schematic_type_vars(store, flow.output, out);
        }
        Some(Type::Nominal(nominal)) => {
            if let Some(representation) = nominal.representation {
                collect_schematic_type_vars(store, representation, out);
            }
        }
        Some(Type::Applied { args, .. }) => {
            for arg in args {
                collect_schematic_type_vars(store, *arg, out);
            }
        }
        Some(Type::Refined { base, .. }) => collect_schematic_type_vars(store, *base, out),
        Some(Type::ResourceHandle(crate::ResourceHandleType::MemoryRegion { schema })) => {
            collect_schematic_type_vars(store, *schema, out);
        }
        Some(Type::ResourceHandle(crate::ResourceHandleType::ExternalTool { signature })) => {
            collect_schematic_type_vars(store, *signature, out);
        }
        Some(Type::ResourceHandle(crate::ResourceHandleType::Other { args, .. })) => {
            for arg in args {
                collect_schematic_type_vars(store, *arg, out);
            }
        }
        _ => {}
    }
}

fn infer_type_substitution(
    store: &TypeStore,
    expected: TypeId,
    actual: TypeId,
    substitutions: &mut TypeBindings,
) {
    match store.get(expected) {
        Some(Type::Named(name))
            if store.parameter_identity(expected).is_none() && substitutions.is_parameter(name) =>
        {
            if expected == actual {
                return;
            }
            substitutions.entry(name.name.clone()).or_insert(actual);
        }
        Some(Type::Function(expected)) => {
            if let Some(Type::Function(actual)) = store.get(actual)
                && let Some((expected, actual)) = callback_error_pair(expected, actual)
            {
                infer_type_substitution(store, expected, actual, substitutions);
            }
        }
        Some(Type::Array(expected)) => {
            if let Some(Type::Array(actual)) = store.get(actual) {
                infer_type_substitution(store, *expected, *actual, substitutions);
            }
        }
        Some(Type::List(expected)) => {
            if let Some(Type::List(actual)) = store.get(actual) {
                infer_type_substitution(store, *expected, *actual, substitutions);
            }
        }
        Some(Type::Set(expected)) => {
            if let Some(Type::Set(actual)) = store.get(actual) {
                infer_type_substitution(store, *expected, *actual, substitutions);
            }
        }
        Some(Type::Slice(expected)) => {
            if let Some(Type::Slice(actual)) = store.get(actual) {
                infer_type_substitution(store, *expected, *actual, substitutions);
            }
        }
        Some(Type::Option(expected)) => {
            if let Some(Type::Option(actual)) = store.get(actual) {
                infer_type_substitution(store, *expected, *actual, substitutions);
            }
        }
        Some(Type::Schema(expected)) => {
            if let Some(Type::Schema(actual)) = store.get(actual) {
                infer_type_substitution(store, *expected, *actual, substitutions);
            }
        }
        Some(Type::Trust {
            wrapper: expected_wrapper,
            inner: expected,
        }) => {
            if let Some(Type::Trust {
                wrapper: actual_wrapper,
                inner: actual,
            }) = store.get(actual)
                && expected_wrapper == actual_wrapper
            {
                infer_type_substitution(store, *expected, *actual, substitutions);
            }
        }
        Some(Type::Message(expected)) => {
            if let Some(Type::Message(actual)) = store.get(actual) {
                infer_type_substitution(store, *expected, *actual, substitutions);
            }
        }
        Some(Type::MemorySelection(expected)) => {
            if let Some(Type::MemorySelection(actual)) = store.get(actual) {
                infer_type_substitution(store, *expected, *actual, substitutions);
            }
        }
        Some(Type::MemoryRegion(expected)) => {
            if let Some(Type::MemoryRegion(actual)) = store.get(actual) {
                infer_type_substitution(store, *expected, *actual, substitutions);
            }
        }
        Some(Type::Range { index: expected }) => {
            if let Some(Type::Range { index: actual }) = store.get(actual) {
                infer_type_substitution(store, *expected, *actual, substitutions);
            }
        }
        Some(Type::Result {
            ok: expected_ok,
            err: expected_err,
        }) => {
            if let Some(Type::Result {
                ok: actual_ok,
                err: actual_err,
            }) = store.get(actual)
            {
                infer_type_substitution(store, *expected_ok, *actual_ok, substitutions);
                infer_type_substitution(store, *expected_err, *actual_err, substitutions);
            }
        }
        Some(Type::Map {
            key: expected_key,
            value: expected_value,
        }) => {
            if let Some(Type::Map {
                key: actual_key,
                value: actual_value,
            }) = store.get(actual)
            {
                infer_type_substitution(store, *expected_key, *actual_key, substitutions);
                infer_type_substitution(store, *expected_value, *actual_value, substitutions);
            }
        }
        Some(Type::Store {
            key: expected_key,
            value: expected_value,
        }) => {
            if let Some(Type::Store {
                key: actual_key,
                value: actual_value,
            }) = store.get(actual)
            {
                infer_type_substitution(store, *expected_key, *actual_key, substitutions);
                infer_type_substitution(store, *expected_value, *actual_value, substitutions);
            }
        }
        Some(Type::Task(expected)) => {
            if let Some(Type::Task(actual)) = store.get(actual) {
                infer_type_substitution(store, expected.output, actual.output, substitutions);
            }
        }
        Some(Type::Handler(expected)) => {
            if let Some(Type::Handler(actual)) = store.get(actual)
                && let (Some(expected), Some(actual)) = (expected.result, actual.result)
            {
                infer_type_substitution(store, expected, actual, substitutions);
            }
        }
        Some(Type::Continuation(expected)) => {
            if let Some(Type::Continuation(actual)) = store.get(actual) {
                infer_type_substitution(
                    store,
                    expected.action_output,
                    actual.action_output,
                    substitutions,
                );
                if let (Some(expected), Some(actual)) =
                    (expected.handled_answer, actual.handled_answer)
                {
                    infer_type_substitution(store, expected, actual, substitutions);
                }
            }
        }
        Some(Type::Tuple(expected_elements)) => {
            if let Some(Type::Tuple(actual_elements)) = store.get(actual) {
                for (expected, actual) in expected_elements
                    .iter()
                    .copied()
                    .zip(actual_elements.iter().copied())
                {
                    infer_type_substitution(store, expected, actual, substitutions);
                }
            }
        }
        Some(Type::Applied {
            constructor: expected_constructor,
            args: expected_args,
        }) => match store.get(actual) {
            Some(Type::Applied {
                constructor: actual_constructor,
                args: actual_args,
            }) if constructors_match(store, *expected_constructor, *actual_constructor)
                && expected_args.len() == actual_args.len() =>
            {
                for (expected, actual) in expected_args
                    .iter()
                    .copied()
                    .zip(actual_args.iter().copied())
                {
                    infer_type_substitution(store, expected, actual, substitutions);
                }
            }
            _ => {}
        },
        _ => {}
    }
}

fn is_assignable_to_schematic(
    store: &TypeStore,
    actual: TypeId,
    expected: TypeId,
    substitutions: &mut TypeBindings,
    solved: &crate::Substitution,
) -> bool {
    if let Some(Type::Var(var)) = store.get(expected)
        && let Some(bound) = solved.get(*var).filter(|bound| *bound != expected)
    {
        return is_assignable_to_schematic(store, actual, bound, substitutions, solved);
    }
    if let Some(Type::Var(var)) = store.get(actual)
        && let Some(bound) = solved.get(*var).filter(|bound| *bound != actual)
    {
        return is_assignable_to_schematic(store, bound, expected, substitutions, solved);
    }
    if matches!(
        store.get(actual),
        Some(Type::Primitive(crate::PrimitiveType::Never))
    ) {
        return true;
    }
    match store.get(expected) {
        Some(Type::Var(_)) => true,
        Some(Type::Named(name))
            if store.parameter_identity(expected).is_none() && substitutions.is_parameter(name) =>
        {
            if expected == actual {
                return true;
            }
            if let Some(bound) = substitutions.get(&name.name).copied() {
                if bound == expected {
                    is_assignable(store, actual, bound)
                } else {
                    is_assignable_to_schematic(store, actual, bound, substitutions, solved)
                }
            } else {
                substitutions.insert(name.name.clone(), actual);
                true
            }
        }
        Some(Type::Array(expected)) => match store.get(actual) {
            Some(Type::Array(actual)) => {
                is_assignable_to_schematic(store, *actual, *expected, substitutions, solved)
            }
            _ => false,
        },
        Some(Type::List(expected)) => match store.get(actual) {
            Some(Type::List(actual)) => {
                is_assignable_to_schematic(store, *actual, *expected, substitutions, solved)
            }
            _ => false,
        },
        Some(Type::Set(expected)) => match store.get(actual) {
            Some(Type::Set(actual)) => {
                is_assignable_to_schematic(store, *actual, *expected, substitutions, solved)
            }
            _ => false,
        },
        Some(Type::Slice(expected)) => match store.get(actual) {
            Some(Type::Slice(actual)) => {
                is_assignable_to_schematic(store, *actual, *expected, substitutions, solved)
            }
            _ => false,
        },
        Some(Type::Option(expected)) => match store.get(actual) {
            Some(Type::Option(actual)) => {
                is_assignable_to_schematic(store, *actual, *expected, substitutions, solved)
            }
            _ => false,
        },
        Some(Type::Schema(expected)) => match store.get(actual) {
            Some(Type::Schema(actual)) => {
                is_assignable_to_schematic(store, *actual, *expected, substitutions, solved)
            }
            _ => false,
        },
        Some(Type::Trust {
            wrapper: expected_wrapper,
            inner: expected,
        }) => match store.get(actual) {
            Some(Type::Trust {
                wrapper: actual_wrapper,
                inner: actual,
            }) if expected_wrapper == actual_wrapper => {
                is_assignable_to_schematic(store, *actual, *expected, substitutions, solved)
            }
            _ => false,
        },
        Some(Type::Message(expected)) => match store.get(actual) {
            Some(Type::Message(actual)) => {
                is_assignable_to_schematic(store, *actual, *expected, substitutions, solved)
            }
            _ => false,
        },
        Some(Type::MemorySelection(expected)) => match store.get(actual) {
            Some(Type::MemorySelection(actual)) => {
                is_assignable_to_schematic(store, *actual, *expected, substitutions, solved)
            }
            _ => false,
        },
        Some(Type::MemoryRegion(expected)) => match store.get(actual) {
            Some(Type::MemoryRegion(actual)) => {
                is_assignable_to_schematic(store, *actual, *expected, substitutions, solved)
            }
            _ => false,
        },
        Some(Type::Range { index: expected }) => match store.get(actual) {
            Some(Type::Range { index: actual }) => {
                is_assignable_to_schematic(store, *actual, *expected, substitutions, solved)
            }
            _ => false,
        },
        Some(Type::Map {
            key: expected_key,
            value: expected_value,
        }) => match store.get(actual) {
            Some(Type::Map {
                key: actual_key,
                value: actual_value,
            }) => {
                is_assignable_to_schematic(store, *actual_key, *expected_key, substitutions, solved)
                    && is_assignable_to_schematic(
                        store,
                        *actual_value,
                        *expected_value,
                        substitutions,
                        solved,
                    )
            }
            _ => false,
        },
        Some(Type::Store {
            key: expected_key,
            value: expected_value,
        }) => match store.get(actual) {
            Some(Type::Store {
                key: actual_key,
                value: actual_value,
            }) => {
                is_assignable_to_schematic(store, *actual_key, *expected_key, substitutions, solved)
                    && is_assignable_to_schematic(
                        store,
                        *actual_value,
                        *expected_value,
                        substitutions,
                        solved,
                    )
            }
            _ => false,
        },
        Some(Type::Result {
            ok: expected_ok,
            err: expected_err,
        }) => match store.get(actual) {
            Some(Type::Result {
                ok: actual_ok,
                err: actual_err,
            }) => {
                is_assignable_to_schematic(store, *actual_ok, *expected_ok, substitutions, solved)
                    && is_assignable_to_schematic(
                        store,
                        *actual_err,
                        *expected_err,
                        substitutions,
                        solved,
                    )
            }
            _ => false,
        },
        Some(Type::Record(expected)) => match store.get(actual) {
            Some(Type::Record(actual)) if expected.fields.len() == actual.fields.len() => {
                expected.fields.iter().all(|field| {
                    actual
                        .fields
                        .iter()
                        .find(|other| other.name == field.name)
                        .is_some_and(|other| {
                            is_assignable_to_schematic(
                                store,
                                other.ty,
                                field.ty,
                                substitutions,
                                solved,
                            )
                        })
                })
            }
            _ => false,
        },
        Some(Type::Tuple(expected_elements)) => match store.get(actual) {
            Some(Type::Tuple(actual_elements))
                if actual_elements.len() == expected_elements.len() =>
            {
                actual_elements
                    .iter()
                    .copied()
                    .zip(expected_elements.iter().copied())
                    .all(|(actual, expected)| {
                        is_assignable_to_schematic(store, actual, expected, substitutions, solved)
                    })
            }
            _ => false,
        },
        Some(Type::Task(expected)) => match store.get(actual) {
            Some(Type::Task(actual)) => is_assignable_to_schematic(
                store,
                actual.output,
                expected.output,
                substitutions,
                solved,
            ),
            Some(Type::Primitive(crate::PrimitiveType::Never)) => true,
            _ => false,
        },
        Some(Type::Handler(expected)) => match store.get(actual) {
            Some(Type::Handler(actual)) => match (actual.result, expected.result) {
                (Some(actual), Some(expected)) => {
                    is_assignable_to_schematic(store, actual, expected, substitutions, solved)
                }
                _ => true,
            },
            _ => false,
        },
        Some(Type::Continuation(expected)) => match store.get(actual) {
            Some(Type::Continuation(actual)) => {
                continuation_context_accepts(expected, actual)
                    && is_assignable_to_schematic(
                        store,
                        actual.action_output,
                        expected.action_output,
                        substitutions,
                        solved,
                    )
                    && match (expected.handled_answer, actual.handled_answer) {
                        (Some(expected), Some(actual)) => is_assignable_to_schematic(
                            store,
                            actual,
                            expected,
                            substitutions,
                            solved,
                        ),
                        (None, _) => true,
                        _ => false,
                    }
            }
            Some(Type::Primitive(crate::PrimitiveType::Never)) => true,
            _ => false,
        },
        Some(Type::Function(expected)) => match store.get(actual) {
            Some(Type::Function(actual)) if expected.input.len() == actual.input.len() => {
                actual
                    .input
                    .iter()
                    .copied()
                    .zip(expected.input.iter().copied())
                    .all(|(actual, expected)| {
                        is_assignable_to_schematic(store, actual, expected, substitutions, solved)
                    })
                    && is_assignable_to_schematic(
                        store,
                        actual.output,
                        expected.output,
                        substitutions,
                        solved,
                    )
            }
            Some(Type::Primitive(crate::PrimitiveType::Never)) => true,
            _ => false,
        },
        Some(Type::Applied {
            constructor: expected_constructor,
            args: expected_args,
        }) => match store.get(actual) {
            Some(Type::Applied {
                constructor: actual_constructor,
                args: actual_args,
            }) if constructors_match(store, *expected_constructor, *actual_constructor)
                && expected_args.len() == actual_args.len() =>
            {
                actual_args
                    .iter()
                    .copied()
                    .zip(expected_args.iter().copied())
                    .all(|(actual, expected)| {
                        is_assignable_to_schematic(store, actual, expected, substitutions, solved)
                    })
            }
            _ => false,
        },
        _ => is_assignable(store, actual, expected),
    }
}

fn is_schematic_assignable_to(
    store: &TypeStore,
    from: TypeId,
    to: TypeId,
    substitutions: &mut TypeBindings,
    solver_substitutions: &crate::Substitution,
) -> bool {
    match store.get(from) {
        Some(Type::Var(var)) => solver_substitutions
            .get(*var)
            .is_some_and(|resolved| resolved != from && is_assignable(store, resolved, to)),
        Some(Type::Named(name))
            if store.parameter_identity(from).is_none() && substitutions.is_parameter(name) =>
        {
            substitutions
                .get(&name.name)
                .copied()
                .is_some_and(|from| is_assignable(store, from, to))
        }
        Some(Type::Task(from)) => match store.get(to) {
            Some(Type::Task(to)) => is_schematic_assignable_to(
                store,
                from.output,
                to.output,
                substitutions,
                solver_substitutions,
            ),
            _ => false,
        },
        Some(Type::Handler(from)) => match store.get(to) {
            Some(Type::Handler(to)) => match (from.result, to.result) {
                (Some(from), Some(to)) => {
                    is_schematic_assignable_to(store, from, to, substitutions, solver_substitutions)
                }
                _ => true,
            },
            _ => false,
        },
        Some(Type::Array(from)) => match store.get(to) {
            Some(Type::Array(to)) => {
                is_schematic_assignable_to(store, *from, *to, substitutions, solver_substitutions)
            }
            _ => false,
        },
        Some(Type::List(from)) => match store.get(to) {
            Some(Type::List(to)) => {
                is_schematic_assignable_to(store, *from, *to, substitutions, solver_substitutions)
            }
            _ => false,
        },
        Some(Type::Set(from)) => match store.get(to) {
            Some(Type::Set(to)) => {
                is_schematic_assignable_to(store, *from, *to, substitutions, solver_substitutions)
            }
            _ => false,
        },
        Some(Type::Slice(from)) => match store.get(to) {
            Some(Type::Slice(to)) => {
                is_schematic_assignable_to(store, *from, *to, substitutions, solver_substitutions)
            }
            _ => false,
        },
        Some(Type::Option(from)) => match store.get(to) {
            Some(Type::Option(to)) => {
                is_schematic_assignable_to(store, *from, *to, substitutions, solver_substitutions)
            }
            _ => false,
        },
        Some(Type::Schema(from)) => match store.get(to) {
            Some(Type::Schema(to)) => {
                is_schematic_assignable_to(store, *from, *to, substitutions, solver_substitutions)
            }
            _ => false,
        },
        Some(Type::Trust {
            wrapper: from_wrapper,
            inner: from,
        }) => match store.get(to) {
            Some(Type::Trust { wrapper, inner }) if from_wrapper == wrapper => {
                is_schematic_assignable_to(
                    store,
                    *from,
                    *inner,
                    substitutions,
                    solver_substitutions,
                )
            }
            _ => false,
        },
        Some(Type::Message(from)) => match store.get(to) {
            Some(Type::Message(to)) => {
                is_schematic_assignable_to(store, *from, *to, substitutions, solver_substitutions)
            }
            _ => false,
        },
        Some(Type::MemorySelection(from)) => match store.get(to) {
            Some(Type::MemorySelection(to)) => {
                is_schematic_assignable_to(store, *from, *to, substitutions, solver_substitutions)
            }
            _ => false,
        },
        Some(Type::MemoryRegion(from)) => match store.get(to) {
            Some(Type::MemoryRegion(to)) => {
                is_schematic_assignable_to(store, *from, *to, substitutions, solver_substitutions)
            }
            _ => false,
        },
        Some(Type::Range { index: from }) => match store.get(to) {
            Some(Type::Range { index: to }) => {
                is_schematic_assignable_to(store, *from, *to, substitutions, solver_substitutions)
            }
            _ => false,
        },
        Some(Type::Map {
            key: from_key,
            value: from_value,
        }) => match store.get(to) {
            Some(Type::Map { key, value }) => {
                is_schematic_assignable_to(
                    store,
                    *from_key,
                    *key,
                    substitutions,
                    solver_substitutions,
                ) && is_schematic_assignable_to(
                    store,
                    *from_value,
                    *value,
                    substitutions,
                    solver_substitutions,
                )
            }
            _ => false,
        },
        Some(Type::Store {
            key: from_key,
            value: from_value,
        }) => match store.get(to) {
            Some(Type::Store { key, value }) => {
                is_schematic_assignable_to(
                    store,
                    *from_key,
                    *key,
                    substitutions,
                    solver_substitutions,
                ) && is_schematic_assignable_to(
                    store,
                    *from_value,
                    *value,
                    substitutions,
                    solver_substitutions,
                )
            }
            _ => false,
        },
        Some(Type::Result {
            ok: from_ok,
            err: from_err,
        }) => match store.get(to) {
            Some(Type::Result { ok, err }) => {
                is_schematic_assignable_to(
                    store,
                    *from_ok,
                    *ok,
                    substitutions,
                    solver_substitutions,
                ) && is_schematic_assignable_to(
                    store,
                    *from_err,
                    *err,
                    substitutions,
                    solver_substitutions,
                )
            }
            _ => false,
        },
        Some(Type::Tuple(from_elements)) => match store.get(to) {
            Some(Type::Tuple(to_elements)) if from_elements.len() == to_elements.len() => {
                from_elements
                    .iter()
                    .copied()
                    .zip(to_elements.iter().copied())
                    .all(|(from, to)| {
                        is_schematic_assignable_to(
                            store,
                            from,
                            to,
                            substitutions,
                            solver_substitutions,
                        )
                    })
            }
            _ => false,
        },
        Some(Type::Function(from_flow)) => match store.get(to) {
            Some(Type::Function(to_flow)) if from_flow.input.len() == to_flow.input.len() => {
                from_flow
                    .input
                    .iter()
                    .copied()
                    .zip(to_flow.input.iter().copied())
                    .all(|(from, to)| {
                        is_schematic_assignable_to(
                            store,
                            from,
                            to,
                            substitutions,
                            solver_substitutions,
                        )
                    })
                    && is_schematic_assignable_to(
                        store,
                        from_flow.output,
                        to_flow.output,
                        substitutions,
                        solver_substitutions,
                    )
            }
            _ => false,
        },
        Some(Type::Applied {
            constructor: from_constructor,
            args: from_args,
        }) => match store.get(to) {
            Some(Type::Applied {
                constructor: to_constructor,
                args: to_args,
            }) if constructors_match(store, *from_constructor, *to_constructor)
                && from_args.len() == to_args.len() =>
            {
                from_args
                    .iter()
                    .copied()
                    .zip(to_args.iter().copied())
                    .all(|(from, to)| {
                        is_schematic_assignable_to(
                            store,
                            from,
                            to,
                            substitutions,
                            solver_substitutions,
                        )
                    })
            }
            _ => false,
        },
        Some(Type::ResourceHandle(crate::ResourceHandleType::MemoryRegion { schema: from })) => {
            match store.get(to) {
                Some(Type::ResourceHandle(crate::ResourceHandleType::MemoryRegion {
                    schema: to,
                })) => is_schematic_assignable_to(
                    store,
                    *from,
                    *to,
                    substitutions,
                    solver_substitutions,
                ),
                _ => false,
            }
        }
        Some(Type::ResourceHandle(crate::ResourceHandleType::ExternalTool { signature: from })) => {
            match store.get(to) {
                Some(Type::ResourceHandle(crate::ResourceHandleType::ExternalTool {
                    signature: to,
                })) => is_schematic_assignable_to(
                    store,
                    *from,
                    *to,
                    substitutions,
                    solver_substitutions,
                ),
                _ => false,
            }
        }
        Some(Type::ResourceHandle(crate::ResourceHandleType::Other {
            name: from_name,
            args: from_args,
        })) => match store.get(to) {
            Some(Type::ResourceHandle(crate::ResourceHandleType::Other {
                name: to_name,
                args: to_args,
            })) if from_name == to_name && from_args.len() == to_args.len() => from_args
                .iter()
                .copied()
                .zip(to_args.iter().copied())
                .all(|(from, to)| {
                    is_schematic_assignable_to(store, from, to, substitutions, solver_substitutions)
                }),
            _ => false,
        },
        _ => is_assignable(store, from, to),
    }
}

fn constructors_match(
    store: &TypeStore,
    lhs: crate::TypeConstructorId,
    rhs: crate::TypeConstructorId,
) -> bool {
    if lhs == rhs {
        return true;
    }
    let mut unifier = TypeUnifier::new(store);
    unifier.unify(TypeId(lhs.0), TypeId(rhs.0)).is_ok()
}

fn is_source_or_legacy_parameter(name: &crate::NamedTypeRef) -> bool {
    if name.source_parameter.is_some() {
        return true;
    }
    let mut chars = name.name.chars();
    matches!(chars.next(), Some(ch) if ch.is_ascii_uppercase()) && chars.next().is_none()
}

#[cfg(test)]
mod canonical_parameter_tests {
    use super::*;

    #[test]
    fn unrelated_named_substitution_cannot_capture_checked_binder() {
        let owner = etas_code::DefinitionKey::new(
            etas_code::PackageKey::from_name_and_version("caller", "1.0.0").unwrap(),
            vec!["app".into()],
            vec!["Tree".into()],
            etas_code::DefinitionKind::Type,
        )
        .unwrap();
        let mut types = crate::TypeInterner::new();
        let parameter = types
            .intern_canonical_parameter(
                crate::ty::CanonicalTypeParameterIdentity::new(owner, 0).unwrap(),
                "T".into(),
            )
            .unwrap();
        let boolean = types.primitive(crate::PrimitiveType::Bool);
        let mut names = TypeBindings::new(HashMap::new(), &[]);
        infer_type_substitution(types.store(), parameter, boolean, &mut names);
        assert!(names.is_empty());
        let mut unifier = TypeUnifier::new(types.store());
        assert!(!unify_schematic_type(
            types.store(),
            parameter,
            boolean,
            &TypeBindings::new(HashMap::from([("T".into(), boolean)]), &["T".into()]),
            &mut unifier,
        ));
    }
}
