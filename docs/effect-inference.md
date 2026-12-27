# Effect inference and revision reuse

The frontend checks typed HIR. It solves mutually recursive units to a
fixed point, materializes their facts, checks contracts, and builds and
verifies residual monitor plans. The optimizer consumes the checked output.

## Within a check

A checked revision shares immutable callable and type indexes. A worker
owns its local transfer state, observed dependencies and output. It can
publish an independent component only after its callees are ready and its
observed reads and writes satisfy the isolation check. The scheduler
estimates work from the checked program, limits the number of partitions
to the request budget and keeps cheap batches on the calling thread.
Shared state, unresolved calls and retries can require serial evaluation.

The solver publishes an EffectDelta after a sweep. It updates monotone
inputs by key, compares replaceable tables against their shared snapshots
and schedules readers of changed facts. Recursive components, shared body
facts and changes to the dispatch graph can extend this set. Value origins
that a transfer cannot observe still reach the final metadata. Ordinary
compilation solves the trace summaries required by monitor contracts.
Consumers requesting the full trace analysis still get the complete result.

The solver distinguishes an observed dispatch target from an unresolved
lookup. A new implementation or callback input wakes the readers of the
affected lookup. Discovering call edges preserves the origins recorded by
the transfer that solved the body. A converged loop may reuse its body
when the entry state, shared inputs and remaining expansion budget match.

The first project solve can close an open task result before it projects
the complete set of facts. This handoff requires a closed binding for the
result and leaves deferred rows that need contextual projection on the
ordinary path. Type refinement propagates the binding to aliases and
consumers. The subsequent round checks the resulting program, including
contracts, diagnostics and residual plans, before publishing facts.

The retry tracks the owners of changed bindings and their peers. It
rechecks the generic row bindings against the typed program before
restoring shared inputs. New type requests, changes to signatures or
representation, and incomplete diagnostics require a broader solve.

## Across edits

IDE checks can retain a prepared result with the last successful revision.
The FIR entry cache can store it in a bounded snapshot. The complete
snapshot shares an 8 MiB limit with parse and type data and the source
budget is 128 KiB. SDK descriptor graphs are bound from the currently
validated dependencies on disk replay.

The first implementation proves transfer equivalence for the entire
checked graph. It compares the project environment, source identity,
layout, typed call sites and source text. A typed integer leaf can change
where only its type or integer identity class is observed. The proof
preserves positions and the zero and one distinctions used for arithmetic.
A changed owner is charged for this check. All other reachable owners
can reuse the fixed point. A successful proof skips the solver while
contract checks, trace checks and residual plan verification still run.

A project with source Agents uses a private FIR entry record. This record
preserves receiver origins at method exits while the public SDK format
still omits these local projections. Replay requires matching source
coordinates, native type slots and typed operands. Same-width integer edits
in the same observation class and ordinary string literal edits in local
values or block results can satisfy this proof. Direct action arguments,
patterns and limits retain their source bytes. Any unproven change runs
the ordinary solver.

For a converged sequence of task refinements the entry also records
derived structural types and the solved row bindings. On a hit, the normal
refinement pass reconstructs the typed inputs before replay of the final
fixed point. The compiler rebuilds contracts and residual plans. Earlier
type warnings remain visible. Failed analyses, missing-type retries and
computations that require exact source snapshots do not seed this record.
Compressed Agent facts share the same disk budget as other Effect records.

## Reading a profile

Use a separate output file for each invocation. Run this twice in a project,
with an edit in between, and repeat with the cache disabled for comparison.

```sh
etas --profile-out edit.json --cache read-write compile --target abc -O2 --jobs 8 -o app.abc .
etas --profile-out full.json --cache off compile --target abc -O2 --jobs 8 -o app.abc .
```

Use `frontend.pass.RunEffectPipelinePass.duration_ns` for elapsed time.
The `effects.round.N.*` counters expose the following details.

- `revision_checked_owners` and `revision_reused_owners` count distinct
  owners. `reused_components` also includes reuse within a check.
- `parallel_candidates`, `parallel_waves`, `parallel_components` and
  `parallel_rejected_*` distinguish cost, dependency and semantic limits.
- `changed_facts`, `invalidated_owners`, `callable_index_builds` and
  `descriptor_graphs_validated` track repeated work across sweeps.
- `trace_spec_units` and `trace_spec_total_units` describe trace demand.
- Timing counters ending in `_ns` can overlap. In particular, disk
  snapshot recovery can run alongside dependency preparation.
