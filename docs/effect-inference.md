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

Edits changing the graph, offsets, call arguments, limit values or other
observed facts cause a normal solve. Portable replay requires stable HIR
identities and excludes agent declarations. Failed analyses, type retries
and computation dependent on a source snapshot do not seed a new entry.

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
