# Final full-project acceptance

Prepared 2026-10-02. **The full build and endpoint audits have not been run.**
Finish the Aristotle semantic integration and finite-projective coefficient
comparison before starting acceptance, then stop all source edits and let the
existing focused compilers drain.

## Commands

From the `arithmetic-s3a` workspace:

```sh
# Read-only source/import inventory; no Lean, source gate or axiom audit.
python3 scripts/run_final_acceptance.py

# Installation/version/dependency probes only; no proof compilation.
# Required again if the supervisor, wrapper or pinned configuration changes.
python3 scripts/run_final_acceptance.py --validate-shadow

# Only after semantic work is finished and all other compiler work has drained:
python3 scripts/run_final_acceptance.py --run
```

The supervisor re-enumerates the actual current target. The checked configuration
is one default library, `RequestProject`, with `globs = ["RequestProject.+"]`.
This includes every `.lean` file under `RequestProject/`, not merely the previous
115- or 33-module closures. It deliberately rejects a changed/unsupported target
configuration rather than silently omitting targets. Missing local imports and
import cycles also fail closed. The changing tree had 269 sources and
11 audit files, listing 1,088 declarations, at the 08:19 UTC preparation checkpoint;
these are observations, not hard-coded expected final totals.

## Real Lake build, without invented traces

Normal `--run` executes the exact pinned Lake binary with:

```text
lake --no-cache build RequestProject
```

The absolute binary is obtained from the validated pinned compiler environment.
`--no-cache` disables dependency build-cache downloads; it does not delete the
existing build artifacts, package caches, or exported Mathlib cache. Lake itself
decides whether its existing traces/artifacts are valid. It owns all generated
C, setup, hash and trace files. No trace is manufactured from a focused receipt.
Consequently, a focused proof receipt cannot prevent Lake from rebuilding a
module if Lake lacks the corresponding genuine trace/C artifacts.

Pinned Lake 4.28.0 has no `-j` or `--jobs` option in its actual CLI parser.
`LEAN_NUM_THREADS=1` alone was not accepted as evidence of a compiler-process
count bound. Also, `LEAN=/path/to/wrapper` is only installation discovery:
`Lake/Config/InstallPath.lean` reconstructs the executable as
`sysroot/bin/lean`; it does not retain that arbitrary wrapper path.

Instead the supervisor uses the supported
`LAKE_OVERRIDE_LEAN=true` / `LEAN_SYSROOT=<shadow>` installation-selection path.
`.verification/lake-shadow/` is an isolated view of the exact pinned distribution:
all original top-level entries and non-Lean binaries are symlinks to the
originals; only its `bin/lean` is a small generated wrapper. No original
toolchain binary or library is edited. The wrapper:

1. Queues using `/usr/bin/flock -F`, so waiting Lake jobs do not accumulate
   resident Python guards
2. Acquires both existing global compiler-slot locks under their shared
   admission lock, ensuring one proof compiler at a time even if another
   existing runner attempts work
3. Uses the existing single-compiler admission floor of 2.5 GiB available
   memory, and waits if slots or memory are unavailable
4. Checks the pinned executable SHA256, records the exact invocation, then
   `exec`s that original binary with **every Lake-provided argument unchanged**
5. Retains the slot locks across `exec`; process exit releases them

`--version`, `--githash` and `--print-prefix` are tiny installation probes and
do not reserve compiler slots. `--deps` does reserve both slots. All actual
compiles are refused by the shim unless launched by the explicit final run.
The memory floor is an admission check, not a claim of a hard resident-memory
limit or guaranteed 2.5 GiB reserve after peak allocation. `LEAN_NUM_THREADS=1`
also applies to Lake and its compiler subprocesses.

The shadow view keeps existing caches intact. The real Lake `--setup` workflow
can name original imported artifacts directly; no claim is made that it uses
the exported-olean acceleration. The later focused audits use the existing
guarded runner with its validated cached environment and exported cache by
default (`--no-import-cache` disables only that acceleration).

### Validated narrow probes

`.verification/lake-shadow/VALIDATION.json` records the successful preparation
probes, hashes and exact commands. Lake's exported `LEAN` and `LEAN_SYSROOT`
selected the shadow view. Both `lake env <shadow>/bin/lean --version` and
`lake env <shadow>/bin/lean --deps
RequestProject/ClosedImmersion/OpenRestriction.lean` matched the original pinned
compiler, allowing only symlink sysroot spelling normalization. The dependency
stdout hash was
`96d24dc797532b75258cb7d683164495ba7a26d51495e9fe9bb77a8b3fa1f130`.
This validates the selection/dependency route; it is **not** a proof compilation
or a successful full build. Lake's `Build/Actions.lean:compileLeanModule` obtains
the selected compiler and supplies the original setup/argument vector.

## Acceptance gates and evidence

- Freeze the full target-source set and exact bytes, three root configuration
  files, compiler/environment identity, package revisions, and gate/runner code
- Require all pinned package Git revisions to match the manifest and tracked
  package files to be clean
- Run the full source gate, then real Lake's complete default target
- Visit every target source in dependency order and validate current proof
  artifact parts; reuse prior proof evidence only when fully matched
- Recompile **every file containing an actual `#print axioms` command** through
  the existing `.arithmetic-watchdog/run_focused.py`, slot 1, and parse each fresh
  log with `scripts/check_axioms.py`. Previous successful audits are never reused
- Recheck the complete source set/configuration, compiler and packages, all
  accepted proof artifacts and evidence logs; rerun the source gate
- Write final exact source and artifact hashes, including available project
  C/setup/trace/hash files in the normal Lean and IR output directories

Current audit sources are discovered, not hard-coded:

- `RequestProject/Audit.lean`
- `RequestProject/PNCohomology/AxiomAudit.lean`
- `RequestProject/Projective/ConsolidationAudit.lean`
- `RequestProject/Projective/ProjectiveCurveAdapterAudit.lean`
- `RequestProject/ProjectiveTwists/Audit.lean`
- `RequestProject/ProjectiveTwists/LocalAlgebraAudit.lean`
- `RequestProject/ProjectiveTwists/PNTwistAudit.lean`
- `RequestProject/ProjectiveTwists/PNTwistMultiplicationAudit.lean`
- `RequestProject/Round4E/ProjectiveGeometryAudit.lean`
- `RequestProject/TwistGeneration/AcceptanceAudit.lean`
- `RequestProject/TwistGeneration/ProjectiveCoefficientAudit.lean`

The allowed audited axioms are exactly `propext`, `Classical.choice`, and
`Quot.sound`; missing, extra, repeated-mismatch, or unexpected-axiom receipts
fail the parser. This certifies the explicitly listed declarations, not an
invented enumeration of every declaration in the project. Static token scans
and compilation do not substitute for the separate semantic comparison work.

Each run has a new immutable-name directory under
`verification/final-acceptance/`; prior attempts remain intact. `CHECKS.json`
records actual Lake status, per-source evidence, fresh audit results and the
terminal outcome. `.verification/final-acceptance-current.json` points to the
active run. Failed, interrupted or admission-refused checks are not passes;
the real Lake phase refreshes status every ten seconds with log size and the
latest wrapper invocation (a latest invocation is not a claim its PID is live).
restart the same explicit command after resolving the reason. The existing
`.verification/stop_after_current` marker is honored and never removed by this
supervisor. SIGINT/SIGTERM propagate to the active Lake process group or to the
focused runner, which forwards them to its compiler group.

## Conservative receipt reuse

Focused receipts must match the exact recursive local-source/configuration map,
its documented digest, the validated compiler environment identity, successful
terminal/unchanged flags, and every emitted proof-artifact hash. Old bundle
receipts additionally require the immutable backup manifest's hashes for the
receipt, log, checkpoint, configuration, recursively imported sources, and all
module artifact parts. The legacy recursive-import digest is recomputed rather
than confused with the newer sorted-JSON digest. Missing evidence is a miss.

The normal Lake pass remains authoritative for target coverage even when a
historical proof receipt is reused. If Lake changes artifacts, the old receipt
is rejected; successful actual Lake output is used instead. Fresh focused
audits may refresh their own proof-artifact files after the full Lake run;
their new hashes and receipts, and the final unchanged source snapshot, are
recorded explicitly. No receipt is converted into a Lake trace.

`--run --proof-only` is an explicit contingency mode: it compiles only missing
proof DAG nodes with the guarded runner, reuses exact matches, and freshly
checks all listed audits. Its output keeps `literal_lake_build: "not_run"`.
It is a complete configured-source proof acceptance pass, **not** evidence of
successful `lake build` or Lake-generated C/setup/trace artifacts, and does not
on its own fulfill a request for the literal full Lake build.

## Preparation tests performed

Python syntax compilation and temporary-file helper tests covered dependency
ordering, commented-out imports, audit discovery, recursive-source invalidation,
missing-import rejection and cycle rejection. Both focused and legacy receipt
helpers were checked for the final receipt/log fields and changed-input/artifact
rejection. Narrow shadow version/dependency
probes passed. No final source gate, proof compile, endpoint audit or full
repository build was launched during preparation.
