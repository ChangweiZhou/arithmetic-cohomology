# Arithmetic cohomology

**Zhang branch (2026-10-28):** formalization workbench for Zhang, *Positive
line bundles on arithmetic surfaces* (1992); see [docs/ZHANG/README.md](docs/ZHANG/README.md).

## Branch guide (2026-10-12)

Start with [this branch's current status and critical path](docs/BRANCH_STATUS.md).
The dated integration and implementation checkpoints below are preserved as
historical context; they do not certify later source candidates.

Faltings Riemann–Roch (`rr/`, lake library `FaltingsRR`; merged from
`claude/gifted-allen-66nogn` on 2026-11-13): start with the
[Faltings status and proof-boundary index](docs/FALTINGS_BRANCH_STATUS_2026-10-12.md)
and `rr/README.md`. It records the restored published history, the checked
Riemann–Roch prerequisites, and the remaining original-metric and insertion gates.

## Second main integration, 2026-10-10

New Wentworth, Faltings and full degree-one spectral work is integrated and
verified. See [the second integration report](docs/MAIN_INTEGRATION_ROUND2_2026-10-10.txt)
and [its build and audit summary](verification/main-integration-20261010-round2/summary.json).

## Main integration, 2026-10-10

The current source integration and build evidence are recorded in
[the main integration report](docs/MAIN_INTEGRATION_2026-10-10.txt) and
[its verification summary](verification/main-integration-20261010/summary.json).
This includes the later Serre, Mumford, Faltings, DRR and spectral developments.
The earlier checkpoint descriptions below are preserved as historical context;
current DRR proof boundaries are documented under `docs/DRR/`.

Lean formalization of the arithmetic-cohomology manuscript, starting from
Aristotle's Round 4D delivery. The preserved upstream reports document the scope
and assumptions of each previous round.

## Current mathematical boundary

The delivered development constructs base-ring-linear finite projective models,
model-independent compact-cone duality and detailed projective-line calculations.
**Status correction (2026-10-10).** The S4/C7 arithmetic-curve development
has since proved `arithmeticCurve_H0_finite` and `arithmeticCurve_H1_finite`
under its specified projective arithmetic-curve geometry, without separately
postulating these cohomology finiteness statements
(`docs/S4_C7_CHECKPOINT4.md`). The original sentence that the current
arithmetic-curve endpoint still assumes H⁰/H¹ finiteness was obsolete.
This is not a theorem for every arbitrary proper curve. The genuine
complex-fibre weak L² H¹ cokernel is also finite by the checked adjoint
graph-compactness construction
(`docs/DRR_ACTUAL_ADJOINT_FINITE_H1_2026-10-09.md`).

Full geometric DRR remains open: arbitrary-line Deligne pairings and
CUBE/VAR canonical isomorphisms; embedding-independent dualizing line;
integral Mumford/discriminant gluing; determinant-lattice/GAGA transport;
and actual Quillen/Arakelov/Bott–Chern metric normalization are
separate from these accepted finiteness endpoints.

The plan and exact exit gates are in [docs/ITERATIONS.md](docs/ITERATIONS.md).
The external checker is the official Lean comparator; see
[docs/COMPARATOR.md](docs/COMPARATOR.md) for the exact tool and pending runner
requirements. It has not yet been run. A Lean build or listed axiom audit is
not a comparator pass. The immediate target is
[geometric projective-curve finiteness](docs/ROUND4E_SPEC.md).

The first checked new slice is [Round 4E-A projective geometry](docs/ROUND4E_A.md):
three theorem modules and 14 fresh axiom receipts. It establishes prerequisites;
projective-curve cohomology finiteness and the external comparator remain open.

## Current stacked draft: projective twists

The checked twisting-sheaf core is now available in `RequestProject/ProjectiveTwists`:
actual `O(n)` on the existing Proj, genuine integer-degree localizations, coordinate
frames, `O(0)`, and natural coordinate/product/triple section comparisons.

[Iteration 2 status](docs/ITERATION_2_CORE_STATUS.md) distinguishes the recovered
pre-interruption evidence from new checks. Fresh post-recovery checkpoints are
under [verification/iteration-2-fresh](verification/iteration-2-fresh).
The N=1 comparison, regressions, and complete endpoint axiom audit are still
separate open gates until their fresh receipts pass. This does not establish C7
or an external comparator pass.

## Reproduce

The project pins Lean 4.28.0 and Mathlib in `lean-toolchain`, `lakefile.toml` and
`lake-manifest.json`. With that toolchain installed:

```sh
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/check_source.py
lake env python3 scripts/build_sequential.py
python3 scripts/check_axioms.py RequestProject/Audit.lean \
  .verification/logs/RequestProject.Audit.log
if test -f RequestProject/Round4E/ProjectiveGeometryAudit.lean; then
  python3 scripts/check_axioms.py RequestProject/Round4E/ProjectiveGeometryAudit.lean \
    .verification/logs/RequestProject.Round4E.ProjectiveGeometryAudit.log
fi
if test -f RequestProject/Round4E/Audit.lean; then
  python3 scripts/check_axioms.py RequestProject/Round4E/Audit.lean \
    .verification/logs/RequestProject.Round4E.Audit.log
fi
```

The sequential build compiles every local Lean module with one process and one
Lean thread. It requires already-built dependencies and writes fresh logs and a
machine-readable status file under `.verification/`. The standard Lake target is
also available via `lake build`; its scheduling is separate from the capped
sequential build. Neither command is a semantic comparator.

Source scanning rejects common proof escapes; unit tests include rejection tests.
Axiom validation requires every requested receipt, rejects unexpected receipts,
and permits only `propext`, `Classical.choice`, and `Quot.sound`. It audits the
listed declarations, not every possible declaration in the environment.

## Provenance

The initial source archive was
`358e1428-5d94-4cbc-acb8-d1514de27bae-aristotle (6).tar.gz`, SHA-256
`20b5b6e82f5a9ccccfc0b3d2c19468171e67dff06b42fd354d559f0f73d41a27`.
It contained 158 files, including 142 Lean files and 27,842 Lean source lines.
The original source hashes are in
[docs/aristotle-source-manifest.json](docs/aristotle-source-manifest.json).
The imported `ARISTOTLE_SUMMARY.md`, round reports and `AXIOM_AUDIT.txt` are
preserved upstream evidence; fresh validation is recorded separately.

The original project was edited by [Aristotle](https://aristotle.harmonic.fun).
The import records the original contributor attribution:
`Aristotle (Harmonic) <aristotle-harmonic@harmonic.fun>`.
