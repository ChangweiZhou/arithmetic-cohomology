# Arithmetic cohomology

Lean formalization of the arithmetic-cohomology manuscript, starting from
Aristotle's Round 4D delivery. The preserved upstream reports document the scope
and assumptions of each previous round.

## Current mathematical boundary

The delivered development constructs base-ring-linear finite projective models,
model-independent compact-cone duality and detailed projective-line calculations.
The general proper-curve endpoint **still assumes finiteness of H⁰ and H¹**.
General geometric duality, the determinant/metric inputs for end-to-end DRR, and
the genuine filtered Hodge-localization construction remain separate obligations.

The plan and exact exit gates are in [docs/ITERATIONS.md](docs/ITERATIONS.md).
The external checker is the official Lean comparator; see
[docs/COMPARATOR.md](docs/COMPARATOR.md) for the exact tool and pending runner
requirements. It has not yet been run. A Lean build or listed axiom audit is
not a comparator pass. The immediate target is
[geometric projective-curve finiteness](docs/ROUND4E_SPEC.md).

The first checked new slice is [Round 4E-A projective geometry](docs/ROUND4E_A.md):
three theorem modules and 14 fresh axiom receipts. It establishes prerequisites;
projective-curve cohomology finiteness and the external comparator remain open.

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
