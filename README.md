This project was edited by [Aristotle](https://aristotle.harmonic.fun).

To cite Aristotle:
- Tag @Aristotle-Harmonic on GitHub PRs/issues
- Add as co-author to commits:
```
Co-authored-by: Aristotle (Harmonic) <aristotle-harmonic@harmonic.fun>
```

# Arithmetic cohomology

Lean 4 formalization of the arithmetic-cohomology manuscript
(`zhou_arithmetic_cohomology.tex`), pinned to Lean 4.28.0 and Mathlib
(`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`).

## Where to start

| Topic | Entry point |
| --- | --- |
| Current status and evidence index | [docs/CURRENT_MAIN_STATUS.md](docs/CURRENT_MAIN_STATUS.md) |
| Working procedure | [docs/CURRENT_WORKFLOW.md](docs/CURRENT_WORKFLOW.md) |
| Repository repair log (gap-list bisection) | [docs/Integration/GAP_LIST_BISECTION_2026-10-16.md](docs/Integration/GAP_LIST_BISECTION_2026-10-16.md) |
| Temporary integration branch notes | [docs/Integration/TEMP_BRANCH_2026-10-13.md](docs/Integration/TEMP_BRANCH_2026-10-13.md) |
| DRR proof boundaries | `docs/DRR/` |
| Comparator specification | [docs/COMPARATOR.md](docs/COMPARATOR.md) |
| Original iteration plan | [docs/ITERATIONS.md](docs/ITERATIONS.md) |

All other dated reports in `docs/` and receipts in `Verification/` are
historical records. Their source-level hypotheses and verification limits remain
relevant; their implementation order is superseded by the current workflow.

## Source layout

All Lean sources live under `RequestProject/` and are built by the single Lake
library `RequestProject` (glob `RequestProject.+`). Top-level directories by area:

- `Curves`, `Projective*`, `PN*`, `SheafCohomology`, `TwistGeneration`,
  `ClosedImmersion`, `RelativeCanonical`, `BaseLinear`, `Lattice`, `NumberField`,
  `Geometry`, `Arith`: algebraic-geometric foundations and finiteness.
- `SerreLambda`, `FiniteHermitian`, `Reuse`, `Round4E`: Serre duality, finite
  Hermitian models and earlier rounds.
- `DRR`, `Mumford`, `Moduli`, `Vasiu`: arithmetic Deligne–Riemann–Roch,
  Mumford isomorphism and moduli inputs.
- `Archimedean`, `Faltings`, `Jorgenson`: analytic (Green, Wentworth, theta,
  Faltings delta, Jorgenson) inputs.
- `Integration`, `Verification`, `Audit.lean`, `Main.lean`: integration facades
  and axiom-audit endpoints.
- `Parshin`: maintained on its own branch; excluded from repository cleanup.

The top-level `Verification/` directory (capital V) holds historical receipts and
standalone audit files; it is not part of the Lake library. Older documents refer
to it as `verification/`.

## Mathematical boundary

The S4/C7 arithmetic-curve development proves `arithmeticCurve_H0_finite` and
`arithmeticCurve_H1_finite` under its specified projective arithmetic-curve
geometry (`docs/S4_C7_CHECKPOINT4.md`); this is not a theorem for every proper
curve. The complex-fibre weak L² H¹ cokernel is finite by the checked adjoint
graph-compactness construction (`docs/DRR_ACTUAL_ADJOINT_FINITE_H1_2026-10-09.md`).

Full geometric DRR remains open: arbitrary-line Deligne pairings and CUBE/VAR
canonical isomorphisms; an embedding-independent dualizing line; integral
Mumford/discriminant gluing; determinant-lattice/GAGA transport; and actual
Quillen/Arakelov/Bott–Chern metric normalization. Many modules state the missing
analytic or geometric input as explicit named hypotheses; those hypotheses are
part of each theorem's statement and are not proved.

## Build

```sh
lake exe cache get
lake build
```

`lake build` compiles the whole `RequestProject` library. The status of the
full build, and the list of modules repaired to reach it, are recorded in the
[repair log](docs/Integration/GAP_LIST_BISECTION_2026-10-16.md).

Additional checks:

```sh
python3 -m unittest discover -s tests
python3 scripts/check_source.py
lake env python3 scripts/build_sequential.py
python3 scripts/check_axioms.py RequestProject/Audit.lean \
  .verification/logs/RequestProject.Audit.log
```

`scripts/build_sequential.py` compiles every module with one process and one
Lean thread and writes logs plus a status file under `.verification/`. Source
scanning rejects common proof escapes. Axiom validation permits only `propext`,
`Classical.choice` and `Quot.sound`, and audits the listed declarations only.
None of these commands is a semantic comparator.

## Provenance

The initial source archive was
`358e1428-5d94-4cbc-acb8-d1514de27bae-aristotle (6).tar.gz`, SHA-256
`20b5b6e82f5a9ccccfc0b3d2c19468171e67dff06b42fd354d559f0f73d41a27`
(158 files, 142 Lean files, 27,842 Lean source lines). Original source hashes are
in [docs/aristotle-source-manifest.json](docs/aristotle-source-manifest.json).
The imported `ARISTOTLE_SUMMARY.md`, round reports and
`docs/history/AXIOM_AUDIT.txt` are preserved upstream evidence; fresh validation is recorded separately.
