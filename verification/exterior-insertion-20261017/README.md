# Checked exterior determinant maps (2026-10-17)

## Result and scope

This additive milestone supplies actual exterior determinant maps for exact rows of finite-dimensional complex vector spaces, with proved independence of auxiliary bases and sections. It also supplies canonical top-exterior evaluation and ordinary tensor/dual cancellation, yielding a generic five-term map from three supplied row-exterior equivalences.

The six new source files and the focused audit are the exact checked bytes. The two exterior source headers retain the historical phrase “Uncompiled preparation” to preserve source identity; their uncompiled status is superseded by the successful local continuation checks recorded here. No source was edited after those checks.

## Verification

- Lean 4.28.0; mathlib revision `8f9d9cff6bd728b17a24e163c9402775d9e6a365`.
- Both exterior producers completed local setup and compilation with exit code 0. Four already-checked finite-Hermitian primitives and eight checked project donor sources were reused with source/receipt bindings verified.
- `Verification/ExteriorInsertionAudit.lean` completed successfully. All 18 printed declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`; see the exact `axiom-audit.log` and `AXIOM_AUDIT.json`.
- The selected 14 project source owners contain no `sorry`, `admit`, or custom axiom declaration. Their project imports remain within these 14 owners. Eight owners already present at the parent commit were byte-identical and are unchanged.
- `CHECKED_SOURCES.json` records source and receipt hashes. It is a compact provenance summary, not a replacement for the complete local verification archive. No compiled artifacts or private environment records are committed.
- These are focused local checks. This note does not claim a full-branch build, CI success, or merge readiness.

## Remaining gaps

Actual complex-point cohomology specialization and the geometric insertion sequence remain unfinished. Determinant-metric isometry, analytic normalization, theta descent, arithmetic/graded or Koszul sign comparison, and the full Riemann–Roch theorem remain unfinished. The generic five-term construction does not discharge these obligations.

The existing gap lists and hostile audit remain unchanged; this note only records the bounded algebraic milestone.
