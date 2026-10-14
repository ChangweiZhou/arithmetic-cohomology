# Checked strict/forced determinant comparison with independent target data

`IndependentDeterminantShearComparison` constructs the actual determinant-lattice map of a given integral module equivalence using the existing `integralDeterminantEquiv` and `baseChangeEquiv`. Source and target determinant data may be selected independently. Their rank equality is derived from the actual equivalence; only the target Fin index is reindexed. Both carrier transports are the literal lattice equality fields.

`integralDeterminantDataEquiv_eq_of_squareZero_discrepancy` proves equality of the full integral determinant maps for two integral equivalences e and f whenever the actual discrepancy f⁻¹(e−f) is square-zero. It derives the required factorization itself. There is no supplied determinant scalar, basis equality, global integral free basis, or assumption that e−f vanishes.

The producer and ordinary audit4 passed first try on 2026-10-13, final terminal 21:14:02 UTC, with Lean 4.28.0 and pinned Mathlib. The twelve-source closure has ten previously accepted predecessors. All four audit reports use only standard axioms, under 180 seconds per source, 6500 MiB virtual memory and one thread.

This checks the typed algebra joining R31 to independently selected R32 target data. Its original C/E/F/N receiving specialization is written separately but uncompiled; the original geometric square-zero proof and the remaining supported-row, graded permutation and two-stage insertion comparisons are not certified by this gate.
