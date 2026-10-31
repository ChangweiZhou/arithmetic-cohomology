# Checked comparison of independent determinant data

`IntegralDeterminantDataBasisChange` derives equality of the ranks of two `IntegralDeterminantData` records on the same actual integral module from their generic-fibre bases. It reindexes the target basis using that derived equality and proves that the full target determinant lattice is unchanged.

The resulting linear equivalence is the existing identity-induced integral determinant basis change, transported only through the two literal lattice equality fields. Its every-element formula retains the actual change-of-basis determinant. No equality of the selected bases or separately supplied rank equality is assumed.

The producer and ordinary audit4 passed on 2026-10-13, final terminal 20:41:45 UTC, with Lean 4.28.0 and pinned Mathlib. All four reports use only standard axioms. The limits remained 180 seconds per source, 6500 MiB virtual memory and one compiler thread.

This supplies the typed algebra input for the original independent two-order target determinant comparison (R32). The original geometric receiver has only a source-level integration candidate and remains uncompiled. The supported-row, graded permutation and actual two-stage insertion comparisons remain separate proof obligations.
