# Checked identity on the integral determinant lattice

`SquareZeroIntegralDeterminantLatticeCore` constructs the actual integral determinant automorphism from the existing `integralDeterminantEquiv`. Its only carrier transport is the literal `IntegralDeterminantData.lattice_eq` equality. The every-element formula is the already checked determinant scalar multiplying the original lattice element.

`integralDeterminantDataAutomorphism_one_add_squareZero` proves that this full integral linear equivalence is the identity whenever the original integral equivalence is `id+s` with `s` square-zero. It requires neither an integral free basis nor a supplied determinant scalar or Picard-class identification.

The producer and ordinary audit3 passed on 2026-10-13, terminal 20:34:19 UTC, with Lean4.28.0 and pinned Mathlib. All reports use only standard axioms; limits remained180 seconds/source,6500MiB virtual memory and one compiler thread.

This is the integral algebra input to R31. It does not validate the broad original geometric two-order specialization or discharge the supported-row/Koszul comparison and original two-stage insertion equality.
