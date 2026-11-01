# Faltings–RR: canonical metric and terminal proof gates (2026-10-29)

This is a source and verification-record audit, not a new Lean theorem or whole-branch certification.

## What is already available
The active Faltings branch contains genuine original Jacobian nonvanishing and residue H0 lattice results, global residue/trace-dual comparison, coordinate-covariant Green constructions, a native supported-point Gram determinant, and finite plus Archimedean trace-determinant cancellation. In particular, inspect:
- rr/FaltingsRRActualGreenCoordinateCovariance.lean
- rr/FaltingsRRActualResiduePointGreenCore.lean
- rr/FaltingsRRActualResiduePointMetricIsometry.lean
- rr/FaltingsRRActualResidueNativePointGram.lean
- rr/FaltingsRRActualResidueNativeArithmeticDegree.lean

The last theorem has a published 515-source verification receipt at docs/Faltings/Takeover20261028/residue-native-arithmetic-degree/receipt.json. These results should be reused, not reimplemented.

## Remaining critical path

**F1: Canonical point-metric identification.** Prove for every actual original point fibre and vector that the independently constructed omegaAdj/inverse-Cartier Hermitian tensor metric agrees, through the specific canonical sheaf and point comparison, with the original Green-residue norm: absolute value of coordinate/J times the product of the Green factors over other support points. Use the original normal/PN coordinates, exact Cartier inverse evaluation, SAME global-e map, actual E-to-complex-point square, and Green pole normalization. Mere frame independence of a chosen weighted core or a geometric sheaf iso is insufficient. Require the precise same-map equality for two original coordinates and all vectors, without an isometry premise.

**F2: Original horizontal insertion.** Apply the checked native finite/Archimedean determinant degree to the actual horizontal Cartier adjunction, deriving the Haar-Euler-characteristic insertion formula with the original H0, H1, torsion, orientations and intersection contribution. Do not require Deligne's complete derived determinant or Quillen comparison as a numerical Faltings RR prerequisite.

**F3: Final assembly.** The intended rr/FaltingsRRActualFinalAssembly03.lean is absent on the active codex/faltings-branch. A source-only uncompiled draft with that name exists on claude/gifted-allen-66nogn and uses an older divisor interface. Port only reviewed needed dependencies, adapt the terminal theorem to the intrinsic metric and the original line-bundle carrier, then verify the horizontal/vertical/infinite induction, connectedness and coherent presentation descent. Do not classify the draft as checked.

## Acceptance discipline
For every step publish the exact mathematical theorem signature, original carriers and canonical maps, absence of an input that states the desired conclusion, complete importing closure, ordinary recursive axiom report, and precise remaining downstream consumer. Distinguish a locally checked successor from a published integrated theorem. Keep Faltings's numerical completion independent of the full Deligne Theorem 9.9 while sharing original native Cartier/residue/determinant donors through explicit comparisons.
