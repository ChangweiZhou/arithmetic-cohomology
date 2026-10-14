# Checked principal tensor-dual evaluation for the original S6 norm

2026-10-13. Four focused Lean 4.28 calls passed: the unchanged published principal-coordinate core, the incoming canonical-dual-fraction source, the new principal tensor evaluation, and its ordinary four-declaration axiom audit. All four reports use only `propext`, `Classical.choice`, and `Quot.sound`.

`OriginalS6PrincipalTensorEvaluation` constructs an actual R-linear map from the literal principal tensor-dual module to the fraction field K. It proves:

- On a pure tensor, its value is the original element multiplied by the dual fraction `f(d)/d`.
- This evaluation is injective when both principal generators are nonzero.
- On every element, the existing `principalPositiveNormMap` multiplies these evaluations by the forced scalar `deltaP^2/(deltaT*deltaB)`.

The input assumptions are a commutative domain R, its fraction field K, and the three nonzero principal generators. Neither a norm-map equality nor the asserted scalar-action formula is assumed. The incoming `originalDualFraction_rescale` was checked unchanged and included in the audit.

The remaining attachment is to transport this evaluation through the original fixed-ideal equalities and the actual geometric norm conjugacy, preserving the same maps under atlas change. This checkpoint does not certify that larger geometric closure, global finite-flat/Deligne descent, the canonical Mumford section or its own orders, or the same-map GAGA/Quillen/degree comparison. Detailed verification records remain local.
