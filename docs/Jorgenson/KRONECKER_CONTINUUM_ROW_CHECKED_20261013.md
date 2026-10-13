# Checked original continuum row

The two original producers `ForwardKroneckerRowKernel` and
`ForwardKroneckerRowIntegral` now pass Lean 4.28.0 with pinned Mathlib
8f9d9cff. `JorgensonKroneckerContinuumRowAudit` prints six reports, all
using only `propext`, `Classical.choice`, and `Quot.sound`. Checks used
one explicit source at a time, 180 seconds and 6500 MiB per source.

In `ArithCoh.Jorgenson.ForwardKronecker`, for every real `p > 1/2`,
`reciprocalQuadratic_integrable` and `reciprocalQuadratic_integral` prove
that the actual Lebesgue integral of `(1 / (1 + x^2))^p` on the real line
is `sqrt(pi) * Gamma(p - 1/2) / Gamma(p)`. The Gamma–Gaussian double
integral is absolutely integrable before Fubini is applied. No integral
value, finite part, or determinant constant is an input.

Only proof/API repairs were needed: unfolding under the integral,
actual Gaussian theorem namespaces, final exponent/multiplication
normalization, the correct direction of the iterated-integral API, and
explicit Fubini function/measure arguments. Public statements and
imports are preserved. Exact source-bound receipts remain local.

This supplies the continuum subtraction in the original Epstein-row
route. The next required step is the actual row-residual bound: its
previous source calls infinite comparison APIs absent from pinned
Mathlib, so that limiting argument still needs validation. The full
Epstein finite part, intrinsic sign-line metric, genus-one anchor,
geometric degeneration, and canonical Quillen map remain further
proof gates. This is a focused milestone, not a full-branch build.
