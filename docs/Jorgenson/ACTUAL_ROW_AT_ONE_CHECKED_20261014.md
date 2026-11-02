# Checked original continuum and cotangent row at one

The genuine reciprocal-quadratic continuum normalization and original
cotangent row subtraction now pass Lean 4.28.0 with Mathlib 8f9d9cff.
`JorgensonKroneckerRowAtOneAudit` reports six declarations with only
`propext`, `Classical.choice` and `Quot.sound`.

`ForwardKroneckerActualRowAtOne` derives, for real `m > 0`,

    integral over R of actualRealRowKernel m 1 = pi / m.

The proof reuses the checked Gamma–Gaussian integral at scale one and
Mathlib’s genuine Lebesgue change of variables. Evenness then gives the
exact positive-half-line factor two for `m >= 1`. The continuum value
is derived from the actual integral.

`ForwardKroneckerRowRemainder.kroneckerRowRemainder_eq` evaluates the
independent complex cotangent row after subtracting `pi/m` as
`2*pi*exp(-2*pi*m)/(m*(1-exp(-2*pi*m)))`. Its original
`quadraticRow_hasSum` donor is byte-identical to the historical checked
source described in [RATIONAL_ROW_CHECKED_20261013.md](RATIONAL_ROW_CHECKED_20261013.md).
Only its lost runtime artifact was restored. Four other accepted row
families were reused without compilation.

Repairs preserve the statements and imports: explicit nonzero
conditions and zero/square-root normalization for the integral, and
abstraction of the literal nome in the final rational equality. Checks
used the unchanged 180-second/6500-MiB per-source limits. Exact source,
import, failed-attempt and successful terminal records remain local.

The next existing concrete adapter identifies the real residual with
this complex row term-by-term, then combines it with the already checked
eta/Lambert identity. Continuity of the original residual series and
its identification with the original spectral Epstein zeta remain
separate validation steps. Intrinsic sign-line/form metrics, geometric
degeneration and the canonical Quillen map are beyond this milestone.
