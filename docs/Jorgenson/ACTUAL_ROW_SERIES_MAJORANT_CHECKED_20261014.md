# Checked uniform original Kronecker row majorant

`ForwardKroneckerRowSeriesDomination` and its ordinary five-report audit
pass Lean 4.28.0 with pinned Mathlib 8f9d9cff. Every report contains only
`propext`, `Classical.choice`, and `Quot.sound`. The exact checked row
kernel, Gamma–Gaussian continuum integral and original residual bound
are reused unchanged. The new source uses Mathlib’s existing p-series
test; no new convergence infrastructure is introduced.

For the genuine sum-minus-integral residual `actualRealRowResidual m p`,
`actualRealRowResidual_majorant` proves

    |actualRealRowResidual m p| <= 1 / m^(3/2)

for every `m >= 1` and `p >= 3/4`. The same shifted original indices
`m = n + 1` give an explicit summable majorant and absolute convergence
of `actualSquareKroneckerRemainder`. No residual estimate or summability
is supplied as a hypothesis. Public declarations are preserved; the
source repairs are explicit real-power normalization, a typed natural
cast inequality and an explicit norm-summability intermediate.

The producer and audit passed as two bounded checks, each with the
unchanged 180-second / 6500-MiB caps. Detailed source-bound receipts,
actual import hashes and the failed attempt remain local.

This closes the uniform row-index domination edge in the original
Epstein finite-part route identified in
[CROSS_BRANCH_REUSE_REVERSE_BISECTION_20261013.md](CROSS_BRANCH_REUSE_REVERSE_BISECTION_20261013.md).
The next literal connections are continuity of the actual renormalized
series and its value at one: the real continuum must be identified with
pi/m and the original rational row with the cotangent/Lambert formula.
The separately checked eta/Lambert identity is already available.
Full spectral evaluation, intrinsic sign-line metric, geometric
degeneration and the canonical Quillen map remain subsequent gates.
No full-branch build or intrinsic metric normalization is claimed.
