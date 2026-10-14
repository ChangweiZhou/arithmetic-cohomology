# Checked original row limit interchange and its spectral receiver

`ForwardKroneckerRowContinuity` and its six-report ordinary audit pass
Lean 4.28.0 / Mathlib 8f9d9cff. All reports contain only `propext`,
`Classical.choice`, and `Quot.sound`. One producer and its audit were
checked under the unchanged 180-second/6500-MiB per-source limits.

The objects are the original kernel `(1/(m^2+x^2))^s`, its actual
positive-integer row sum, its genuine Lebesgue half-line integral and
the outer sum of their residuals. At `s=1`, approached within `s>=3/4`,
the module proves the inner sum, integral and full residual-series
limits. The fixed-exponent row is the inner integrable/summable
majorant; the checked `m^(-3/2)` estimate is the outer majorant.
Mathlib’s existing Tannery and dominated-convergence theorems do the
interchanges. No limit or uniform estimate is passed as input.

Four accepted project families were reused. The official Tannery cache
was shared with Wentworth; no parallel convergence framework was built.
The existing source required only explicit scale inequalities and
normalization of the original natural/real indices. Exact compiled
bytes retain their historical source-only header; this note and the
audit record the new validation. Detailed evidence remains local.

## Required original spectral attachment

The immediate receiver is
`ForwardKroneckerRowExpressionFinitePart.squareKroneckerRowExpression_finitePart`.
Its numerical row value is supplied by the separately checked
`actualSquareKroneckerRemainder_one_eq_eta`.

The next required identification is
`ForwardSquareEpsteinSpectralDirichletBridge.squareRegularizedZeta_eq_originalKroneckerRows`:
for real `s>1`, the ORIGINAL positive Fourier spectral zeta must equal
`(4*pi^2)^(-s) * squareKroneckerRowExpression s`, via
`originalSquareEpsteinSeries_eq_rowExpression`. These original-spectrum
and lattice-row consumers are written sources still awaiting bounded
validation. The zero mode is removed and the factor `4*pi^2` is explicit.

This is the square specialization `a=0,b=1`. Continuity and an eta row
value do not identify the original spectral function by themselves.
The subsequent determinant evaluation, general-period extension,
intrinsic sign-line/form metric and canonical Quillen map remain
separate requirements. Further work is directed at this original
spectral attachment, rather than additional standalone eta identities.
