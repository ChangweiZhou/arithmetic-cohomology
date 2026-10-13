# Checked original Kronecker row residual

`ForwardKroneckerActualRowDomination` and its ordinary audit now pass
Lean 4.28.0 with pinned Mathlib 8f9d9cff. All six audit reports use only
`propext`, `Classical.choice`, and `Quot.sound`. The two checked
Gamma–Gaussian continuum modules are reused unchanged. Validation was
one named source at a time, capped at 180 seconds and 6500 MiB.

For the original real kernel `f(x) = (1 / (m^2 + x^2))^p`, with
`m >= 1` and `p > 1/2`, the exported theorems construct its Lebesgue
integrability and natural-index summability, then prove

    |f(0) + 2 * sum_{n >= 1} f(n) - 2 * integral_{x > 0} f(x)|
      <= (1 / m^2)^p.

No convergence or residual bound is an input. The prior source used
three nonexistent infinite-comparison APIs. The new private proofs
instead use Mathlib's actual finite sum/integral inequalities,
nonnegative bounded partial sums, and the genuine improper-integral
limit. Public endpoint statements and the original kernel are retained.
Exact source-bound receipts and failed-attempt evidence remain local.

This closes the required row-level domination step in the original
Epstein finite-part route. The next step is its uniform summable
row-index majorant, followed by continuity and the actual row/eta
identification. The complete spectral determinant, intrinsic sign-line
metric, genus-one anchor, geometric degeneration and canonical Quillen
map still require their own proofs; no full-branch build is claimed.
