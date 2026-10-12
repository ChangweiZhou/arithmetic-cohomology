# Checked one-node theta polarization factor

One new producer and its ordinary-import audit pass Lean 4.28.0 with pinned
Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. All four declaration
checks, four standard-only transitive axiom reports and two examples pass.
The exact accepted source hashes, bounded compiler records, logs and genuine
audit-setup provenance are in
`verification/jorgenson-finite-theta-polarization-20261012/`.
The seven previously accepted theta and coercivity prerequisites are unchanged.

The new endpoints in `ArithCoh.Jorgenson.ForwardThetaGaussian` are:

- `finiteSchurPeriodBlock_det`: the actual finite block matrix
  `[A, A d; dᵀ A, dᵀ A d + kappa]` has determinant `det(A) * kappa`.
  The proof gives an explicit triangular factorization. It works even when
  A is singular and when its dimension is zero; invertibility is not assumed.
- `finitePeriod_det_tendsto`: entrywise convergence gives convergence of
  the determinant, using its finite permutation formula.
- `finitePolarization_log_identity`: the square-root determinant in the
  squared theta norm contributes exactly one half of `log(kappa)`.
- `finiteTheta_one_node_log_polarization`: the proved infinite-series limit,
  converging transverse entries and exact determinant identity give the
  normalized logarithmic theta-constant limit in arbitrary transverse genus.

The audit includes dimension zero and a nonzero off-diagonal shift. The
proofs do not assume determinant convergence, the theta limit, or a normalized
logarithmic limit. Lake generated audit setup from its exact ordinary-import
header, without compiling prerequisites. Both producer and audit passed under
the unchanged one-thread, 6,500 MiB, 180-second-per-source bounds.

The geometric period matrix still must be identified with the constructed
Schur block. Strict positivity of the limiting determinant and a fixed
coercivity bound remain explicit inputs. This is the theta constant at zero
argument; it does not claim the additional inverse-period exponential factor
for arbitrary Jacobian arguments or characteristic transport. Actual compact
families, nonvanishing spin limits, spectral degeneration, the elliptic and
sphere determinant evaluations, and the original Deligne metric map remain
open. No full paper theorem or full branch build is claimed.

The historical candidate header is superseded only at the accepted source
hash in this receipt; unrelated candidate files retain their status.
