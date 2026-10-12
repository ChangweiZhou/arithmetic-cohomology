# Checked determinant positivity from the actual quadratic form

One producer and its ordinary-import audit pass Lean 4.28.0 with pinned
Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. Both transitive axiom
reports are standard-only; dimension-zero and dimension-one examples pass.
The exact source hashes, bounded compiler records, logs and genuine no-build
audit setup provenance are in
`verification/jorgenson-finite-positive-determinant-20261012/`.

- `finitePositiveQuadratic_det_ne_zero`: strict positivity of the real
  quadratic form excludes a nonzero matrix kernel. Finite-dimensional
  injectivity gives a unit matrix and hence a nonzero determinant.
- `finitePositiveQuadratic_det_pos`: the entire segment from the identity
  to the given matrix has strictly positive quadratic form. Its determinant
  is continuous and never zero, so the intermediate value theorem fixes its
  sign to be positive.

Neither proof assumes symmetry, a spectral decomposition, the determinant
sign, or invertibility. Dimension zero is covered by the same statements.
Together with the previously checked compact-sphere coercivity theorem,
strict positivity now produces both analytic positivity inputs required by
the normalized one-node theta endpoint. The eight accepted prerequisites
used in this exact closure are unchanged.

The producer passed in attempt01; a field-projection repair in the scalar
audit example passed in attempt02 without rebuilding the producer. Both
accepted invocations passed under the unchanged one-thread, 6,500 MiB,
180-second-per-source bounds. No large or full-branch build was run.

Geometric strict positivity still needs an original period construction
and its Riemann bilinear relation. The actual compact plumbing family,
marked cycles, spin-characteristic transport, scalar/spin degeneration,
elliptic and sphere determinant evaluations, and the canonical metric
comparison remain open. No full paper theorem is claimed.

The historical candidate header is superseded only at the accepted source
hash in this receipt; unrelated candidates retain their status.
