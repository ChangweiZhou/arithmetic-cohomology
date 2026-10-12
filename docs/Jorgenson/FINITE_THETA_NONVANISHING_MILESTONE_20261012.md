# Checked nonvanishing for purely imaginary theta coefficients

One producer and its ordinary-import audit pass Lean 4.28.0 with pinned
Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. All three transitive
axiom reports are standard-only; the zero-dimensional and positive
one-dimensional Gaussian regression examples pass. Exact sources, compiler
records, logs and genuine no-build audit setup provenance are retained in
`verification/jorgenson-finite-theta-nonvanishing-20261012/`.

- `finiteThetaTerm_pure_imaginary` identifies the complex exponential term
  with the actual positive real Gaussian when its coefficient is purely
  imaginary.
- `finiteTheta_pure_imaginary_re_ge_one` constructs absolute summability
  from the existing Gaussian majorant, then proves that the real part of
  the full series is at least one. The zero lattice vector contributes one
  and every other summand is positive.
- `finiteTheta_pure_imaginary_ne_zero` obtains nonvanishing of the actual
  series from that quantitative bound.

The hypotheses are coercivity of the real coefficient function and its
vanishing at the zero lattice vector. A strictly positive purely imaginary
period quadratic form can supply them using the preceding finite-coercivity
producer. Nonvanishing of the series is proved rather than assumed.
The five accepted analytic predecessors in this exact closure are unchanged.
Both invocations passed under the one-thread, 6,500 MiB,
180-second-per-source limits, with no large or full-branch build.

This covers zero-characteristic purely imaginary coefficients. It does not
construct an actual marked compact family with those periods, transport a
spin characteristic, or identify theta nonvanishing with absence of spin
sections. General complex periods and arbitrary characteristics are outside
this statement. The geometric degeneration and the elliptic/sphere spectral
constant evaluations remain open. No full paper theorem is claimed.

The historical candidate header is superseded only at the accepted source
hash in this receipt; unrelated candidates retain their status.
