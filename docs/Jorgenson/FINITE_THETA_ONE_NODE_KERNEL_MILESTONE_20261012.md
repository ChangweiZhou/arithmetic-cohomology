# Checked arbitrary-genus one-node theta producer

The six-module closure passes Lean 4.28.0 against pinned Mathlib
`8f9d9cff6bd728b17a24e163c9402775d9e6a365`. The standalone audit has
13 declaration checks, 13 standard-only transitive axiom reports, and three
regression examples. All selected compiler invocations used one exclusive
thread, a 6,500 MiB address-space cap and a 180-second per-source limit.
The accepted source manifest and exact logs are in
`verification/jorgenson-finite-theta-one-node-20261012/`.

## Actual analytic endpoints

All names below lie in `ArithCoh.Jorgenson.ForwardThetaGaussian`.

- `finiteLatticeProduct_hasSum` constructs sums on the actual finite integer
  lattice by induction and absolute Fubini.
- `finiteLatticeGaussian_summable` and `finiteLatticeGaussian_tsum_uniform`
  prove convergence and a bound uniform in every real lattice shift, for
  every natural transverse genus, including zero.
- `finiteThetaTerm_summable`, `finiteTheta_norm_tsum_uniform`,
  `finiteTheta_all_modes_summable` and `finiteTheta_all_modes_fubini` derive
  absolute convergence of the actual exponential series from the displayed
  positive Schur/coercivity inequality. No summability premise is supplied.
- `finiteTheta_one_node_tendsto` applies dominated convergence twice:
  once to the transverse zero mode and once to the normal integer index.
  Its inputs are actual coefficient convergence, a fixed positive transverse
  bound, a Schur complement tending to infinity, and eventual zero shift in
  the zero mode. Its conclusion is convergence of the full lattice theta
  series, rather than a finite truncation or an assumed theta limit.
- `finiteTheta_one_node_of_schur` derives the needed inequality from the
  expanded matrix block and its positive transverse quadratic form.
- `finiteTheta_one_node_log_norm` proves convergence of the logarithm of
  the unnormalized squared theta norm when the limiting theta is nonzero.

The audit checks the zero-dimensional lattice, an arbitrary-genus Schur
application, and the explicit two-dimensional counterexample to the older
mis-parenthesized centered-coordinate inequality.

## Necessary source repairs

The three imported predecessor sources were previously uncompiled on this
branch. Their repairs add narrow missing imports, make finite product/sum
and infinite-product functions explicit, qualify a set lemma, and correct
finite-sum binder scope. In the centered bound, the correction subtracts
one quarter for each coordinate. Subtracting it only once is false already
for two coordinates with x=1 and shift=-1/2. The exact counterexample is in
the accepted audit. The expanded Schur block now keeps all cross terms
inside their two summation binders.

The new lattice proof uses explicit summand functions in Fubini applications
to avoid higher-order inference timeouts. No resource cap was increased.
Historical candidate headers are superseded only for the six exact source
hashes in this receipt; other branch candidates retain their status.

## Remaining paper obligations

This closes the arbitrary-dimensional analytic series step of the minimal
one-node route. It does not construct the compact plumbing family, its
integral cycles or spin-characteristic transport, or identify its actual
A-normalized periods with the coefficients in the theorem.

The square root of the actual imaginary-period determinant is not included
in the log-norm endpoint. That polarization factor, the geometric Schur and
coefficient limits, the scalar/spin determinant limits, and the genuine
flat-torus genus-one anchor remain required for Theorem 3.13. The sphere
spectral evaluation and the original Deligne metric map remain required for
the full paper and DRR. No full branch build or full paper theorem is claimed.

The existing corrections remain: separating nodes with nonzero limiting
theta have no log-log term; the inverse-polarization error is O(1/T), not
O(|tau|). The Section 9 metric-convention question remains provisional.
