# Checked finite coercivity from strict positivity

The new producer and its ordinary-import audit pass Lean 4.28.0 with pinned
Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. Its one transitive axiom
report uses only propext, Classical.choice and Quot.sound. Both zero-dimensional
and one-dimensional regression examples pass. Exact source hashes, compiler
records, logs and genuine no-build audit setup provenance are retained in
`verification/jorgenson-finite-positive-coercivity-20261012/`.

`finitePositiveQuadratic_exists_coercivity` proves that a strictly positive
finite real quadratic form has a fixed positive coercivity constant relative
to the sum of squared coordinates. Continuity of the actual quadratic form
and compactness of the finite-dimensional unit sphere supply a positive
minimum. Homogeneous scaling extends it to all vectors. The finite sup-norm
comparison converts the bound to the squared-coordinate sum used by the
already checked one-node theta analysis. The empty-index case is included.

This proves the numeric coercivity constant rather than assuming one.
It can feed `finitePeriod_eventually_coercive`, which turns entrywise period
convergence into a uniform bound on nearby fibres. Neither theorem assumes
the theta limit. The seven previously accepted analytic prerequisites are
unchanged. Both new invocations passed under the one-thread, 6,500 MiB,
180-second-per-source limits.

The strict positivity input still has to come from the actual geometric
period matrix, for example by a genuine Riemann bilinear relation. This
milestone does not construct compact plumbing, integral cycles, normalized
holomorphic differentials or transported spin characteristics. Positivity
of the limiting determinant is still a separate input to the normalized
polarization endpoint. The spectral constants and canonical metric-map
comparison also remain open. No full paper or full-branch pass is claimed.

The historical candidate header is superseded only at the accepted source
hash in this receipt; unrelated candidates retain their status.
