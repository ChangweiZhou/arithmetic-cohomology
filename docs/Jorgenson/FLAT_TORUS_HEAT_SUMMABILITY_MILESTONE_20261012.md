# Checked explicit elliptic coercivity and heat-series convergence

The literal frequency expression now has an explicit positive lower bound:
its eigenvalue is at least `c * (u^2 + v^2)`, where
`c = 4*pi^2 / (2*b^2 + 1 + 2*a^2)` and `b` is nonzero.
The bound follows from a displayed sum-of-squares identity rather than an
assumed ellipticity constant. Nonnegativity and the precise zero-frequency
criterion are also proved.

At every positive time, the actual integer-frequency heat exponential is
bounded above by the already checked finite-lattice Gaussian. Its absolute
summability follows. This includes the constant mode; no deleted-mode or
multiplicity convention is implicit.

The producer and its exact ordinary-import audit pass Lean 4.28.0 with five
standard-only transitive axiom reports and two square-torus examples.
All accepted prerequisites are unchanged. Source hashes, bounded compiler
records, logs and genuine own-header no-build audit setup provenance are in
`verification/jorgenson-flat-torus-heat-summability-20261012/`.

This is an actual convergence theorem, not the near-zero heat asymptotic or
a regularized determinant evaluation. The reciprocal-time leading term,
its geometric normalization, and the Kronecker constant remain separate
proof gates. Only the exact accepted source hash supersedes its historical
candidate header.
