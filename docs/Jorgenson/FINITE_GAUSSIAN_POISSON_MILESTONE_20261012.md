# Checked square-lattice Poisson reciprocity and growth

The exact Gaussian convention already used by the lattice convergence
producer now satisfies a proved one-dimensional Poisson formula, directly
specialized from Mathlib's Gaussian Fourier/Poisson theorem. The existing
absolutely convergent product factorization then gives the actual square
lattice identity `G_2(s) = G_2(1/s) / s` for every positive `s`.

Monotonicity of the actual nonnegative lattice sum is proved term by term.
For `0 < s <= 1`, reciprocity and the previously checked uniform Gaussian
bound give `G_2(s) <= (2/(1-exp(-pi)))^2 / s`. This is the correct
reciprocal-time two-dimensional growth, rather than the weaker bound
obtained by directly squaring a one-dimensional geometric tail estimate.

The producer and exact ordinary-import audit pass Lean 4.28.0 with four
standard-only transitive axiom reports and two concrete-time examples.
The five-module project closure has only one new producer; all existing
predecessors remain unchanged. Source hashes, bounded compiler records,
logs and genuine own-header no-build setup provenance are retained in
`verification/jorgenson-finite-gaussian-poisson-20261012/`.

The result is about the actual isotropic square-lattice Gaussian. It is
available as a majorant for the computed elliptic Fourier heat series,
but does not itself assert a geometric heat expansion for an arbitrary
complex period or a Kronecker regularized determinant. Only the exact
accepted source hash supersedes its historical candidate header.
