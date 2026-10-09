# Finite weak H¹ of the original global Dolbeault operator

The genuine global Hilbert adjoint now has compact graph inclusion. Its kernel is finite dimensional, and the literal weak L² cokernel of the original densely defined global dbar is linearly equivalent to that kernel. Every weak class has a unique harmonic representative.

The inputs are the original projective flat relative curve with smooth complex generic fibre, its line-coefficient geometry, an actual finite frame partition P, a positive smooth area density A, and a positive smooth Hermitian coefficient metric H. No extra elliptic estimate, compactness, adjoint compatibility, or finite-dimensionality hypothesis is supplied.

The proof constructs global chart tests and proves both mixed integral pairing identities on the original fields. Density extends these identities to the genuine integrated completions. Testing the actual Mathlib adjoint against the lifted cutoff test gives partial(chi H eta) = (partial chi) H eta - chi A H f. The proved complex mollifier/core theorem puts the conjugated pair in the accepted local dbar graph. Finite-chart Rellich and bounded multiplication by the reciprocal of the actual positive H recover the original finite form coordinates and prove compactness of the adjoint input.

Closed range was already proved. The harmonic equivalence uses precisely the actual adjoint graph vector (eta, 0), and its quotient is by the range of the original closed global operator. The exact graph norm and compact inclusion prove finite dimensionality by Riesz's theorem.

Accepted endpoints:

- complexFibreIntegratedAdjointGraph_hasWeakDpartial
- complexFibreIntegratedAdjointGraph_local_closedGraph
- complexFibreIntegratedAdjointGraphInput_isCompactOperator
- complexFibreIntegratedWeakL2H1EquivHarmonicOne
- complexFibreIntegratedWeakL2H1_existsUnique_harmonic
- complexFibreIntegratedWeakL2H1_finiteDimensional
- complexFibreIntegratedDbarOperator_finiteDimensional_cokernel

This checkpoint also retains the checked actual shifted-Laplacian eigenvector/domain identities and complementary weighted local adjoint estimate. Mollifier code is selectively adapted from EllipticPDE ae5e3390b889404f64f1a308f4934c72c60556d9 under Apache-2.0; original sources and provenance are retained beside the existing license.

All 22 new producer modules passed ordinary focused Lean 4.28 checks, one compiler thread, 6500 MB Lean bound and 180-second timeout per module. Existing accepted dependencies were reused; no old audit or full rebuild was run. The adjacent JSON records the actual successful producer exits.

Remaining: local weak-to-smooth regularity and the resulting smooth/sheaf H¹ identification, algebraic-analytic cohomology bijectivity, and Quillen spectral/zeta normalization. The integral Mumford coprime lattice consumer is now accepted and merged from Codex, while actual geometric powered comparisons and their boundary/metric identifications remain explicit obligations.
