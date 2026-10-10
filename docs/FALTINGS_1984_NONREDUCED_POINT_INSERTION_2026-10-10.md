# Faltings 1984 — nonreduced point insertion, exact boundary and next geometric gate

Date: 2026-10-10. Primary source: G. Faltings, *Calculus on Arithmetic Surfaces* (1984), printed pp. 390, 392–396, especially Theorem 1(iii) on printed p. 395.

## Reuse and source

The already accepted `ReducedGreenMetricPrimitive`, `ReducedGreenMetricProduct` on main establish a scalar product over **distinct** inserted points. The original Arakelov Green function has `G(P,P)=0` (p. 393); evaluating `log G(P,P)` is not a legitimate shortcut. Theorem 1(iii) uses the metric on the **quotient fibre** `O(D)[P]` of the genuine short exact sequence `0 -> O(D-P) -> O(D) -> O(D)[P] -> 0`.

The existing actual geometric modules `DRR/Divisor/CurveInsertionSequence`, `CurveInsertionMaps`, `CurveInsertionKernelCoherence`, and `Mumford/SurfaceGeometricDeterminantTransport` are deliberately **not** recopied. Their maps concern actual cohomology determinants, without an admissible complex metric identification.

## New precise theorem on a finite point support

For a finite labelled set of points P and real coefficients `n_p`, supply a symmetric off-diagonal positive Green kernel `G` and separate finite real scalars `rho(p)` for the *chosen tangent/residue frames* at each p. This is not the same as evaluating `log G(p,p)`, which diverges.

Set `K(p,q)=log G(p,q)` if `p != q` and `K(p,p)=rho(p)`; define

`H(n) = (1/2) (sum_(p,q) n_p n_q K(p,q) - sum_p n_p K(p,p)) + sum_p n_p rho(p)`.

Equivalently, `H(n) = (1/2) sum_(p,q) n_p n_q K(p,q) + (1/2) sum_p n_p rho(p)`. The new Lean file proves from the literal double sum:

`H(n + delta_p) - H(n) = (n_p + 1) rho(p) + sum_(q != p) n_q log G(p,q)`.

For one point, `H(delta_p)=rho(p)`, and `H(2 delta_p)=3 rho(p)`, hence the first and second insertion factors are different. Exponentiation produces a strictly positive numerical scale and a multiplicative insertion recurrence.

The algebraic theorem works for signed real coefficient vectors; its geometric divisor interpretation pertains to integer multiplicities. No analytic Green PDE or admissible hermitian metric on a scheme is encoded by a finite real quadratic function.

## Concurrent main and nonduplication

Concurrent main commit `6cf225e` adds `M5GreenFiniteMetricBridge`, identifying the **existing** reduced Green factors with off-diagonal Green data at actual complex points. This new module is different: it handles repetitions and the diagonal contribution, and the current branch now adds `M5RepeatedPointMetricBridge`, instantiating the nonreduced formula on finite injective indexings of these same complex points. The off-diagonal symmetry and positivity come from existing M5 theorems. The paper's p. 393 notation is `g_F=log G_F` with **`-g_F`** the positive Laplacian inverse, whereas the existing M5 spectral field named `green` uses the inverse-kernel sign. Consequently its factor `exp(-G.green)` has the appropriate sign. Identification with the genuine analytic Arakelov Green function remains conditional on the missing analytic comparison. Merge both streams; never copy a second kernel.

## Still-unproved genuine geometric steps

1. Build and normalize the Arakelov Green kernel and the residue/tangent norm `rho` at actual complex points, including frame-change coherence. M5 currently needs a named spectral analytic premise.
2. Extend the currently checked finite-index numerical bridge to actual invertible tangent/residue fibres, proving frame-change and the geometric quotient line's norm at every insertion.
3. Construct the actual metrized determinant of cohomology and prove the **existing** geometric insertion map is an isometry for this independently constructed norm. It is circular to define the norm solely by transporting it through a map being asserted isometric.
4. Theta/Jacobian descent and the common normalization (Theorem 1(i,ii)); then genuine Haar/torsion arithmetic Euler characteristic from H0/H1, needed by Theorem 3.
5. Hodge height comparison (Theorem 4(c)), Noether metric/boundary normalization (Theorem 6) and other theorems remain independent.

This change **does not** close [Issue #24](https://github.com/ChangweiZhou/arithmetic-cohomology/issues/24), assert Faltings 1984 Riemann–Roch, or formalize the 2021 degeneration paper.

Initial executable proof passed focused CI: https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38087024647 . Merged-main M5 specialization verification: https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38087441593 . Verify pinned `lake build RequestProject.Faltings`, `lake env lean RequestProject/Faltings/Audit.lean`, and `scripts/check_source.py` before acceptance. A green focused CI is not a full repository build.
