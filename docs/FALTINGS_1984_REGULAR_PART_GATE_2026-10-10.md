# Faltings 1984 Theorem 1(iii): revived analytic proof gate

Date: 2026-10-10.
Source: G. Faltings, *Calculus on Arithmetic Surfaces*, *Annals of Mathematics* **119** (1984), pp. 387–424. Here pp. 390, 392–396.
Base: `main@110a8eed3221882f1fcea4696c9ccfd6d5fc1ef6`.
Working branch: `codex/faltings1984-regularpart-20261010`.

## What the primary source requires

Faltings defines the multiplicative Green function (G_F(P,Q)) with a **simple zero** at (Q=P); its metric on (𝓞(P)) determines the residue-compatible metric on ω through
(operatorname{Res}_P:(ωotimes𝓞(P))|_P\cong\mathbb C).
His Theorem 1(iii), p. 395, states that the *actual* determinant-of-cohomology insertion
[
\lambda(R\Gamma(X,𝓞(D-P)))\otimes𝓞(D)|_P
\longrightarrow \lambda(R\Gamma(X,𝓞(D)))
]
is an isometry. The proof on p. 396 invokes Green symmetry for order independence, and separately requires theta/Jacobian descent for isometry invariance.

The existing M5 source uses **inverse-Laplacian** kernel `G.green`, with the opposite sign to Faltings's (log G_F). Consequently the desired multiplicative factor is (exp(-g(P,Q))). One expects a local coordinate (z) centered at (P) to satisfy:
[
g(P,Q)=-\log|z(Q)|+r_z(Q),
\qquad r_z(Q)\to r_z(P)\in\mathbb R.
]
Then (exp(-g(P,Q))/|z(Q)|\to\exp(-r_z(P))>0).

## Independently checked material already on main (do not duplicate)

- `RequestProject/Faltings/Calculus/M5RepeatedPointMetricBridge.lean`: Green insertion increments for nonreduced finite divisors, *conditional* on diagonal log norms.
- `RequestProject/Faltings/Calculus/M5ActualChartDiagonalGreen.lean`: actual analytic chart derivative transports an existing coefficient (PR #36).
- `RequestProject/Faltings/Calculus/M5ActualChartScaleCocycle.lean`: actual three-chart derivative/log cocycle (PR #46).
- `RequestProject/DRR/Divisor/CurveInsertionSequence.lean`, `CurveInsertionMaps.lean`, and `RequestProject/Mumford/SurfaceGeometricDeterminantTransport.lean`: actual geometric insertion and integral determinant-line transports. These have **no** independently identified Faltings metric yet.

## New proof slice

`RequestProject/Faltings/Calculus/M5GreenRegularPart.lean` contains:

1. `greenExpLeading_of_logRegularPart`: proves by punctured-filter limit, the real exponential identity, and continuity that
[
 g(w)+\log|w-z|\to r
\Longrightarrow
\frac{\exp(-g(w))}{|w-z|}\to\exp(-r).
]
The analytic **input** is the regular part of an additive Green kernel, *not* the output leading-coefficient limit.
2. `m5GreenLeadingCoefficient_of_regularPart`: applies this to the pre-existing `M5ArakelovGreenData.green`, explicitly showing that the zero-diagonal extension equals the actual off-diagonal kernel on an eventual punctured neighborhood of a genuine frame chart. Chart injectivity follows from the actual partial homeomorphism.
3. `m5GreenLeadingCoefficient_actualChart_of_regularPart`: inserts the resulting coefficient (not a separately assumed one) into the pre-existing actual-chart derivative theorem, yielding
[
c_{j}=\exp(-r_i)/|T'_{ij}(z)|.
]
4. `m5ZeroKernelCopy` and `m5ZeroKernelCopy_offDiagonal`: a formal **countermodel** to deriving any logarithmic pole from `M5ArakelovGreenData` *alone*. Replacing `green` with the zero function preserves that structure's listed symmetry, mean-zero, volume and separately provided metric, but yields multiplicative factor exactly (1) for every pair of distinct actual points. This is NOT a Green PDE solution. It is a proof that the existing interface lacks a necessary analytic condition.

## Precise remaining independent proof obligations

**A. Non-circular PDE input (hard):** construct the original **scalar** Arakelov Laplacian, its inverse kernel and local distributional fundamental solution; prove in a genuine complex-curve chart that the actual inverse has **unit** coefficient (-\log|z|) and a continuous regular part (r_z). The current `ArakelovGreenSpectralData` packages a positive eigenvalue sequence, eigenfunctions, and a chosen kernel/termwise integral interchange, *not an independently identified scalar-Laplacian PDE with fundamental-solution asymptotics*. An arbitrary spectral eigenvalue decay need not enforce the unit singularity. Avoid concluding the goal from symmetry/zero mean/spectral existence alone.

**B. Actual fibre metric:** prove that the produced limit equips the honest 𝓞(P)|_P fibre with its canonical norm and that the residue map against the relative dualizing sheaf is an isometry. Pointwise positive scalar factors alone do not produce line-bundle Hermitian metrics.

**C. Actual determinant-line isometry:** use the already constructed `CurveInsertionSequence`/`CurveInsertionMaps`, geometric H^0/H^1 and determinant model maps, and prove norm preservation for independently constructed metrics, including repeated points/order independence; do NOT define a metric by transporting across the map that is to be shown isometric.

**D. Theta descent:** separately prove the independence of line-bundle presentation and the Picard/Jacobian argument needed for Theorem 1(i/ii). Only then start Faltings's Theorem 3 actual arithmetic Euler characteristic (torsion and Haar volumes).

### Verification standard

Run focused `lake build RequestProject.Faltings`, `lake env lean RequestProject/Faltings/Audit.lean`, and `python3 scripts/check_source.py` on pinned Lean 4.28/Mathlib. Inspect new `#print axioms`: only standard Lean logical axioms accepted. A green run verifies these particular implications, *not* PDE input A or full Faltings Theorem 1/3. Do not merge an unverified draft.
