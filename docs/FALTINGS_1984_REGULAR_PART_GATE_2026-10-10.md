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


## Focused iteration: actual local Cauchy charge (checked)

As of CI [#38099779144](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38099779144), branch head `d8dc6def713bf61326bac20ec4e7d18046fa3554`, the new analytic module `RequestProject/Faltings/Calculus/GreenLogarithmicCharge.lean` compiled in a **targeted 3,164-job import closure**, with the full Faltings root deliberately skipped. The source check passed. Each of the four printed axioms receipts is limited to `propext`, `Classical.choice`, `Quot.sound`.

This module **reuses** the existing checked `ChartCauchyFundamentalIdentity.complexInv_mul_localDbar_integral`, which gives the distributional identity

\[
\int_{\mathbb C}z^{-1}\partial_{\bar z}\varphi(z)\,dA(z)=-\pi\varphi(0).
\]

It now proves `chartCauchyPoleCharge_eq` for a literal `c/z` field, its unit and twice-unit normalizations, and `chartCauchyPoleCharge_unique_of_test` (one compactly supported \(C^1\) test \(\varphi\) with \(\varphi(0)\ne0\) and normalized charge forces \(c=1\)). This is **not a new fundamental-solution proof**: the previously accepted chart Cauchy integral is the analytic source. The result fixes the convention needed downstream and protects against an arbitrary-coefficient logarithmic pole.

The **next genuine gap** is the missing arrow:

\[
\text{actual M5 scalar Green inverse}\;\xrightarrow{\text{weak Laplacian identification}}\;
\text{normalized local Cauchy charge + smooth residual PDE}.
\]

The subsequent regularity argument should reuse `ChartCauchyRightInverse`, `ChartWeakDbarSmoothRegularity`, and `ChartSmoothRepresentativeGluing`, rather than rebuilding Cauchy/Weyl. In particular, the current spectral record `ArakelovGreenSpectralData` has no independently proved comparison with the original scalar Laplacian's distributional weak equation and therefore does not prove a unit logarithmic pole. The earlier geometric-specialization candidate in `M5GreenRegularPart.lean` is **not yet compiled at this head**; the 3,164-job green receipt covers ONLY the isolated Green limit and Cauchy charge modules. A later *single targeted* geometric compile, with reused compiled dependencies if available, remains required before integrating that candidate into main.


## Critical architectural correction: use the existing two-point heat parametrix

The previous attempts conflated diagonal heat-trace asymptotics with the stronger two-point data required to obtain the Green singularity. The source audit shows the stronger material *already exists*:

- `HeatKernelParametrixProfile.lean` proves `norm_measureHeatParametrixTerm_le` for every pair `x,y`, of size `(4 B C / sqrt t) (2 pi C sqrt t)^n`. This is genuine **two-point**, not integrated diagonal information.
- `HeatKernelParametrixRemainder.lean` proves the convergent correction series and the second-order tail bound.
- `ComplexFibreCutoffLocalKernelComparison.lean` proves a pointwise local-to-global kernel comparison (not merely L² equality); `ComplexFibreFrozenCorrectedKernelSemigroup.lean` proves a pointwise semigroup identity.
- `ChartHeatLocalCorrectedDiagonalAsymptotic.lean` gives a *diagonal* corrected-kernel expansion; this particular statement alone cannot establish an off-diagonal Green logarithmic pole.

The new `GreenHeatCorrectionIntegrability.lean` directly imports the first theorem and targets the time-integrability of each correction term for fixed endpoints (conditional on explicit time measurability); CI will validate it independently of the enormous Faltings root. The existing corrected-kernel tail estimates suggest an integrable `t^(-1/2)` correction, provided the *uniform* sum bound and measurability are specialized to the actual operator and neighborhood.

**The indispensable missing bridge** remains to identify a genuine **scalar** normalized Laplacian heat kernel with the constructed local/global heat kernel, then decompose it as `(4πt)^(-1) exp(-d(x,y)^2/(4t)) + R(t,x,y)` (up to the proven operator/measure convention), with uniform `t^(-1/2)` domination and joint continuity of its integrated remainder in a neighborhood of the diagonal. After the large-time zero-mode subtraction, integration gives the logarithmic pole with its **correct unit coefficient** for Faltings and continuity of the regular part. No part of this arrow may be filled by declaring the desired Green singularity as a data field.

Avoid another abstract spectral model, standalone local derivative cocycle, or full-root Lean build. Verify the **actual pointwise two-point bounds** and produce the local scalar heat kernel comparison first.
