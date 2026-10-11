# Faltings 1984 — critical-path reset (2026-10-10)

**Scope:** Theorem 1(iii) of Faltings, *Calculus on Arithmetic Surfaces*, Ann. Math. 119 (1984), pp. 392–399. Work toward Theorem 3 only after the metric/insertion theorem. This is a roadmap, **not** a claim that these theorems have been formalized. Open acceptance issue: #24.

**Mandatory rule:** work BACKWARD from Faltings's exact geometric assertion. Do not write a new Lean theorem unless it closes one of gates G0–G4 below. Start every iteration by finding whether the claimed missing theorem ALREADY EXISTS, including its correct types/measure and its full hypothesis list.

## 1. Verified assets, with honest limitations

| Original module | Existing construction | Limitation |
|---|---|---|
| Archimedean/ChartSourceFrozenHeatKernel.lean | Literal normalized Gaussian q_(a,t)(z) = a/(pi t) exp(-a|z|²/t); integral = 1 | Euclidean-area frozen model, not automatically the scalar Arakelov heat kernel |
| Archimedean/HeatKernelParametrixProfile.lean | Two-point bound on n-th Volterra term, O(t^(-1/2)(2pi C sqrt(t))^n) | Abstract kernel estimate |
| Archimedean/HeatKernelParametrixRemainder.lean | Bound on the WHOLE sum, including tail at N=0 | Already enough for an O(t^(-1/2)) two-point correction; do NOT repeat termwise integrability |
| Archimedean/ComplexFibreCutoffLocalKernelComparison.lean | Actual line-bundle local/global POINTWISE identity with a defect convolution | Uniform off-diagonal scalar comparison still requires a proof |
| Archimedean/ComplexFibreIntegratedSpectralHeat.lean | Actual line-bundle Hilbert heat semigroup | Its scalar-unit-sheaf specialization, canonical measure and generator normalization are not established |
| Archimedean/ComplexFibreIntegratedHeatTraceAsymptotic.lean | Global integrated diagonal heat-TRACE asymptotics | Not a substitute for an off-diagonal scalar kernel |
| Archimedean/ComplexFibreFrozenCorrectedKernelSemigroup.lean | Pointwise continuous counted-plane semigroup | Must identify with original scalar heat semigroup and recover geometric scalar kernel |
| Archimedean/M5ArakelovGreen.lean | Symmetry, zero mean and separately chosen metric in named structure | No actual Laplacian PDE or unit logarithmic pole; zero-kernel copy is a countermodel to such an implication |
| Archimedean/M5ScalarLaplacian.lean and M5ScalarLaplacianAssembly.lean | Abstract compact positive operator + spectral assembly | Core operator is provided, not derived from original scalar geometry; regularity/Mercer still hypotheses |
| Faltings/Calculus/GreenRegularPartElementary.lean | Conditional leading coefficient from a regular part | Does not produce the regular part |
| Faltings/Calculus/GreenLogarithmicCharge.lean | Actual local Cauchy-pole charge (green CI #38099779144) | Not yet tied to the global Green PDE |

**RETIRE a detour:** Faltings/Calculus/GreenHeatCorrectionIntegrability.lean tried to prove single-term time integrability, retaining an independent measurability hypothesis. CI #38100230632 failed on an elaboration mismatch. That result is redundant: the full correction N=0 bound is already proved. It must not be repaired and counted as progress.

## 2. Strict proof graph

### G0 (FIRST HARD GATE): construct and normalize the ACTUAL scalar heat operator

Specialize the accepted line Dolbeault geometry to the genuine sheaf unit L = O_X, with its canonical trivial Hermitian metric, not an arbitrary chart weight. Build Faltings's Arakelov probability measure mu_Ar from orthonormal global holomorphic 1-forms, or prove it coincides with a measure already constructed.

**Acceptance statements, all must be source-linked:**
1. An explicit canonical scalar L² space and isometric identification with the specialized original complex-fibre integrated line L².
2. Equality of the original scalar Laplacian and the specialized closed Dolbeault Laplacian on a dense smooth core, with exact factors of pi, 2 and 4; extension to heat semigroups by actual graph/spectral uniqueness.
3. The zero-eigenspace is exactly the constants; identify the scalar heat zero-mode kernel with projection onto constants relative to mu_Ar.
4. The heat and area kernels use the SAME probability measure and source/target chart normalization.

Reject any new unproved structure containing these four conclusions as hypotheses.

**Go/no-go:** if direct specialization is blocked after TWO small, targeted attempts, pivot to the actual scalar weak dbar/Poisson-current construction. Do not continue the unrelated M5 spectral Green architecture.

### G1: source-faithful TWO-POINT scalar heat parametrix

Transfer the already proved Gaussian, complete Volterra-sum bound and the pointwise line-kernel comparison to the G0 scalar heat kernel. For a fixed neighborhood of its diagonal, prove
\[
k_t(P,Q)=k_t^{(0)}(P,Q)+R_t(P,Q),\qquad |R_t(P,Q)|\le C t^{-1/2},
\quad 0<t\le\tau
\]
with a CONSTANT uniform in both endpoints. Prove positive-time continuity; check the extra defect-convolution term explicitly, not by ignoring it.

G1 FAILS if its conclusion concerns merely an arbitrary kernel K, the heat-trace diagonal, or an abstract line heat kernel of unspecified scalar normalization.

### G2: integrate the ACTUAL heat kernel into Faltings's Green function

Let Pi_0 be G0's genuine constant-mode kernel. With c_Fal determined from the G0 principal symbol (never chosen simply to force the goal), construct
\[
g(P,Q)=c_{\mathrm{Fal}}\int_0^\infty (k_t(P,Q)-\Pi_0(P,Q))dt,\quad P\ne Q.
\]
Prove convergence at small time from G1 and at large time from a genuine positive spectral gap plus positive-time smoothing. Prove the original weak PDE, symmetry, zero mean and, for actual coordinate z,
\[
g(P,Q)=-\log|z(Q)-z(P)|+r_z(P,Q),\quad
r_z(P,Q)\to r_z(P,P)\in\mathbb R.
\]
The full-sum bound and uniform dominated convergence supply continuous small-time correction; no separate termwise estimates are needed.

**Already solved on PAPER for the leading Gaussian:** for fixed a,tau>0 and r>0,
\[
F_{a,\tau}(r):=\int_0^\tau \frac{a}{\pi t}e^{-ar^2/t}\,dt,\qquad
F'_{a,\tau}(r)=-\frac{2a}{\pi r}e^{-ar^2/\tau}.
\]
Therefore
\[
0\le \frac{d}{dr}\left(F_{a,\tau}(r)+\frac{2a}{\pi}\log r\right)
=\frac{2a}{\pi r}(1-e^{-ar^2/\tau})
\le \frac{2a^2}{\pi\tau}r.
\]
Thus F+(2a/pi)log(r) has a finite radial limit at r=0 and quadratic remainder bound a²r²/(pi tau). This proves the explicit frozen-Gaussian regular part, **not** the genuine kernel's singularity or the correct c_Fal: G0/G1 are indispensable. Normalization by the source area density changes this coefficient; compute the actual factor before claiming a simple zero.

### G3: actual geometric point-fibre and residue metrics

From the G2 positive leading coefficient, construct a Hermitian metric on the genuine geometric O(P)|_P. Reuse the accepted M5ActualChartDiagonalGreen and M5ActualChartScaleCocycle for its change of coordinate and triple-overlap coherence. Prove the residue map (omega_X tensor O(P))|_P ≃ C is an isometry in the reciprocal cotangent metric. Prove repeated-point and insertion-fibre compatibility. A real scalar rho without a corresponding geometric line is NOT sufficient.

### G4: Faltings Theorem 1(iii) on original determinant cohomology

Reuse without redefinition:
- DRR/Divisor/CurveInsertionSequence.lean — original geometric sheaf exact sequence;
- DRR/Divisor/SheafLambdaExact.lean and CurveInsertionMaps.lean — determinant map from actual H0/H1;
- Mumford/SurfaceGeometricDeterminantTransport.lean — finite-model integral line comparison.

Build determinant metrics coherently from one reference line and the *independently constructed G3* Green point-fibre norms. Prove consistency for addition/removal, order, repeated points, and line-presentation comparison. Do not declare an arbitrary determinant isometry as data. Independence and global coherence are part of the theorem, not discretionary.

**Later work deliberately separated:** theta/Jacobian descent for Theorem 1(i/ii), actual arithmetic Euler characteristic from H0/H1 lattices, torsion and Haar volumes for Theorem 3. Neither the earlier numerical eulerCharRR nor conditional Quillen/DRR models satisfy those obligations.

## 3. Operational controls to prevent another open-ended formalization

1. Before any coding, write the EXACT target and check the existing import/theorem list for it. No duplicates disguised under different names.
2. A change must directly construct one of G0–G4 from the original curve. Do not add analytic scaffolding solely because it is easy to formalize.
3. One theorem/file target at a time: lake env lean single-file or lake build full.module.path. Run #print axioms on the specific endpoint. Green focused results so far concern only named submodules.
4. NEVER run lake build RequestProject.Faltings on each edit. Prior ~8,170-job run was an avoidable dependency explosion. Full-root compilation is reserved for a **completed gate**, not a small lemma.
5. Source and math acceptance first, compile second. No assumed isometry, restated PDE hypothesis, sorryAx, or unexplained normalization. No merge on failed/unverified CI. Compare latest main immediately before any merge.
6. After two failed focused attempts at one gate, STOP, report the exact blocker and choose a different established route. Never substitute ten nearby lemmas for one unresolved theorem.

## 4. Immediate iteration contract

**ONLY G0**: audit, against current main, the actual canonical O_X metric, mu_Ar, dense-core scalar generator equality and constant zero-mode. Each one gets PROVED / MISSING with exact theorem/import. If absent, the first proof target is the actual scalar operator identification, NOT more Volterra estimates and NOT the Green leading-coefficient transport. Do not widen to G1 until G0 is mathematically justified.
