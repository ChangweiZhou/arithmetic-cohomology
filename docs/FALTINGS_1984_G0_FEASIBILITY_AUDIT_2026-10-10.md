# G0 source-level feasibility audit — Faltings 1984 (iteration 1)

Base snapshot: main 110a8eed3221882f1fcea4696c9ccfd6d5fc1ef6. Branch: codex/faltings1984-regularpart-20261010. Objective: identify the actual **scalar** heat operator, not construct more abstract Gaussian bounds. A source check is NOT a Lean proof of the missing statements.

| Necessary assertion | Existing source / theorem | Verdict |
|---|---|---|
| Original unit line O_X is locally free of rank one | DRR/Divisor/CurveInsertionSequence.lean explicitly invokes locallyRankOne_unit C.X | Available |
| Original unit line has finite smooth frame cover | Archimedean/ComplexFibreFiniteFramePartition.lean, complexFibre_exists_finite_frame_partition and complexFibreFiniteFramePartition from LocallyRankOne | Available (arbitrary local frames) |
| Positive smooth coefficient metric on any L | Archimedean/ComplexFibreSmoothLineMetric.lean, complexFibreSmoothLineCoefficientMetric (hL) | Available, but partition-selected; NOT the canonical norm of section 1 on O_X |
| Positive smooth area density on any L | Archimedean/ComplexFibreSmoothAreaDensity.lean, complexFibreSmoothAreaDensity (hL) | Available, but an arbitrary smooth form; NOT Faltings's canonical mu_Ar |
| Hodge inner product on holomorphic sections | Archimedean/M5HodgeMetric.lean, m5HodgeInner and m5HodgeInner_pos_def, with independent input H | Positive definite, but does NOT produce canonical measure from normalized holomorphic 1-forms |
| Original global Dolbeault closed graph, weak resolvent and spectral heat | Archimedean/ComplexFibreIntegratedGlobalGraph.lean, ComplexFibreIntegratedWeakResolvent.lean, ComplexFibreIntegratedSpectralHeat.lean | Available for any L, P, A, H; still lacks the normalized specialization L=O_X with unit metric and mu_Ar |
| Equality with original scalar Laplacian | Archimedean/ComplexFibreGlobalScalarDolbeault.lean gives algebraic global scalar dbar; M5ScalarLaplacian.lean instead packages a given Lp(R) Green operator | **MISSING** comparison of original real/complex scalar L2 and dense smooth graph with the specialized line operator |
| Zero eigenspace is constants | Archimedean/ComplexFibreIntegratedHarmonicKernel.lean proves kernel equivalent to actual resolvent eigenvalue 1 and finite dimensional | **MISSING** geometric identification with constants (requires connected complex curve). |
| Full scalar Green PDE and correct pole coefficient | Archimedean/M5ArakelovGreen.lean lists symmetry and zero mean; M5ScalarLaplacianAssembly.lean retains external regularity/Mercer data | **MISSING**. These inputs do not imply a unit singularity. |
| Original two-point heat correction bounds | Archimedean/HeatKernelParametrixRemainder.lean, norm_measureHeatParametrixTail_le with N=0 | **ALREADY PROVED**. The previous one-term integrability attempt was redundant. |

## G0a — first admissible new proof target: canonical norm on actual O_X

The metric produced by the general partition of unity is NOT automatically the norm in which the global unit section has length one. The source-level target is:

1. On original frame chart i, construct the coefficient u_i(z) of the actual everywhere-nonzero global unit section 1 of O_X. Prove its nonvanishing and smoothness from the existing geometric frame evaluations.
2. Define H_unit,i(z) = 1 / |u_i(z)|². Since the accepted coefficient convention is u_i = g_ij u_j on overlaps, H_unit obeys H_unit,i = H_unit,j / |g_ij|², matching ComplexFibreSmoothLineCoefficientMetric.transition and making |1| = 1 in EVERY frame. Prove independence of the chosen finite partition; do not define arbitrary H and merely call it unit.
3. Specialize the already constructed line L² and smooth dbar graph to L=O_X with this explicit H_unit. Compare to the original global scalar dbar source on a dense smooth core. The space identification is complex-linear; the given M5 abstract REAL Lp operator is not automatically the same.
4. For a connected compact complex fibre, derive that zero dbar means a constant; do not tacitly infer connectedness from the relative-dimension-one condition. If connectedness is not part of the original geometric structure, record the exact extra hypothesis and its source.

**Only once the actual scalar specialization is proved** is it rational to use the existing full two-point parametrix bounds for the scalar Green kernel.

## G0b — independently indispensable normalization of Faltings's measure

For genus g>0, Faltings (1984) p.393 defines the Arakelov probability area form from an orthonormal basis of holomorphic 1-forms. This requires an INTRINSIC wedge integral on the actual relative canonical line and an identified finite-dimensional H0(omega), not an arbitrary Hermitian metric H chosen on the line. Construct the positive probability measure mu_Ar and prove its smooth coordinate density and exact mass 1. Do not conflate m5HodgeInner with that construction without an independent metric comparison.

**A useful exact normalization test:** the accepted Euclidean Gaussian is a/(pi t) exp(-a r²/t). For an operator heat kernel measured against a dxdy, the density-normalized leading coefficient is 1/(pi t) exp(-a r²/t). Its time primitive has singular coefficient -2/pi log r (not -1/2pi). Matching Faltings's convention g=-log r+O(1) therefore requires the correct principal-symbol/inverse-operator factor. The factor must be calculated from the original scalar dbar adjoint and the stated measure, not assumed.

## Decisions from iteration 1

- Do not spend any more Lean time on GreenHeatCorrectionIntegrability: its CI failed and the whole-sum result subsumes its goal. File and CI step removed from the active branch.
- The preliminary M5GreenRegularPart proof required an unproved logarithmic regular-part hypothesis and its original geometric import was never compiler-certified; remove it from the active branch/import root rather than claim G2 progress. The accepted elementary lemma and Cauchy charge proof remain available in their isolated modules.
- Do not run the full Faltings root build as a substitute for a missing scalar operator comparison.
- Next coding is ONLY u_i/H_unit and its canonical transition equality, using original unit-sheaf frame geometry. If the geometric evaluation needed for u_i is absent, report that one exact missing source theorem instead of introducing an abstract section coefficient.


## Iteration 1b: precise source of the unit coefficient (additional deduplication)

An inspection of the existing algebraic-to-analytic sheaf map narrows G0a substantially. These original-geometry declarations **already exist on main**:

- Archimedean/ComplexFibreAlgebraicLineSections.lean: ComplexFibreAlgebraicLineSection is Γ(complexLine C σ L, ⊤), complexFibreAlgebraicLineRealization sends its actual section to a smooth coefficient family, and complexFibreAlgebraicLineRealization_dbar_zero proves it lies in the actual global dbar kernel.
- Archimedean/ComplexFibreAlgebraicLineCoefficients.lean: complexFibreAlgebraicLineCoefficient_apply / _overlap / _analyticOnNhd produce actual analytic frame coefficients, with EXACT transformation u_i(z) = g_ij(z) u_j(T_ij z). No new frame cocycle or smoothness proof is needed.
- Archimedean/ComplexFibreAlgebraicLineSections.lean: sectionEvaluation_affineSectionScalarMap verifies that evaluation of an original constant scalar section really gives that scalar in the complex fibre.
- The pinned Mathlib revision 8f9d9cff6bd728b17a24e163c9402775d9e6a365 includes SheafOfModules.pullbackObjUnitToUnit and pullbackObjFreeIso in Mathlib/Algebra/Category/ModuleCat/Sheaf/PullbackFree.lean. **Caution:** the generic isomorphism has final-functor hypotheses. Its applicability to the original Scheme.Modules.pullback and the exact sheaf unit must be checked, not inferred merely from a name.

Thus the first Lean target is **not** analytic frame descent. It is the concrete algebraic construction of the canonical nowhere-zero section s_one of complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf), via actual pullback of the sheaf unit, and a proof that each existing evaluated coefficient u_i is nonzero. ONLY THEN instantiate the explicit formula H_unit,i=1/|u_i|² using existing positivity/smoothness/overlap facts. Avoid an additional chosen unit-coefficient structure or free nonzero-section hypothesis disguised as a constructed object.

**Source-evidence conclusion:** local frames, realization, analytic coefficients, overlap cocycle and scalar section evaluation are already solved. The remaining G0a proof obligation has narrowed to the *canonical pullback unit section and its nonvanishing*. No new Lean theorem is claimed in this audit.


## Supplementary metric conventions — Jorgenson–Kramer (user-supplied PDF, §2.1–2.2)

These are SOURCE DEFINITIONS, not a Lean claim. The supplement covers genus g>1; Faltings's original genus-one case remains a separate gate.

**Canonical probability measure and Arakelov residual metric must not be conflated.**

1. The Petersson inner product on the original H⁰(X,Ω¹) is (i/2) ∫ ω ∧ conjugate(η), with the paper's complex form orientation. For an orthonormal basis ω₁,...,ω_g, the canonical form is μ_can = (i/(2g)) Σ ω_j ∧ conjugate(ω_j). It is basis-independent and has total mass one. These are Jorgenson–Kramer §2.1, PDF pp.2–3.
2. The Green function g_μ satisfies d_z d_z^c g_μ(z,w) + δ_w(z) = μ(z)/vol_μ(X), integral_X g_μ(z,w) μ(z)=0, and g_μ(z,w)+log|z−w|² is locally bounded. The Green regular part must be proved for the ACTUAL kernel.
3. The residual squared Hermitian metric on Ω¹ is ||dz||²_(μ,res) = lim_(w→z) exp(g_μ(z,w)) |z−w|². Jorgenson–Kramer define μ_Ar as the (1,1)-form associated to the residual metric of μ_can: μ_Ar=(i/2)dz∧dbar(z)/||dz||²_(μ_can,res). Thus μ_Ar and μ_can are GENERALLY DISTINCT. Faltings's canonical probability measure in the normalized Green inversion is μ_can.
4. The independent canonical metric on the trivial analytic O_X is ||f(P)||² = |f(P)|² in the actual global unit trivialization: ||1||=1. The supplementary paper does not prove the algebraic base-change sheaf isomorphism or its analytification.
5. Source SIGN WARNING: Faltings §3 uses an additive g_F whose local behavior is +log|z−w| and a vanishing multiplicative exp(g_F). Jorgenson–Kramer use an additive g_JK whose local behavior is −log|z−w|² and a blowing-up exp(g_JK). Locally g_JK is −2g_F to leading logarithmic order, but a GLOBAL conversion must match the canonical measure, PDE normalization and mean zero; do NOT identify their respective G functions as the same symbol.

**G0a updated gate:** an earlier attempted scheme-theoretic base-change unit ISOMORPHISM failed (CI #38101048451), precisely because generic Mathlib pullbackObjUnitToUnit was not known to be invertible for this scheme morphism. It has now been corrected to an actual constructed canonical MORPHISM. The separate new module ComplexFibreCanonicalScalarMetric.lean constructs the norm-one smooth scalar unit on the actual complex-fibre point type. A genuine sheaf-level isomorphism and transport of this norm remain open, independently of any metric on Omega_X.

The omega residual metric cannot be constructed from the Jorgenson–Kramer formula until the actual canonical Green function and regular part have been proved. Never assume the desired residual diagonal limit as a hidden metric structure field and claim G0 or G2 complete.


### Formal-coordinate audit for the omega residual norm (definition, not existence)

Take a local holomorphic coordinate z with the source convention
g_can(z,w) = −log |z−w|² + ρ_z(z,w), where ρ_z has a finite diagonal limit.
The Jorgenson–Kramer squared residual metric is h_z(z) = exp(ρ_z(z,z)).
For another actual chart u=φ(z), φ'(z)≠0,
ρ_u(z,w) = ρ_z(z,w) + log (|φ(z)−φ(w)|²/|z−w|²)
and the quotient tends to |φ'(z)|². Consequently
h_u(u(z)) = |φ'(z)|² h_z(z),
precisely the cotangent-line transformation law because du=φ'(z)dz.
This transport is local/conditional on the actual Green regular part; the
original project already has chart derivative and cocycle lemmas in
M5ActualChartDiagonalGreen.lean and M5ActualChartScaleCocycle.lean.
Do not reprove these as an abstract exercise. The missing geometric input
is the ACTUAL normalized scalar Green kernel, not the chart derivative.


## G0a resumed: finality theorem ACCEPTED; original geometric bridge pending compilation

- Standalone exact file: `RequestProject/Faltings/Calculus/TopologicalOpensFinal.lean`.
- Lean CI receipt: [#38103750100](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38103750100), **completed success**, pinned Mathlib cache, exact `lake env lean RequestProject/Faltings/Calculus/TopologicalOpensFinal.lean`, no project geometry imports and no project-module builds. No Lean errors.
- Accepted theorem `ArithCoh.Faltings.Calculus.opensMap_final`: the inverse-image functor on open sets of an arbitrary continuous map is final. Proof uses the existing source-side `Opens.leMapTop` and filtered-category characterization of finality, with common cocone `⊤`. It is a genuine theorem, NOT an extra geometric assumption.
- Geometric application: `RequestProject/Archimedean/ComplexFibreUnitLineBridge.lean` now uses this theorem to supply the missing `Final` instance, then invokes Mathlib's `SheafOfModules.pullbackObjUnitToUnit` isomorphism. The intended actual result is `complexFibrePullbackUnitIso : (complexFibreι)^* O_X ≅ O_(Xσ)`. A canonical section `complexFibrePulledUnitSection` has also been defined as the inverse image of the identity section.
- **Verification boundary:** these last two geometric declarations have not been elaborated by Lean on this branch. Their original import closure was 8,000+ jobs in a cold runner. DO NOT claim the sheaf isomorphism or its global section is compiler-certified. Only the independent finality theorem is checked.
- **Canonical metric status:** `ComplexFibreCanonicalScalarMetric.lean` defines the correct pointwise norm `||f(P)||² = |f(P)|²` and `||1||=1` on the actual complex-fibre scalar function model, but the actual sheaf-to-smooth-section comparison and metric transport are separate unverified gates. The Arakelov residual metric on `Ω_X` depends on the actual canonical Green regular part, per Jorgenson–Kramer §2.2, and is not completed at G0a.
- No automatic cold geometric build was reenabled. The new fast workflow matches only changes to the standalone finality module, is time-capped at eight minutes, and did not compile an 8,000-module project closure.

**Next and only justified G0a action:** elaborate the `complexFibrePullbackUnitIso` and `complexFibrePulledUnitSection` using a prebuilt geometric environment or an explicitly authorized one-off integration check, then derive original frame evaluation of the global unit and transport the canonical scalar norm. Do not resume M5 spectral Green infrastructure in place of this proof.
