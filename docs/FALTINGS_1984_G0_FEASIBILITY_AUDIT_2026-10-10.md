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
