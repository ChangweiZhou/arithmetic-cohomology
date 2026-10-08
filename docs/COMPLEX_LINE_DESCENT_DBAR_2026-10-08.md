# Actual line-valued smooth descent and Dolbeault differential

The two implementation modules and their plain-import audits passed Lean 4.28.0. All 18 named declaration closures are exactly `propext`, `Classical.choice`, and `Quot.sound`. The adjacent verification record identifies exact source hashes, successful commands and timings. No full repository build was run.

## Geometric inputs and genuine section data

The construction takes a number field `K`, a `ProjectiveFlatRelativeCurve K`, a ring homomorphism `σ : K →+* ℂ`, a proof `SmoothOfRelativeDimension 1 (genericFibreMap C)`, and an actual module sheaf `L : C.X.Modules`. It uses the actual `complexLine C σ L` frames and `complexFibreLineFrameChartIndex C σ L` already constructed from geometry. For `LocallyRankOne L`, the checked frame-chart covering theorem covers every complex point. The algebraic operations themselves work on the collection of all actual frame indices without selecting one distinguished frame per point.

`complexFibreSmoothLineZeroSubmodule` is a complex submodule of dependent families whose value at index i is defined only on the actual chart target. Smoothness means existence of a representative `F : ℂ → ℂ` which is `ContDiffOn ℝ ∞` on that target and has those values. Values outside the target are auxiliary witnesses, rather than extra section data.

Degree-zero agreement is the actual frame relation

    f_i(z) = g_ij(z) * f_j(T_ij(z)).

Here g is the evaluated algebraic frame transition and T is the actual coordinate change. Both have already been proved analytic on the complete genuine overlap.

`complexFibreSmoothLineOneSubmodule` consists of target-restricted smooth families of actual continuous real-linear maps `ℂ →L[ℝ] ℂ`. They are anti-complex in the tangent argument and satisfy the genuine weighted pullback law

    α_i(z) = g_ij(z) • (α_j(T_ij(z))).comp (fderiv ℝ T_ij z).

The law defines one-form descent; it is derived, not assumed, for the differential of every degree-zero input.

## Constructed differential

The principal endpoint has literal type

    complexFibreGlobalLineDbar C σ hSmooth L :
      complexFibreSmoothLineZeroSubmodule C σ hSmooth L →ₗ[ℂ]
        complexFibreSmoothLineOneSubmodule C σ hSmooth L.

It differentiates local smooth representatives with the existing actual `localDbarForm`. Equality of two representatives on the open target gives equality of their Fréchet derivatives there. The theorem `complexFibreGlobalLineDbar_apply_of_representative` proves that any representative of the same target values yields the same output; the choice used in the definition imposes no artificial linearity assumption.

The proof differentiates the degree-zero overlap relation using the previously checked frame covariance and actual transition analyticity. It proves smoothness, anti-complex linearity in tangent vectors, weighted descent, additivity and complex scalar linearity. `complexFibreLineZeroRepresentative_localDbarForm_overlap` is the derived gluing theorem. No differential compatibility field is required from the degree-zero input.

## Scope and next interface

This checkpoint gives the actual algebraic complex vector spaces in degrees zero and one and their Dolbeault map. The next interfaces are the realization of genuine global algebraic sections in its kernel and the characterization of the kernel by holomorphic local representatives. Those next sources are under construction and are not included as checked results here.

Higher differentials, section-space topologies and continuity, Dolbeault/sheaf-cohomology equivalences, harmonic representatives, spectral torsion, a geometric Quillen metric and full DRR remain separate obligations. The [shared ownership handoff](DRR_SHARED_OWNERSHIP_2026-10-08.md) records the agreed integral/analytic division and the already completed finite determinant comparisons.
