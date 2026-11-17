# Zhang: reuse audit of the remaining hypotheses (Phase 4, 2026-11-17)

Scope: every hypothesis, named input and abstract datum left in
`RequestProject/Zhang/*` after Phases 1–3.

Refs searched: `zhang/phase1` (= `codex/mumford-branch` 6b8824497 + Zhang),
`origin/main` (d6a030ec5), `origin/codex/wentworth-branch` (4b9e348c6) and
`origin/muse-branch` (d5bb06967). The other refs in the brief (`jorgenson/branch`,
`codex/drr-branch`, `codex/faltings-branch`, `claude/gifted-allen-66nogn`) are
ancestors of `zhang/phase1`, so their content is already in the tree. For every
item below, the non-ancestor refs contain nothing more advanced than
`zhang/phase1`: either the same files or none at all.

Docs read: `docs/BRANCH_STATUS.md`, receipts under `verification/faltings-talk-*`.

Status key:
- **closed** — the item is discharged in Phase 4;
- **partial** — part of the item is available in the repo;
- **absent** — nothing usable exists in the repo.

| Item (Zhang Lean name) | Existing declaration(s): ref, path | Status | Wiring |
|---|---|---|---|
| `StacksProperCohomologyFinite` (finiteness of `Hᵠ(X, O(E))` over `𝓞_K`) | `curve_HR_finite` (RequestProject/DRR/Divisor/CurveCrossEffect.lean), from `arithmeticCurve_Hq_finite` (RequestProject/ProjectiveFiniteness/ArithmeticCurve.lean); zhang/phase1 | **closed** | `stacksProperCohomologyFinite_holds`; the hypothesis `hFin` is removed from `h1_vanishing_of_fibres`, `h1_vanishing_of_fibrewise_positive`, `zhang_theorem_1_3`, `zhang_h1_vanishing_of_stacks` |
| `hcomp` in `sup_le_L2_atlas` (chart integral ≤ `C_A ∫ N dμ`) | `complexFibreGlobalAreaMeasure_closedDisk_integral`, `_compact_chart_integral` (RequestProject/Archimedean/ComplexFibreGlobalAreaCompactChart.lean); `complexFibreGlobalAreaMeasure_integrable`; FaltingsTalk `diskTransport` / `lintegral_image_holomorphic` (not needed) | **closed** | `exists_pos_le_weight`, `chart_ball_integral_le_global`, `sup_le_L2_frameAtlas` (SupNormFibre.lean). The remaining hypotheses are geometric data: a finite cover by chart pieces with a margin `r₀`, and the density bound `a` (which exists by `exists_pos_le_weight`) |
| Weak Green equation (Theorem 2.1 route; `twistCurvature`) | `complexFibreNormalizedLogPotential_faltings_weak_identity` (RequestProject/Archimedean/ComplexFibreNormalizedGreenPotential.lean): `∫ g_q LF t dμ_A = t(q) − V⁻¹∫t`, for every smooth `A`; off-pole germ form `complexFibreNormalizedLogPotential_smooth_germ_laplacian`; used by FaltingsTalk M4b (`DiskRotationProof`) | **closed** (theorem with no hypotheses; its import closure carries the branch's documented publication holds on four chart modules) | `admissibleLogNorm`, `admissible_logNorm_weak_identity` (WeakGreenCurvature.lean): `dd^c Σ n_q g_q = D_σ − deg·μ_A/V` |
| Atlas transport for `A = c₁(h)/deg` — **closed in Phase 5** (`areaDensityToUnit`, `curvatureAreaDensity`); original row: (frame atlas of `L` → atlas of `O_X`) | `xSigmaAreaToLine` (RequestProject/Archimedean/XSigmaLineHolAtlas.lean) gives the direction `O → L`; `xSigmaLineTransition_coe` (both atlases restrict the same global charts); `densityRatioScalar` (FaltingsTalk/PoissonExistence.lean) | **partial** (the reverse direction is absent) | medium: define the `O`-chart weights by `|T'|² κ_L ∘ T` on a covering `L`-chart, then prove well-definedness from `curvatureDensity_transition` and smoothness locally |
| (Phase 5) divisor-sheaf additivity | proved: `divisorSheaf_add_iso` (DivisorSheafAdditivity.lean) | **closed** | — |
| `hvan` in Theorem 4.1 — **closed in Phase 5** by `restriction_kernel_iso` + `zhang_theorem_4_1_actual` (modulo `StacksSerreVanishingDivisor`); original row: (`H¹(X, L^n ⊗ M(−D)) = 0`) | CUBE-H4 `twistDownTensorIso` (RequestProject/DRR/Divisor/TwistTensorCore.lean): `ker(N → ι_*ι^*N) ≅ O(−D) ⊗ N`; `curve_HR_finite`; very ample Serre vanishing (below) | **partial** | large. What is missing is `O(−D) ⊗ O(E) ≅ RR.divisorSheaf (E − D)`. The branch's `RR.divisorSheaf` is a list-ordered tensor fold of prime powers and has no additivity isomorphism (`divisorSheaf (D + E) ≅ divisorSheaf D ⊗ divisorSheaf E`) |
| `StacksSerreVanishingDivisor` (all numerically positive `D`) | `arithmeticCurve_eventually_globallyGenerated_H1_vanishing` (RequestProject/DRR/Divisor/CurveSerreVanishing.lean): `H¹(X, L ⊗ O_X(n)) = 0`, `n ≫ 0`, for the very ample `O_X(1) = ι^*O(1)` | **partial** | `serreVanishing_curveAmpleTwist`, wired in for the hyperplane class. General `D` needs the Stacks chain (0B5Y/0D2N/01VK/0B5T) plus the divisor-sheaf additivity above |
| `StacksTopDegreeBaseChange`, `StacksSerreVanishingFibres`, `StacksFibreEulerConstant`, `StacksFibreBettiSemicontinuous`, `StacksFibreVanishingAboveDimension`, `StacksFibreCohomologyFinite`, `StacksFibreDegreeChi` | fibre cohomology finiteness over the residue field: `verticalFibre_cohomology_finite_over_residueField` (Faltings/Calculus/FibreResidueCohomologyFiniteCore.lean) and `originalVerticalComponent_cohomology_finite_over_baseResidueField` — for the branch's vertical fibre schemes, not Mathlib's `C.f.fiber s` | **partial** (finiteness only, on a different fibre object); base change and Euler-characteristic constancy are **absent** | medium for `StacksFibreCohomologyFinite` (needs a comparison of the fibre objects); the others stay Stacks inputs |
| `StacksSerreVanishingDivisor` comparison `HR` ↔ Stacks `Hgroup` | — (in Stacks: 03FD) | absent in repo | stays as documented in STACKS_PORT.md |
| Theorem 1.5 data: `hρD` (Thm 3.2), `hh` (Thm 4.1), `hlD` (Thm 2.2 on `D`), `hσ` (decay of `‖s‖^{N−k}`), lattices `Γ_N` with sup norms | `FaltingsRRCorollaryLevel.lattice` / `frcFrame`, `frcONB` (rr/FaltingsRRCorollaryClosed.lean): `H⁰(X, O(nD))` as a lattice in `Π_w ℂ^{rk}` with `L²(μ_w)` orthonormal frames via GAGA (inputs `Γb`, `hdict`, `hreal`); Minkowski `actualRRMinkowski` (rr/FaltingsRREffective.lean); Theorem 2.2 on `Spec 𝓞_F` (Zhang, ArithmeticCurve.lean) | **partial** (`L²` lattices exist under the GAGA inputs; sup norms, the filtration by vanishing order and the decay bounds are absent; Minkowski's *second* theorem for `λ` is absent in both the repo and Mathlib) | large |
| Tensor powers `L^n ⊗ M` on `X_σ` with metrics — **analytic part closed in Phase 5** (`sup_le_L2_unconditional`: frames `e_i^n ⊗ m_i`, uniform constants derived); sheaf-level metrized tensor powers still absent; original row: | `sheafTensor` and line-coordinate tensor frames (RequestProject/RelativeCanonical/SheafTensor.lean, TensorLocalFramesCore.lean); `ComplexFibreChartTensor.lean`; no tensor of `ComplexFibreSmoothLineCoefficientMetric` | **partial** | medium/large. Phase 3/4 bypass this: `sup_le_L2_frameAtlas` only needs local data `nφ + ψ` |
| `H⁰(X, O(ND + E))` with sup norms, conjugation-invariant | as for the Theorem 1.5 data (`L²` frames via GAGA); real structure `FaltingsGagaRealGram` is a named input on the branch | **partial** | large |
| Restriction to horizontal divisors | `insertionSequence_shortExact`, `curveInsertionSheafSequence_shortExact`, `kernelCohomologyLinearSequence_exact`, `curve_restrict_H0_finite`, `curveInsertionQuotientH0_finite`; metrized restriction `actualRRMetrizedHorizontalRestriction` (rr/FaltingsRRActualRestrictionGreenFrame.lean) | **partial** (algebraic sequence and finiteness exist; the link to `RR.divisorSheaf` is the same missing additivity as `hvan`) | large |
| Theorem 3.2 (restriction to finite point sets, loss `e^{nε}`) | — | absent | large (needs an `L²` extension estimate; Tian/Hörmander-type) |
| Theorem 6.3 instance | needs sup-norm small sections | absent (blocked by Theorem 1.5 data) | — |
| Faltings's inputs `Γb` (GAGA), `FaltingsGagaSectionDictionary`, `FaltingsGagaRealGram`, `hlowSys` / Jacobi–Abel (`XSigmaJacobiRepresentationDiv`, `XSigmaAbelPrincipal`, `XSigmaPrincipalPairGenerated`) | still named Props on every ref (zhang/phase1 is the most advanced) | absent | — |
| H05, H06, H07 (`FaltingsHodgeH05`, `FaltingsHodgeThetaIsometry`, `FaltingsHodgeNeronTate`) | named Props on every ref | absent | — |
| `MaximalEmbeddedDiskExists` (Faltings talk M4) | named Prop | absent | not used by Zhang |

## Phase 5 status of the remaining items (2026-11-17)

- **Divisor-sheaf additivity**: closed. `divisorSheaf_add_iso`, `divisorSheaf_neg_prime_iso`,
  `restriction_kernel_iso`, `zhang_theorem_4_1_actual` (`hvan` discharged, modulo
  `StacksSerreVanishingDivisor`).
- **`StacksSerreVanishingDivisor` for general `D`**: the twist multiplication on the surface is now
  proved (`curveAmpleTwistMulIso`), and so is `H¹` vanishing for every `D` with `O(mD) ≅ O_X(1)`
  (`h1_vanishing_of_hyperplane_multiple`, no Stacks input). Still missing: a divisor `H` with
  `RR.divisorSheaf H ≅ O_X(1)` (a hyperplane section as a Weil divisor), and the ampleness step
  "numerically positive ⇒ some multiple is a hyperplane class". The old note follows: The branch
  has `O_X(m) ⊗ O_X(n) ≅ O_X(m+n)` only on `ℙ¹` (`P1SerreTargetComparison.lean`), and there is no
  identification of `O_X(1) = ι^*O(1)` with a divisor sheaf `RR.divisorSheaf H`. With both, the
  reduction "`mD ~ H + effective`" would follow from `serreVanishing_curveAmpleTwist` and additivity.
- **Atlas transport of `A = c₁(h)/deg`**: closed (`curvatureAreaDensity`). For Theorem 2.1 with a
  given `h`, two things remain:
  - the Gauss–Bonnet normalization `∫ c₁(h) = deg`, needed for `μ_A(X_w) = 1`;
  - the removable-singularity statement that `log ‖1_D‖_h + Σ n_q g_A(·, q)` is smooth across `D`.
- **Tensor powers / sup bound**: the analytic bound is closed (`sup_le_L2_unconditional`). Metrized
  sheaf-level tensor powers are not constructed; sections are given by frame coefficients.
- **Theorem 1.5 data**: partial. The `λ` form of Theorem 2.2 on `Spec 𝓞_K` is now **proved**
  (`lam_sectionLattice_le`, ArithmeticCurveLambda.lean), so the decay behind `hlD` holds for
  metrized lines on arithmetic curves. Identifying the graded pieces `H⁰(D, L^k|_D)` with such lines
  (for a horizontal section `D`) is not wired. The rest is still open:
  - The decay `hlD` needs the λ form of Theorem 2.2 on `Spec 𝓞_F`, i.e. small *independent*
    families rather than one small section. The planned route: the quantitative Minkowski step of
    `exists_isStrictlyEffective_of_deg_pos` with box `e^{−n s_v − cn}`, multiplied by an integral
    basis `ω_j` of `𝓞_F` (`latticeBasis`). This is not written.
  - The sup-norm lattices `H⁰(X, O(ND + E))` in `Π_σ H⁰(X_σ)` need the GAGA frames (`frcFrame`,
    `frcONB`, under `Γb`, `hdict`, `hreal`), plus `sup_le_L2_unconditional` to compare with `L²`.
    Not wired.
  - The filtration by vanishing order and the decay `hσ`: absent.
- **Theorem 3.2, Theorem 6.3 instance**: absent; they depend on the Theorem 1.5 data.
- **Fibre comparison** (branch vertical fibre schemes vs Mathlib `C.f.fiber s`): not attempted.

## Continuation (2026-11-17): additions and what remains

Proved since the Phase 5 status above:
- `lam_sectionLattice_le` — Theorem 2.2 in λ form (ArithmeticCurveLambda.lean).
- `curveAmpleTwistMulIso`, `h1_vanishing_of_hyperplane_multiple` (HyperplaneSerre.lean).
- `zhang_rank_growth` (RankGrowth.lean).

Remaining, with exactly what is missing:
- **A divisor `H` with `RR.divisorSheaf H ≅ O_X(1)`.** This needs a hyperplane section as a
  Cartier divisor, and its decomposition into the branch's primes with multiplicities. No
  section-to-divisor map `div(s)` for global sections of `O_X(1)` exists on the branch.
- **Gauss–Bonnet `∫ c₁(h) = deg L`.** Absent. On the branch, Stokes/degree results exist only for
  `ω` (`omegaResidue_curvature`, FaltingsTalk M2) and for principal divisors (M5b). Two routes:
  - compare `c₁(h)` with `c₁(h_A) = deg·μ_A/V` (`admissible_logNorm_weak_identity` with the test
    function `1`), which needs the same removable-singularity statement as below;
  - prove the residue theorem for `∂̄ log w_i` on the frame atlas.
- **Removable singularity of `log ‖1_D‖_h + Σ n_q g_A(·, q)`.**
  - Mathlib has removable singularities only for holomorphic functions
    (`Complex.differentiableOn_update_limUnder_of_bddAbove`).
  - The repo's Weyl lemma (`RequestProject/Analysis/PlanarElliptic/Weyl.lean`) gives smoothness of
    weakly harmonic functions. Combined with the weak identity it would give smoothness once the
    difference is known to be locally integrable and weakly harmonic near `q`. That last fact
    needs the local form `g_A(·, q) = −log|z| + smooth`, which is on the branch
    (`complexFibreLogRegularPart`), plus the chart form of the frame coefficient of `1_D`.
  - Estimated effort: several hundred lines. Not done.
- **Theorem 1.5 lattices.** Not built:
  - sup-norm `H⁰(X, O(ND+E))` from `FaltingsRRCorollaryLevel.lattice` / `frcONB` (under `Γb`,
    `hdict`, `hreal`) and `sup_le_L2_unconditional`;
  - the filtration by vanishing order along a section, and its comparison maps;
  - the decay bound `hσ`;
  - identifying the graded pieces with metrized lines on horizontal sections, to feed
    `lam_sectionLattice_le` into `hlD`.
- **Theorem 3.2 and the Theorem 6.3 instance.** Depend on the Theorem 1.5 lattices. Theorem 3.2
  also needs an `L²` extension estimate.
- **Fibre comparison for `StacksFibreCohomologyFinite`.** Not attempted.

## Final status of the coordinator's list (2026-11-17)

1. **Removable singularity of `log ‖1_D‖_h + Σ n_q g_A(·, q)`.**
   - Proved: the local analytic core, `log_norm_add_order_smooth` (RemovableLog.lean). For an
     analytic `f` with a zero of order `n` at `c`, a smooth weight `w > 0` and a smooth `R`,
     `log|f| + ½ log w − n log|z − c| + R` is smooth at `c`. Wired to the branch, the Green
     function provides `R` and the `−log|z − c|`:
     - `complexFibreGlobalCutoffNegLog_apply` and `chartCutoffNegLogPotential`, which equals
       `−chartLogNormAt` near the pole by `chartLogCutoff_eventuallyEq_one`;
     - `complexFibreNormalizedLogPotential = cutoff + complexFibreLogRegularPart`, the latter a
       smooth scalar.
   - **Missing input (blocked):** the frame coefficient of the canonical section `1_D` of
     `RR.divisorSheaf D`, read through `complexFibreAlgebraicLineCoefficients` in a frame chart at a
     point `c` of `D_σ`, is analytic with `analyticOrderAt = n_c`, the multiplicity of `c` in the
     analytic divisor `actualRRDivisorAtPlace`. The branch's M5ce files
     (`m5ce_listCoordinate`, `m5ce_log_listCoef`) compute `log ‖T‖` only for the Green metric. The
     coefficient-order statement for an arbitrary frame is not on the branch. It also needs
     relating the frame chart of `O(D)` to the unit chart of `O` at `c`, through the holomorphic
     transition (`mixTransition_analytic`).
2. **Gauss–Bonnet `∫ c₁(h) = deg L`.** Blocked on item 1. Available:
   - `∫ LF f dμ = 0` for smooth `f` (`complexFibreSmoothScalarLaplacian_integral_zero`);
   - the weak identity for `h_A` (`admissible_logNorm_weak_identity`).
   Also missing: a definition of `∫_X c₁(h)` for `curvatureDensity` (a chart 2-form glued with
   the partition of unity), and its comparison `c₁(h) = c₁(h_A) + dd^c f` once `f` (item 1) is
   smooth. Theorem 2.1 for a given `h` therefore still needs items 1–2.
3. **A divisor `H` with `RR.divisorSheaf H ≅ O_X(1)`.** Blocked. Missing:
   - the divisor of a global section of `O_X(1)` as an element of `RR.Prime C →₀ ℤ` (orders along
     the primes), together with an isomorphism `O(div s) ≅ O_X(1)`;
   - CUBE-H4 relates ideal sheaves of closed immersions to kernels, but no `div(s)` for sections
     of line bundles exists. M5b proves the principal case `O(div f) ≅ O` for rational
     functions (`arakelovPrincipalIsoGerm_holds`); the analogue for sections of `O_X(1)` is the
     missing input.
   Proved meanwhile: `h1_vanishing_of_hyperplane_multiple` (any `D` with `O(mD) ≅ O_X(1)`).
   "Numerically positive ⇒ a multiple is very ample" stays covered by `StacksSerreVanishingDivisor`.
4. **Theorem 1.5 lattices.** Blocked. Proved pieces:
   - `lam_sectionLattice_le` (λ decay on arithmetic curves);
   - `zhang_rank_growth`;
   - `sup_le_L2_unconditional`;
   - `zhang_lemma_5_1`.
   Missing:
   - **(a)** `H⁰(X, O(ND+E))` as a ℤ-lattice in `Π_σ H⁰(X_σ)` with sup norms. The branch's
     `FaltingsRRCorollaryLevel.lattice` lives in `Π_w ℂ^{rk}` with `L²` coordinates from `frcONB`
     (under `Γb`, `hdict`, `hreal`). The map from the GAGA frames to pointwise section norms (frame
     coefficients) is not exposed.
   - **(b)** The filtration by vanishing order along `s ∈ H⁰(O(D))`, i.e. multiplication by
     `s : O((N−1)D) → O(ND)` on `H⁰` and its cokernel in `H⁰(div s, ·)`; and the restriction of
     `O(ND)` to a horizontal component as a `MetrizedFractionalLine` (needed to apply
     `lam_sectionLattice_le`).
   - **(c)** ℤ-rank: `rank_ℤ H⁰(X, O(nD)) = [K:ℚ]·h⁰(X_K, O(nD))`, i.e. `H⁰(X, ·) ⊗ K = H⁰(X_K, ·)`
     (flat base change).
   Without (a)–(c), `zhang_theorem_1_5` and `zhang_theorem_1_3` keep their abstract data.
5. **Theorem 3.2 and the Theorem 6.3 instance.** Blocked on item 4, plus an `L²` extension estimate
   (Hörmander/Tian-type), which is absent from the repo and Mathlib.
6. **Fibre comparison for `StacksFibreCohomologyFinite`.** Blocked. The branch's
   `verticalFibre_cohomology_finite_over_residueField` is for its own vertical fibre schemes; what
   is missing is an isomorphism of these with Mathlib's `C.f.fiber s` over `κ(s)`, compatible with
   pullback of modules and with `HR` over `κ(s)`.
