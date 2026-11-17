# Zhang branch: *Positive line bundles on arithmetic surfaces*

Source: Shouwu Zhang, *Positive line bundles on arithmetic surfaces*,
Ann. of Math. **136** (1992), 569–587.

Lean sources live in `RequestProject/Zhang/` and are collected by
`RequestProject/Zhang.lean`. They reuse:

* `RequestProject/Faltings/IntersectionMatrix.lean`,
  `IntersectionMatrixRadical.lean` (Faltings branch, on main):
  component intersection matrices of fibres, Zariski's lemma, the
  connectivity predicate `MatrixReachable`;
* `RequestProject/Faltings/Calculus/ArakelovFractionalLineDegree.lean`
  (Faltings branch, on main): actual hermitian line bundles on
  `Spec O_K` (`MetrizedFractionalLine`) and their Arakelov degree;
* Mathlib: heights (`Height.logHeight₁`), Minkowski's convex body theorem
  for fractional ideals, finite-dimensional normed spaces and quotients.

The Theorem 2.2 notions (`pow`, `sectionNorm`, `IsStrictlyEffective`) are
declared in the namespace `ArithCoh.Faltings.Calculus.MetrizedFractionalLine`
so that dot notation works on the Faltings structure; all other Zhang
declarations live in `ArithCoh.Zhang`.

Phase 1 (branch `zhang/phase1`, on top of the Deligne branch
`codex/mumford-branch`, 2026-11-16) adds the `ℤ`-module adapter for the
Faltings pairing, Kronecker's theorem, smooth metrics and Theorem 7.1 for
smooth metrics, and the Stacks inputs (`StacksInputs.lean`,
[STACKS_PORT.md](STACKS_PORT.md)); see `verification/zhang-phase1-20261116/`.

Nothing here adds axioms or `sorry`. Verified 2026-10-28 with Lean 4.28.0 /
Mathlib v4.28.0: `lake build RequestProject.Zhang` succeeds and every main
theorem depends only on `propext`, `Classical.choice`, `Quot.sound`
(`verification/zhang-20261028/`). Statements whose proofs need inputs
that are not formalized (Faltings–Gillet–Soulé, Tian, Faltings–Hriljac,
Ihara–Serre–Tate, Riemann–Roch on fibres, the geometry of arithmetic
surfaces) take those inputs as explicit hypotheses named after the result
of the paper they come from. Such a theorem is a checked *deduction*, not a
proof of the input.

## Paper map

| Paper | Lean | Status |
|---|---|---|
| Def. 1.1, degree on an arithmetic curve | `Zhang/ArithmeticCurve.lean`: `sectionNorm`, `IsStrictlyEffective`, `deg_eq_of_section` | proved for actual `Spec O_K` lines |
| Thm 1.5 (small bases of `H⁰(X, L^N)`) | `Theorem15.lean`: `zhang_theorem_1_5_lambda` (`λ(Γ_N) ≤ e^{−εN}`), `zhang_theorem_1_5` (basis of norm `< 1`), with `lam_le_of_smul_mem` (index ⇒ `λ`), `exists_small_basis_of_lam`, `eventually_lam_le_exp` | **checked deduction** from Lemma 5.1 (proved) and the §5 inputs as hypotheses: Thm 3.2 (`hρD : Subexponential ρD`), Thm 4.1 (`hh : Subexponential h`, index `m ≤ h`), Thm 2.2 on `D` (`hlD`), decay `‖s‖^{N−k}` (`hσ`), rank growth |
| Thm 1.3 from 1.5 (arithmetic Nakai–Moishezon) | `Theorem13.lean`: `CohomologicallyAmpleDivisor` (Stacks 0B5U (2) as the ampleness notion), `cohomologicallyAmple_of_numericallyPositive`, `zhang_theorem_1_3` (ample, `H¹(X, L^n ⊗ M) = 0` via the fibres, small bases) | **checked deduction** from the Stacks inputs and the Thm 1.5 hypotheses; normalization/`D'_red`/base points and the construction of `H⁰(X, L^N)` with sup norms not formalized |
| Proof 1.5 ⇒ 1.3, `H¹ = 0` step | `NakaiReduction.lean`: `subsingleton_of_prime_smul_surjective` | **proved** (algebraic step) |
| Lemma 1.6, (2) ⇒ (1) | `Theorem15Estimate.lean`: `lemma_1_6_two_imp_one` | analytic step proved; `μ ≤ rank·λ` is supplied by Lemma 1.7 |
| Lemma 1.7 | `BoundedBasis.lean`: `zhang_lemma_1_7` (+ `exists_index_of_finrank`, `exists_box_basis`) | **proved** |
| `λ(Γ) ≤ μ(Γ) ≤ rank Γ · λ(Γ)` | `BoundedBasis.lean`: `exists_basis_norm_le`; `FiltrationLemma.lean`: `exists_basis_norm_le_lam` | **proved** (the nontrivial half, for Zhang's `λ`) |
| Thm 2.1 (Faltings, Gillet–Soulé) | hypothesis `h21` | input |
| Thm 2.2 ("only if") | `ArithmeticCurve.lean`: `deg_pos_of_pow_isStrictlyEffective` | **proved** |
| Thm 2.2 ("if", Minkowski step) | `ArithmeticCurve.lean`: `exists_isStrictlyEffective_of_deg_pos` | **proved**; spanning a full-rank sublattice not formalized |
| Lemma 2.3 (RR on arithmetic curves) | `deg_eq_of_section`, `deg_pow` | degree identities proved; volume form not formalized |
| Thm 3.1 (Tian), Thm 3.2 | Thm 3.2 enters `zhang_theorem_1_5` as `hρD : Subexponential ρD` | input |
| Curvature form `c₁(L, h)` of a smooth line metric; `A = c₁(h)/deg` | `Curvature.lean`: `curvatureDensity` (`−(4π)⁻¹Δ log w_i`), `curvatureDensity_smooth`, `curvatureDensity_transition` (frame independence: `κ_i = |T'|² κ_j∘T`), `areaDensityOfCurvature` (a `ComplexFibreSmoothAreaDensity` on the frame atlas of `L`) | **proved**; transport to the atlas of `O_X` and the weak Green equation not done |
| Sup norm vs `L²` on a finite atlas, sections of `L^n ⊗ M` | `SupNormGlobal.lean`: `norm_sq_le_ball_average'` (holomorphy on a disc only), `weighted_sup_le_L2_general`, `weighted_sup_le_L2_power`, `sup_le_L2_atlas` (`N(x) ≤ C n² ∫ N dμ`) | **proved** with the chart/area comparison `hcomp` as hypothesis |
| Thm 4.1 | `Theorem41.lean`: `connectingImageOrder`, `ZhangTheorem41`, `connectingImageOrder_eq_one`, `zhang_theorem_4_1_of_eventual_vanishing` | statement; **proved** when `H¹(X, L^n ⊗ M(−D)) = 0` for `n ≫ 0` (hypothesis `hvan`); semipositive case not formalized |
| Sup norm vs `L²`, polynomial in `n` (local, in a chart) | `SupNormL2.lean`: `norm_sq_le_ball_average` (sub-mean value of `|f|²`), `weighted_sup_le_L2` (`|f(x)|²e^{−nφ(x)} ≤ (n²/π) e^{L} ∫_{B(x,1/n)} |f|² e^{−nφ}`) | **proved**; globalization to `X_σ` (tensor powers of metrized complex-fibre lines, chart covering) not formalized |
| Thm 4.1, Lemma 4.2 | hypotheses of `combine_subexponential` | input |
| Lemma 4.3 | `FibreTwist.lean`: `exists_positive_twist` | **proved** (numerical form, one connected fibre) |
| Lemma 5.1 (induced-norm case) | `FiltrationLemma.lean`: `lam_le_lam_quotient_add` | **proved** |
| Lemma 5.1 (general filtration, comparison constants `ρ`) | `Lemma51General.lean`: `zhang_lemma_5_1` (`λ(Γ_N) ≤ Σ_k rank(gr_k) ρ_k λ'(gr_k)`), `zhang_lemma_5_1_general`, `lamQ_step`, `lam_le_mul_lam_map`, `lam_map_isometry`, `quotientQuotient_norm` | **proved** |
| Lemma 4.3 on the actual fibres | `FibreTwistActual.lean`: `fibreDegreeMatrix_isFibreMatrix` (native degrees form a `FibreMatrix`), `nativeDegree_twist`, `zhang_lemma_4_3_actual` | **proved**, given the branch's `FaltingsHodgeFullFibreInput` and `FaltingsHodgeFibreConnected` |
| `H¹(X, L^n ⊗ M) = 0` from the fibres (1.5 ⇒ 1.3) | `StacksFibreInputs.lean`: `subsingleton_of_le_prime_smul` (Nakayama over `𝓞_K`), `h1_vanishing_of_fibres`, `h1_vanishing_of_fibrewise_positive` | **proved** from Stacks inputs |
| §5, completion of Thm 1.5 | `Theorem15Estimate.lean`: `combine_subexponential`, `filtration_sum_le`, `eventually_lambda_lt_one` | estimates proved from (a),(b),(c), Lemma 5.1, RR |
| §6, `d_∞` semipositive distance | `Heights.lean`: `dInf_nonneg`, `dInf_comm`, `dInf_triangle`, `dInf_eq_zero_of_torsion`, `dInf_mul_right` | **proved** |
| §6, Kronecker: `d_∞(x, y) = 0 ⇔ x y⁻¹` torsion (number field) | `Heights.lean`: `exists_pow_eq_one_of_logHeight₁_eq_zero`, `torsion_of_dInf_eq_zero`, `dInf_eq_zero_iff_torsion` | **proved** (via Mathlib's `NumberField.Embeddings.pow_eq_one_of_norm_le_one`) |
| Thm 6.2 from 6.3 + 6.5 | `IntersectionDeductions.lean`: `finite_small_points_of_selfIntersection_pos` | deduction proved |
| Thm 6.3 | `IntersectionDeductions.lean`: `zhang_successive_minima`, `essentialMinimum`, `absoluteMinimum` | deduction proved from the §8 section inputs |
| Thm 6.5 | `sum_square_nonneg`, `pairwise_zero_of_sum_square_zero`, `sq_sub_eq_zero_of_sum_square_zero`, `sum_square_pos_of_torsion` | algebraic core proved; Thm 7.1/9.1 inputs |
| Thm 7.1 (Faltings–Hriljac), sign and equality | `faltingsHriljac_nonpos`, `faltingsHriljac_eq_zero_iff` | proved from the decomposition, reusing Faltings's fibre matrices |
| §8, `L'·L' ≥ 0` | `selfIntersection_nonneg_of_twists` (real bilinear form), numerical core `quadratic_twist_nonneg` | **proved** from the Thm 2.1 consequence |
| §8 for a `ℤ`-module pairing (`AdditiveIntersection`, the Faltings divisor group) | `AdditiveDeductions.lean`: `additive_selfIntersection_nonneg_of_twists`, `nonneg_pair_of_effective_multiple`, `additive_selfIntersection_nonneg_of_effectivity`; nefness `ArakelovNef`, `arakelovNef_of_generators` | **proved** from an effectivity input of the shape of Faltings's Corollary |
| Thm 6.5 core, integer degrees | `additive_sq_sub_eq_zero_of_sum_square_zero`, `additive_sum_square_pos_of_torsion` | **proved** |
| Smooth metrics = admissible metric · `e^{-f}` | `SmoothMetrics.lean`: `SmoothArakelovDivisor`, `SmoothFibreCalculus`, `smoothPairing` (symmetric, biadditive), `smoothPairing_admissible`, `smoothPairing_const_eq_fibre` | **proved** (algebra; analytic instance below) |
| Thm 7.1 for smooth metrics | `smooth_selfIntersection_le`, `smooth_hodge_index`, `smooth_hodge_index_eq_zero_iff` | **proved** from Faltings's Hodge index (`D² ≤ 0` for `deg D = 0`) as hypothesis |
| Smooth twists on the actual fibres `X_w(ℂ)` | `SmoothMetricsFibre.lean`: `smoothFibreCalculus` (average against `μ_A`, Dirichlet energy `Re ⟪∂̄f, ∂̄g⟫`), `smoothFibreEnergy_eq_laplacian` (Green's identity), `smoothFibreEnergy_self_eq_zero_iff` (zero energy ⇔ constant), `smoothFibre_laplacian_eq_zero_imp_const` | **proved** (premise `μ_w(X_w) ≠ 0`) |
| Thm 2.1 route: `A := c₁(h)/deg`, `h` is `A`-Green up to constants | `Theorem21.lean`: `twistCurvature`, `curvature_admissible_iff`, `smoothPairing_eq_fibre_of_energy_zero`, `zhang_theorem_2_1_jensen_of_effectivity` | **proved** deduction; `twistCurvature = ∫ φ c₁(h)` is the weak Green equation (publication hold), the density `A` from `c₁(h)` is not constructed |
| Thm 9.1 (Ihara–Serre–Tate) | hypothesis `hT` | input |

## Instances on the Deligne branch's Faltings pairing (`FaltingsInstances.lean`)

| Statement | Lean | Inputs |
|---|---|---|
| Faltings's Corollary in Zhang's shape (`D² > 0`, `deg D > 0` ⇒ `nD + div̂ f` positive, `n > 0`), any density `A` | `faltings_effectivity` | those of `faltingsRRCorollary_closed_of_lowerBound`: `Γb` (GAGA), `FaltingsGagaSectionDictionary`, `FaltingsGagaRealGram`, `μ_w(X_w) = 1`, genus `> 0`, Theorem-2 lower bound `hlowSys` |
| Principal divisors orthogonal to everything | `zhangPairing_principal` | none (branch's unconditional M5b) |
| Fibre rule `D·Σc_wF_w = deg D Σ ε_w c_w` | `zhangPairing_fibre` | none |
| §8, `L'·L' ≥ 0` on `actualRRIntersection` (Jensen-form effectivity suffices since `L'` is admissible) | `faltings_selfIntersection_nonneg` | as `faltings_effectivity`; `L'` nef on primes, `deg L' ≥ 0`, `M² > 0`, `deg M > 0`, `L'·M ≥ 0` |
| Thm 2.1, Jensen form, smooth metric of curvature `deg · μ_A` | `zhang_theorem_2_1_jensen` | as `faltings_effectivity`; not formalized: building `A = c₁(h)/deg` from a curved metric, weak Green equation (publication hold) |
| Thm 7.1 for smooth metrics on `faltingsModuliPairing` | `faltings_smooth_hodge_index`, `faltings_smooth_hodge_index_eq_zero_iff`, `faltings_hriljac_smooth` (`(D,f)² = −2[K:ℚ]ĥ(D) − κΣε_wE_w(f_w,f_w)`; `= 0` iff `D` torsion and all `f_w` constant) | `T`, H05, H06, H07 (as `faltingsHodge_index_nonpos_closed`, `faltingsHodge_theorem4c`); `μ_w(X_w) ≠ 0` |
| Thm 6.3 | not instantiated | needs sup-norm small sections; Faltings's Corollary gives only the Jensen form, and the `L²`→sup comparison is not on the branch |

## Reuse (Phase 4, see [REUSE_AUDIT.md](REUSE_AUDIT.md))

| Item | Lean | Status |
|---|---|---|
| Finiteness of `Hᵠ(X, O(E))` over `𝓞_K` | `stacksProperCohomologyFinite_holds` (from the branch's `curve_HR_finite`) | **proved**; `hFin` removed from `h1_vanishing_of_fibres`, `h1_vanishing_of_fibrewise_positive`, `zhang_theorem_1_3`, `zhang_h1_vanishing_of_stacks` |
| Serre vanishing for the very ample twist | `serreVanishing_curveAmpleTwist` (from `arithmeticCurve_eventually_globallyGenerated_H1_vanishing`) | **proved** (special case of `StacksSerreVanishingDivisor`) |
| Chart comparison `hcomp` | `exists_pos_le_weight`, `chart_ball_integral_le_global`, `sup_le_L2_frameAtlas` (SupNormFibre.lean, from `complexFibreGlobalAreaMeasure_closedDisk_integral`) | **proved** |
| Weak Green equation, curvature of admissible metrics | `admissibleLogNorm`, `admissible_logNorm_weak_identity` (WeakGreenCurvature.lean, from `complexFibreNormalizedLogPotential_faltings_weak_identity`) | **proved** |

## Phase 5

| Item | Lean | Status |
|---|---|---|
| `O(D + E) ≅ O(D) ⊗ O(E)` for `RR.divisorSheaf`; class independent of list order; `O(−P)` = ideal sheaf | `DivisorSheafAdditivity.lean`: `LineClass` (commutative monoid of line-bundle classes), `primeUnit`, `lineClass_divisorSheaf`, `divisorSheaf_add_iso`, `divisorSheaf_neg_prime_iso`, `divisorSheaf_sub_prime_iso`, `HR_subsingleton_of_iso` | **proved** |
| Restriction to a prime divisor: `ker(O(E) → O(E)|_P) ≅ O(E − P)` | `Theorem41Actual.lean`: `primeRestriction`, `restriction_kernel_iso` (CUBE-H4 `twistDownIdealTensorIso` + additivity) | **proved** |
| `A = c₁(h)/deg` on the atlas of `O_X` | `AreaDensityTransport.lean` (generic transport between holomorphic atlases: `transportFormula_indep`, `transportWeight_pos/_transition/_smooth`), `AreaDensityTransportFibre.lean`: `areaDensityToUnit`, `areaDensityToUnit_weight`, `curvatureAreaDensity` | **proved**; Gauss–Bonnet normalization and the removable-singularity identification of `h` with `e^{-f}h_A` remain |
| Sup norm vs `L²` on `X_σ`, unconditional | `SupNormUnconditional.lean`: `exists_margin_lipschitz`, `sup_le_L2_unconditional` (`N(x) ≤ C n² ∫ N dμ_A`, `C, n₀` depending only on `P, A, h, ψ`) | **proved**; sections of `L^n ⊗ M` given by their frame coefficients (sheaf tensor powers with metric not constructed) |
| Thm 2.2, `λ` form (source of `hlD`) | `ArithmeticCurveLambda.lean`: `exists_small_section_exp` (sections of norm `< e^{−cn}`), `sectionLattice`, `placeScale`, `lam_sectionLattice_le` (`λ(Γ(L̄^n)) ≤ B e^{−cn}`) | **proved** (weak Minkowski II: small section × integral basis) |
| `O_X(m) ⊗ O_X(n) ≅ O_X(m+n)` on the surface; `H¹` Serre vanishing for `D` with `O(mD) ≅ O_X(1)` | `HyperplaneSerre.lean`: `curveAmpleTwistMulIso`, `divisorSheaf_nsmul_iso_twist`, `h1_vanishing_of_hyperplane_multiple` | **proved** (no Stacks input) |
| Rank growth `h⁰(X_K, O(nD)) ≤ an + b` | `RankGrowth.lean`: `zhang_rank_growth` (from `frrR08_rank_eventually_of_facts`; input closed by `frrZetaFacts_closed`) | **proved** |
| Removable singularity, local form | `RemovableLog.lean`: `contDiffAt_log_norm_of_ne_zero`, `log_norm_sub_order_eventually`, `log_norm_add_order_smooth` | **proved**; global assembly blocked (see REUSE_AUDIT) |
| Thm 4.1 on the surface (`hvan` discharged) | `zhang_theorem_4_1_actual`: `h_n = 1` for `n ≫ 0`, subexponential | **proved** from `StacksSerreVanishingDivisor` |

## Stacks inputs (`StacksInputs.lean`, see [STACKS_PORT.md](STACKS_PORT.md))

| Input | Stacks (commit `c496df0d9`) | Used by |
|---|---|---|
| `StacksSerreVanishingDivisor` (for `NumericallyPositiveDivisor` `D`: `Hᵠ(X, O(nD+E)) = 0`, `q > 0`, `n ≫ 0`) | 0B5T(4) `exists_isZero_Hgroup_tensorPowTwist`; 0B5Y; 0D2N; 01VK/01VH; 0AYR, 0BS0/0BS1; 03FD | `zhang_h1_vanishing_of_stacks` (`H¹ = 0` step of 1.5 ⇒ 1.3) |
| `StacksProperCohomologyFinite` (`Hᵠ(X, O(E))` finite over `𝓞_K`) — **discharged** by `stacksProperCohomologyFinite_holds` | 0B5T(3) `moduleFinite_cohomology`, 02O6 `moduleFinite_cohomology_of_isProper` | same; `h1_vanishing_of_fibres` |
| `StacksFibreVanishingAboveDimension` (`Hᵠ(X_s, ·) = 0`, `q > 1`) | 02UZ `isZero_cohomologyOverField_of_topologicalKrullDim_le` | `fibreChi` |
| `StacksFibreCohomologyFinite` | 02O6 over `κ(s)` | fibre Betti numbers |
| `StacksFibreEulerConstant` (χ of fibres constant) | 0BDJ `isLocallyConstant_chiDerivedFibre`, 0B91 | `fibreChi_eq_generic` |
| `StacksFibreBettiSemicontinuous` | 0BDN(2) `fibreBetti_baseChange_upperSemicontinuous_isLocallyConstructible` | — |
| `StacksTopDegreeBaseChange` (`H¹(X_s) = 0 ⇒ H¹(X) = 𝔭H¹(X)`) | 0EX3(c) (TopDegreeBaseChange/; Stacks proves it from two further hypotheses) | `h1_vanishing_of_fibres` |
| `StacksSerreVanishingFibres` (uniform `H¹(X_s, O(nD+E)_s) = 0`) | 0B5Y + 0D2N + 0B5T(4) + 0EX3 | `h1_vanishing_of_fibrewise_positive` |
| `StacksFibreDegreeChi` (`χ(O(D)_v) − χ(O_v) = Σ a_c deg_c O(D)`) | 0AYR `invertibleCurveDegree`, 0BS0/0BS1 | Theorem 4.1 bookkeeping |

## Not yet formalized

* Continuous semipositive metrics (only smooth twists of admissible metrics
  are formalized), the curvature form of a smooth metric (so `A = c₁(h)/deg`
  is not constructed), and the passage from geometric data to the remaining
  numerical inputs above (Theorem 6.3's sup-norm sections).
* Theorems 3.1/3.2 (Tian; Fubini–Study approximation) and 4.1.
