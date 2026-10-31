# Faltings–RR (FRR) rows produced on `codex/mumford-branch`

This file is shared by workers. Each worker edits only its own rows' sections. Row IDs and statements
come from FRR_ROADMAP_NOETHER.md on `claude/gifted-allen-66nogn`.

---

## A05 / X03: base change `O_K → O_{K'}` multiplies `(·,·)` and `χ` by `[K' : K]` (worker wF3)

Status: **partial**. The arithmetic-curve (rank-one), finite-module and local-length cores are proved.
The surface level is open.

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_FRR3A_basechange_cover.txt`, audit
`Verification/DeligneFRR3AAudit.lean`. Axioms: [propext, Classical.choice, Quot.sound].

Proved (namespace `ArithCoh.Deligne.FRR`):
* `RequestProject/Deligne/FRR/PlaceDegreeSums.lean`
  * `card_embeddings_extending ψ : #{φ : K' →+* ℂ | φ ∘ algebraMap = ψ} = finrank K K'`
  * `sum_mult_comap_eq v : Σ_{w : w.comap = v} mult w = finrank K K' * mult v`
  * `sum_ramificationIdx_mul_log_absNorm p : Σ_{P ∈ primesOverFinset p} e_P · log N P = finrank K K' · log N p`
  * `finrank_fractionRing_ringOfIntegers : finrank (FractionRing O_K) (FractionRing O_K') = finrank K K'`
    (with `FractionRing.liftAlgebra`). This is FRR's missing identification of `actualRRBaseChangeDegree`.
* `RequestProject/Deligne/FRR/ArakelovDivisorPullback.lean`
  * `ArakelovDivisor F`, `arakelovDegree F` (`Σ n_p log N p + Σ mult w · a_w`), `arakelovPullback K K'`
  * `arakelovDegree_pullback D : deg_{K'}(π^* D) = finrank K K' * deg_K D`
* `RequestProject/Deligne/FRR/ArakelovDivisorPushforward.lean`
  * `arakelovPushforward K K'`, `arakelovDegree_pushforward`, `arakelovPushforward_pullback : π_* π^* D = finrank • D`
* `RequestProject/Deligne/FRR/FiniteModuleBaseChange.lean`
  * `card_tensor_ringOfIntegers_eq_pow : Nat.card (O_K' ⊗[O_K] M) = Nat.card M ^ finrank K K'` (`M` finite)
  * `log_card_tensor_ringOfIntegers`. This covers the finite parts of `χ` (torsion `H¹`) and the local lengths
    `log #(O_X/(I+J))`.

Consumer shapes (adapter `docs/consumer_patches/FaltingsRRBaseChangeFinrank.lean`, uncompiled; the
degree step was checked on a same-body mock):
* `ArithCoh.Faltings.RR.actualRRBaseChangeDegree_eq_finrank` (by `unfold; exact finrank_fractionRing_ringOfIntegers`)
* `ArithCoh.Faltings.RR.actualRRHaarChi_baseChange_rankOne_finrank`: X03 in rank one with `finrank K K'`.

FRR's Props `ActualRRIntersectionBaseChange` and `ActualRRHaarChiBaseChange` (rr/FaltingsRRBaseChange.lean)
are **false as stated**. They quantify over arbitrary `pair`, `pair'` (resp. `chi`, `chi'`). The
counterexample is `K' = K`, `π = 𝟙`, `pb = id`, `pair = 1`, `pair' = 0`. They have no consumers, and
FRR must restate them at `actualRRIntersection` / `actualRRGreenHaarChi`.

OPEN:
* the regular model of `X ×_{O_K} O_{K'}` (Del);
* base change of the scheme-level lengths in `actualRRDistinctPrimeFiniteIntersection`, i.e. the
  identification of the length sum with `log #(O_X/(I+J))` before applying `log_card_tensor_ringOfIntegers`;
* base change of `μ_Ar`/Green data at infinity (M3);
* flat base change of the `H⁰` lattice and of its Haar covolume in higher rank.

FRR3B (receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_FRR3B_lengths_lines.txt`, audit
`Verification/DeligneFRR3BAudit.lean`; axioms [propext, Classical.choice, Quot.sound]), finite part of the pairing:
* `RequestProject/Deligne/FRR/LocalLengthCard.lean`
  * `localLength m N := ℓ_{R_m}(N_m)`, `localLength_eq_add`, `localLength_simple_self`/`_of_ne`, `localLength_ne_top`
  * **`log_card_eq_sum_localLength`**: `log #N = Σ_{m ∈ s} ℓ_{R_m}(N_m) · log #(R/m)` for a finite `N` of finite
    length, with `s ⊇ supp N`.
* `RequestProject/Deligne/FRR/LocalLengthStalk.lean`
  * **`length_quotient_map_eq_localLength`**: `ℓ_A(A/K A) = ℓ_{R_m}((R/K)_m)` for any `IsLocalization.AtPrime A m`.
    The stalk is such an `A` (`IsAffineOpen.isLocalization_stalk`), and `I_x ⊔ J_x = (I ⊔ J)A`.
* `RequestProject/Deligne/FRR/LocalLengthBaseChange.lean`
  * **`sum_localLength_baseChange`**: for `N' ≃ O_K' ⊗ N`, the local length sum over `R'` equals
    `[K':K]` times the one over `R`.
* `RequestProject/Deligne/FRR/FractionalLinePullback.lean`
  * `absNorm_extendedHomₐ : N(I O_K') = N(I)^{[K':K]}` (fractional ideals); `fractionalLine_pullback_degree`
  * Adapter `docs/consumer_patches/FaltingsMetrizedLinePullback.lean` (uncompiled; mock-checked) gives
    `ArithCoh.Faltings.Calculus.MetrizedFractionalLine.pullback` and `.pullback_arakelovDegree`
    (`deg π^*T = [K':K] deg T`). This is X03 / A05 in rank one, stated on FRR's own line type.

Remaining for the finite part of surface-level A05 (FRR side, uses private `actualRRPrimeIdealAt`):
* a single affine chart containing the meeting support, or a sum over charts;
* `surfacePointResidueCard C.X x = #(R/m_x)`;
* `R'/(I+J)R' ≃ O_K' ⊗ R/(I+J)` on the base-changed chart (`Algebra.TensorProduct.quotIdealMapEquivTensorQuot`).
Higher-rank X03 (FRR3C; receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_FRR3C_steinitz_torsion.txt`,
audit `Verification/DeligneFRR3CAudit.lean`; axioms [propext, Classical.choice, Quot.sound]):
* `RequestProject/Deligne/FRR/Steinitz.lean`
  * `projective_of_isTorsionFree`: finitely generated torsion-free over a Dedekind domain ⇒ projective
  * `equivKerProdOfProjective`: `M ≃ ker g × J` for a surjection onto a projective `J`
  * **`exists_equiv_pi_ideals`**: `M ≃ Π_{i : ι} J_i`, with `ι` finite and every `J_i ≠ ⊥` an ideal
    (weak Steinitz; the class-invariant form `R^{r−1} ⊕ I` is not done)
* `RequestProject/Deligne/FRR/TorsionBaseChange.lean`
  * **`card_torsion_tensor_ringOfIntegers`**: `#(O_K' ⊗ M)_tors = #(M_tors)^{[K':K]}` (`M` finitely generated)

OPEN (FRR side; HANDOFF): assembling surface-level higher-rank `χ` base change from FRR's
`actualRRHaarChi_additive` (rr/FaltingsRRHaarChi.lean). Steps:
1. For `J : Fin r → (FractionalIdeal)ˣ`, realize `Π J_i` in `Π_i mixedSpace K` by the product of
   `actualRRIdealRealization`. Prove `χ(Π J_i, ∏ c_i μ_K) = Σ χ(J_i, c_i μ_K)` by induction on `r`, using
   `actualRRHaarChi_additive` with `F = mixedSpace K`, `E = Π_{i<r} …` (`Fin.cons` / `piFinSuccAbove`).
2. Do the same over `K'` for `Π (J_i O_K')`, and apply `actualRRHaarChi_baseChange_rankOne_finrank` termwise.
3. For general `M`, transport along `exists_equiv_pi_ideals`, and add the torsion term with
   `card_torsion_tensor_ringOfIntegers`. This also needs (a) χ invariant under `M ≃ M₁` with the realization
   transported, and (b) `actualRRHaarChi` stated for `M` with torsion, i.e. the χ of `M_tors × M_free`.
   The "extended Haar measure" in a general realization `j` is not defined in FRR's χ. The statement must
   fix the realization (the product of ideal realizations) to have content.

## Z17: the covering setup of Theorem 9 (worker wF3)

Status: **partial**. The projection formula on horizontal divisors is proved in FRR's `hProjection` shape.
The geometric covering is open.

Proved (`RequestProject/Deligne/FRR/CoverProjection.lean`, same receipt):
* `cover_restriction_degree : R' = π^* R → deg R' = [k(E') : k(E)] · deg R`
* `cover_restriction_pushforward : R' = π^* R → π_* R' = [k(E') : k(E)] • R`
* `cover_hProjection : … → ∀ E, coverHeight (lift E) = (μ : ℝ) * baseHeight E.val`. This is exactly the
  premise `hProjection` of `theorem9b_fixedResidueDegree_of_divisor_lifts` and
  `arithmeticDivisorExceptionalSeries_le_cover` (FC/DivisorZetaCoverPushforward.lean).
* Arakelov-divisor pullback and pushforward on `Spec O_{k(E')} → Spec O_{k(E)}`: see A05 above.

Scaffolding that `cover_hProjection` takes as inputs (OPEN):
* `hbase`, `hcover`: `(L, E) = deg(L|_E)` as an Arakelov divisor on `Spec O_{k(E)}`. FRR's
  `actualRRFiniteWordRestrictionDegree_eq_intersection` is the analogue, but it is not yet expressed as
  an `ArakelovDivisor`.
* `hpull`: `(φ^*L)|_{E'} = π^*(L|_E)`, functoriality of restriction along `φ`.
* `hμ`: the residue degree, with `d' = μ d` already from `closed_point_residue_degree_tower`.

FRR3B, on FRR's own line type (same receipt as above):
* **`cover_hProjection_fractional`** (`FractionalLinePullback.lean`): `hProjection`, where `hbase`/`hcover` are FRR's
  `MetrizedFractionalLine.arakelovDegree` formula verbatim (they close by `rfl`), and `hpull` is split into
  `hpullL : latt' (lift E) = extendedHomₐ (latt E)` and `hpullS : scale' (lift E) w = scale E (w.comap)`. Both are
  `rfl` when `restr' (lift E) = (restr E).pullback` (adapter `FaltingsMetrizedLinePullback.lean`).
Still OPEN (FRR / Del): producing `L|_E` as a `MetrizedFractionalLine` from the surface, and
`(φ^*L)|_{E'} = (L|_E).pullback` for a covering φ. Both need φ on models.

Not ours: d9 `FaltingsCoverSetup` (FRR Z lane), and φ on regular semistable models (Del).

## H05: finite-type open part of relative Pic^{g−1} (worker wF3)

Not started. Waiting on the consumed Prop shape from FRR (rr/FaltingsHodgeIndex*.lean, not yet pushed).

## H12: Jac(K)_tors finite (worker wF3)

Not started. Waiting on the consumed Prop shape from FRR (rr/FaltingsHodgeIndex*.lean, not yet pushed).

---

## wF1 · E09 (Theorem 7(b), p.419), algebraic half

### E09 step (1): g₂³ − 27g₃² = (2π)¹²·Δ(τ) on ⟨1, τ⟩ — **PROVED** (milestone E09D, 2026-10-31)

- Consumer shape: `ArithCoh.Faltings.Elliptic.FaltingsEllipticDiscriminantIdentity`
  (`∀ τ : ℍ, (frrTauPeriodPair τ).g₂ ^ 3 - 27 * (frrTauPeriodPair τ).g₃ ^ 2 =
  (2 * π : ℂ) ^ 12 * faltingsEllipticDelta τ`), closed by `faltingsEllipticDiscriminantIdentity_proof`
  in `docs/consumer_patches/FaltingsEllipticDiscriminantIdentity.lean`. The adapter was compiled (exit 0,
  standard axioms) against byte-identical copies of ModularDelta's 6-file closure at gifted-allen
  `cbeddebc8909` (receipt, command 3).
- Our side (compiled): `RequestProject/Deligne/FRR/E09Lattice.lean`, `E09QLimit.lean`, `E09Cusp.lean`.
  - `frrTauPeriodPair τ : PeriodPair` (periods 1, τ); `frrTau_G_eq_E`: G_k = 2ζ(k)E_k;
    `frr_riemannZeta_six`; `frrTau_disc_eq_E`: g₂³ − 27g₃² = (64π¹²/27)(E₄³ − E₆²).
  - `frr_E4cube_sub_E6sq_div_q_tendsto`: (E₄³ − E₆²)/q → 1728; `frrTauDisc_div_q_tendsto`: → (2π)¹².
  - `frrDiscCusp : CuspForm Γ(1) 12`, `frrDiscCusp_apply`.
  - `frrTauDisc_eq_of_unique Δ' hΔ huniq τ`: for any weight-12 level-one cusp form Δ' with Δ'/q → 1 and
    `frrDiscCusp ∈ ℂ·Δ'`, frrTauDisc τ = (2π)¹²·Δ' τ. FRR feeds `faltingsEllipticDeltaCusp`,
    `faltingsEllipticDelta_tendsto_div_q`, `faltingsEllipticCuspForm_eq_smul_delta`.
- Receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_E09D_discriminant.txt`; audit
  `Verification/DeligneE09DAudit.lean`; axioms [propext, Classical.choice, Quot.sound].

### E09 step (2) (N02 at g = 1 via Tate curves; ord_v of the section = #nodes, N04) — local cusp part **PROVED** (E09T), node thickness **PROVED** (E09N); n-gon, π_*ω, gluing OPEN

Proved (receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_E09T_tate.txt`, audit
`Verification/DeligneE09TAudit.lean`, axioms [propext, Classical.choice, Quot.sound]), files
`RequestProject/Deligne/FRR/E09Tate.lean`, `E09Minimal.lean`, namespace `ArithCoh.Deligne.FRR`:
- `frrTateCurve : WeierstrassCurve ℤ⟦q⟧`, y² + xy = x³ + a₄x + a₆, with a₄ = −5Σσ₃(n)qⁿ (`frrTateA4`) and
  a₆ = −Σ_n Σ_{d∣n}(5d³+7d⁵)/12 qⁿ (`frrTateA6`; integrality `frrTate_twelve_dvd`, `frrTateA6_coeff_mul_twelve`).
- `frrTate_Δ_eq : ∃ u, constantCoeff u = 1 ∧ IsUnit u ∧ frrTateCurve.Δ = X * u`: the discriminant vanishes to
  order exactly 1 along the cusp. `frrTate_c₄_eq` (c₄ = 1 − 48a₄ = E₄(q)), `frrTate_c₄_isUnit`, `frrTate_c₆_eq`
  (c₆ = −E₆(q)).
- `frrTate_map_Δ_associated φ : Associated (frrTateCurve.map φ).Δ (φ X) ∧ IsUnit (frrTateCurve.map φ).c₄` for every
  ring map φ : ℤ⟦q⟧ →+* R (a Tate parameter q₀ = φ q).
- Over a DVR R with fraction field K, `frrTateSpecial R φ := (frrTateCurve.map φ).baseChange K`:
  `frr_isMinimal_of_c₄` (an integral equation with v-unit c₄ is Mathlib-`IsMinimal`), instance
  `frrTate_baseChange_isMinimal`, `frrTate_baseChange_valuation_Δ` (val Δ_min = val q₀),
  `frrTate_reduction` (q₀ ∈ 𝔪 ⇒ the reduction is `frrNodalCubic` y² + xy = x³),
  `frrTate_reduction_singular_iff` (its only singular point is (0,0); `frrNodalCubic_singular_iff` over any field),
  `frrTate_not_isGoodReduction`.

Still OPEN (no hypothesis is used in place of these; nothing above assumes them):
- (a') π_*ω free on the invariant differential ω₀ of a minimal Weierstrass model (the Hodge-line hypothesis
  `hℒ : ℒ = R ∙ ω₀` of `ArithCoh.Mumford.weierstrass_sectionOrd`).
- (b') node thickness: **PROVED** (milestone E09N, receipt
  `verification/universal_weierstrass/RECEIPT_2026-10-31_E09N_node_thickness.txt`, audit
  `Verification/DeligneE09NAudit.lean`, standard axioms), `RequestProject/Deligne/FRR/E09Node.lean`, `E09NodeTate.lean`.
  - `frrNode_jacobian_thickness`: over any `HenselianLocalRing R`, for `f = y² + xy − x³ − q₀A·x − q₀B`
    (`frrNodeF`, `B` a unit, `q₀ ∈ 𝔪`) and `J = (f, f_x, f_y)` (`frrNodeJac`; `frrNode_pderiv_x/y` identify
    `f_x, f_y` with `MvPolynomial.pderiv`): ∃ c ∈ (q₀) with `IsUnit (ev_c s)` (s = `frrNodeUnit c` = 1 − 12y − 12c),
    `∀ p ∈ ker ev_c, s·p ∈ J`, and `J.map ev_c = (q₀)` (ev_c = `frrNodePt c`, (x, y) ↦ (−2c, c)). So the local
    ring of R[x,y]/J at the node is R/(q₀). Hensel step `frrNode_hensel_root` (root of u² − u + 12a₄ near 1).
  - `frrNode_ord_eq_addVal`: over a DVR, `Ring.ord R x = ℓ_R(R/(x)) = addVal R x` (x ≠ 0).
  - `frrNode_tate_jacobian φ hq`: the same for `(frrTateCurve.map φ).a₄, a₆`, with `J.map ev_c = (Δ)`.
  - `frrNode_tate_thickness φ hq hq0`: over a Henselian DVR (complete DVRs are, by Mathlib's
    `IsAdicComplete.henselianRing`), `Module.length R (R ⧸ J.map ev_c) = addVal R Δ = addVal R (φ q)`;
    with `frrTate_baseChange_isMinimal` this is thickness = v(Δ_min) = v(q₀).
  Still OPEN in (b'): the n-gon. The minimal regular model's fibre has exactly n = v(q₀) singular points, i.e. FRR's
  `faltingsNoetherNodeCount C v = v(Δ_min)`. Needs a scheme model glued from charts R[x,y]/(xy − ϖ) (or blow-ups).
  Needs blow-ups (not available) or a direct model; also the existence of the Tate parameter (v(j) < 0 ⇒ the curve
  is a Tate curve over the completion, up to a quadratic twist in the non-split case).
- E09 chart rings (milestone E09C, receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_E09C_chart.txt`, audit
  `Verification/DeligneE09CAudit.lean`, standard axioms), `RequestProject/Deligne/FRR/E09Chart.lean`: `frrChartRel ϖ n = xy − ϖⁿ`,
  `frrChart ϖ n = R[x,y]/(xy − ϖⁿ)`; `frrChart_origin_eq_xy` ((ϖ, x, y) = (x, y) in R[x,y]/(xy − ϖ): two-generated origin ideal);
  `frrChartRel_mem_sq` (n ≥ 2 ⇒ xy − ϖⁿ ∈ (ϖ, x, y)², the node of thickness n is not regular); `frrChartBlowup ϖ n i hi hin`, the i-th
  resolution chart `R[x,y]/(xy − ϖⁿ) → R[u,v]/(uv − ϖ)`, x ↦ uⁱvⁱ⁻¹, y ↦ uⁿ⁻ⁱvⁿ⁻ⁱ⁺¹ (`frrChartBlowup_x/_y`).
- E09 node regularity (milestone E09K, receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_E09K_chart_regular.txt`, audit
  `Verification/DeligneE09KAudit.lean`, standard axioms), `RequestProject/Deligne/FRR/E09ChartNode.lean`, `E09ChartDim.lean`. For
  `R` a Noetherian domain and `ϖ` prime (a DVR uniformizer is one), no further hypotheses:
  `frrChart_x_mem_nonZeroDivisors` (x is a non-zero-divisor); `frrChartLine ϖ : R[x,y]/(xy − ϖ) → (R/ϖ)[Y]` (x ↦ 0, y ↦ Y),
  `frrChartPt`, `frrChartNode ϖ := ker frrChartPt` (the node (ϖ, x, y)), `frrChartNode_eq` (= (x, y)), `frrChartNode_isPrime`;
  `frrChartNode_two_le_height` (chain 𝔭₀ ⊊ ker frrChartLine ⊊ node, 𝔭₀ minimal, missing x); `frrChartNode_primeHeight` (= 2, Krull's
  height theorem); with `frrChartLoc ϖ hϖ := Localization.AtPrime (frrChartNode ϖ)`: `frrChartLoc_ringKrullDim` (= 2),
  `frrChartLoc_spanFinrank` (= 2), `frrChartLoc_regular : ((maximalIdeal _).spanFinrank : WithBot ℕ∞) = ringKrullDim _` (FRR's
  regularity shape, as in rr/FaltingsActualNativeDivisorEuler.lean `hreg` at gifted-allen a7cbd6f5c, but on the affine local ring;
  the transfer to a scheme stalk needs the glued scheme). 
- E09 transition isomorphisms (milestone E09X, receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_E09X_transition.txt`,
  audit `Verification/DeligneE09XAudit.lean`, standard axioms), `RequestProject/Deligne/FRR/E09Trans.lean`, `E09TransBlowup.lean`, any
  comm ring `R`, `B = frrChart ϖ 1`: `frrChartHom ϖ a b h` (B → S, u ↦ a, v ↦ b), `frrChart_ringHom_ext`, `frrChartAwayU/V ϖ`
  (= B[1/u], B[1/v]); `frrTrans ϖ : B[1/u] → B[1/v]` (u' ↦ v⁻¹, v' ↦ uv²), `frrTransInv ϖ` (u ↦ u'²v', v ↦ u'⁻¹),
  `frrTrans_comp_inv`, `frrTransInv_comp`, `frrTransEquiv ϖ : B[1/u] ≃+* B[1/v]`, `frrTransAlgEquiv ϖ : B[1/u] ≃ₐ[R] B[1/v]`
  (= B_{i+1}[1/u_{i+1}] ≅ B_i[1/v_i], the same for all i); `frrTrans_blowup ϖ n i hi hin` (1 ≤ i < n): the i-th chart map
  followed by B → B[1/v] equals the (i+1)-st followed by B → B[1/u] and `frrTrans`.
  Still OPEN on the E09 local side: the scheme gluing of the n charts with the Weierstrass chart (the n-gon, n nodes).
- (c) gluing over B to an instance of FRR's `ArithCoh.Faltings.Noether.FaltingsMumfordInput C lam1 lam2 μ` at g = 1
  (field `ord : ∀ v, faltingsNoetherSectionOrd (faltingsMumfordLine lam1 lam2) s v = faltingsNoetherNodeCount C v`,
  rr/FaltingsIfaceMumford.lean); at g = 1, λ₂ = λ₁ so the Mumford line is λ₁^{⊗12}. No FRR Prop is closed by `exact`
  yet. FRR has no separate N04 Prop; N04 is that `ord` field.
Why (a'), the n-gon and (c) stay open: `FaltingsMumfordInput C lam1 lam2 μ` quantifies over an arbitrary
`ProjectiveFlatRelativeCurve K`. Its `ord` field counts FRR's `faltingsNoetherFibreSingularSet` (closed points of the
fibre scheme with spanFinrank 𝔪 ≠ ringKrullDim), weighted by [κ(x):κ(v)]. To close it at g = 1 one needs, as Mathlib
schemes: the minimal regular model glued from the Weierstrass chart and the n − 1 blow-up charts R[x,y]/(xy − ϖ);
the stalk computation at each node (regular: spanFinrank 2 = dim 2); the identification of `lam1.lattice` with
H⁰(X, ω) = R·ω₀ (a'); and the comparison with an arbitrary C (uniqueness of minimal models). None of these exist on
either tree.
Step (3) (archimedean norm comparison) stays with FRR.

## wF1 · E08 (Theorem 7(a), p.419): ⟨ω_X, ω_X⟩ = 0, genus 1 — intersection core **PROVED** (E08C), on FRR's divisor type with genus/fibre_right discharged (E08F); A01, A02, M5b OPEN

**FLAG (statement needs minimality).** With FRR's `FaltingsModuliSemistable` (reduced closed fibres whose
singular points are ODPs) and no minimality, the claim is false: blow up a regular semistable genus-1 X at
a κ(v)-rational point x of F_v where F_v is smooth. X' is regular; F'_v = F̃_v + E is reduced (F_v has
multiplicity 1 at x) and F̃_v meets E transversally in one point, an ODP; so X' is semistable in FRR's sense,
of genus 1. But ω_{X'} = β^*ω_X + E, (β^*ω_X, E) = 0, E² = −log q_v, so ⟨ω_{X'}, ω_{X'}⟩ = ⟨ω_X, ω_X⟩ − log q_v
≠ 0 (the archimedean data are unchanged). Faltings' X is the minimal model ("no exceptional curves",
C01). The consumer statement must therefore carry a hypothesis "no vertical component E ≅ ℙ¹ with
E² = (E, ω) = −[κ_E : κ_v]·log q_v", or the FRR definition of semistable must include it. Not
formalized in Lean (blow-ups are not available); recorded as a mathematical flag.

**FRR reply (cf85260ee, 2026-10-31):** `FaltingsModuliMinimal N X` (rr/FaltingsModuliMinimal.lean), numerically
(D, K) ≥ 0 for every vertical prime D. This suffices for E08 step (i) (with Σ_D (D, K) = (F_v, K) = 0 it forces
(D, K) = 0) and for C01's "no exceptional curves" (an exceptional curve has (D, K) = −log q_v·[κ_D:κ_v] < 0); the
stronger geometric form is not needed. Note: that file opens `namespace ArithCoh.Faltings.Noether` twice, so the
declaration is `ArithCoh.Faltings.Noether.ArithCoh.Faltings.Noether.FaltingsModuliMinimal` as of cf85260ee.

Reduction: (i) every fibre component D has (ω, D) = 0 (nefness + Σ_D a_D(ω, D) = (ω, F_v) = (2g−2)·log q_v = 0);
(ii) ω_K ≅ O_K, so K = div(f) + V + Σ_w c_w F_w with V vertical (A02); (iii) (K, div f) = 0 (M5b, FRR);
(iv) (K, F_w) = ε_w·deg K_K = 0 (`fibre_right`). Then ⟨K, K⟩ = (K, V) = Σ z_D (K, D) = 0; H03 is not needed.

**Proved (milestone E08C):** `RequestProject/Deligne/FRR/E08Core.lean`, namespace `ArithCoh.Deligne.FRR`, over any
`ArithCoh.Faltings.AdditiveIntersection` (`RequestProject/Faltings/RRVariation.lean`, byte-identical on gifted-allen
`9dbf0f44f`; FRR's `faltingsModuliPairing` is one). Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-31_E08C_core.txt`, audit `Verification/DeligneE08CAudit.lean`,
axioms [propext, Classical.choice, Quot.sound].
- `frrE08_pair_sum_left I s z e K : I.pair (∑ i ∈ s, z i • e i) K = ∑ i ∈ s, (z i : ℝ) * I.pair (e i) K`.
- `frrE08_component_orthogonal I s a e K hpos hmin hF : ∀ i ∈ s, I.pair (e i) K = 0`, from `hpos : ∀ i ∈ s, 0 < a i`,
  `hmin : ∀ i ∈ s, 0 ≤ I.pair (e i) K` (this is FRR's `FaltingsModuliMinimal`), and
  `hF : I.pair (∑ i ∈ s, (a i : ℤ) • e i) K = 0`.
- `frrE08_self_pair_zero I e K P W t z hK hP hW hfib : I.pair K K = 0`, from `hK : K = P + ∑ j ∈ t, z j • e j + W`,
  `hP : I.pair K P = 0`, `hW : I.pair K W = 0`, and `hfib` (each e j lies in a fibre as in step (i)).
**FRR update (6d6915995):** the namespace bug is fixed (`ArithCoh.Faltings.Noether.FaltingsModuliMinimal`). Confirmed
shape: K = `frrCanonicalOmegaRel X.C X.regular X.dim`, pairing `faltingsModuliPairing N X`, genus one
`FaltingsModuliHasGenus N X 1`.

**Proved (milestone E08F):** `RequestProject/Deligne/FRR/E08Formal.lean`, on FRR's divisor type itself
(`RR.Divisor C = FormalArakelovDivisor (RR.Prime C) (InfinitePlace K)`;
`RequestProject/Faltings/Calculus/FormalArakelovDivisor.lean` differs from gifted-allen's copy only by the
`module`/`public import`/`@[expose]` header). Receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_E08F_formal.txt`,
audit `Verification/DeligneE08FAudit.lean`, axioms [propext, Classical.choice, Quot.sound].
- `frrE08_pair_infiniteFibre_zero I K ε hfr hgen c : I.pair K (∑ w, infiniteFibre Pr IP w (c w)) = 0`, from
  `hfr : ∀ w t, I.pair K (infiniteFibre w t) = t * I.pair K (infiniteFibre w 1)` (FRR: `actual_fibre_right` twice,
  rr/FaltingsIfacePairing.lean, plus `symm`) and `hgen : ∀ w, I.pair K (infiniteFibre w 1) = ε w * (2 * ((1:ℕ):ℝ) − 2)`
  (exactly `FaltingsModuliHasGenus N X 1` with ε = `w.mult`). So `hW` is no longer a hypothesis.
- `frrE08_formal_self_pair_zero I K ε vertical F a logq hpos hFvert hcover hmin hfr hgen hA01 P t z c ht hK hP :
  I.pair K K = 0`. `hmin : ∀ p, vertical p → 0 ≤ I.pair (finitePrime p) K` is `FaltingsModuliMinimal` with
  vertical p := `(X.C₀.f p.1).asIdeal ≠ ⊥`.
Still OPEN, hypotheses of `frrE08_formal_self_pair_zero` (temporary scaffolding):
- `hA01 : ∀ v, I.pair (∑ p ∈ F v, (a v p : ℤ) • finitePrime p) K = (2·1 − 2)·log q_v`. FRR's
  rr/FaltingsRRFibreDivisor*.lean builds F_v (`actualRRFibreDivisor`, `actualRRFibreHodgeInput`,
  `actualRRFibre_hodgeDivisor_eq`) and `actualRRFibre_restrictionDegree_zero` (deg O(F_v)|_c = 0). That is
  (c, F_v) = 0, not (F_v, K) = (2g − 2) log q_v. The latter needs deg(ω|_{F_v}) = deg ω_{X_K}, i.e. constancy of
  the Euler characteristic in the flat family. Not found on either tree. `hcover`, `hpos`, `hFvert` are FRR's
  `actualRRFibreDivisor_mem_support_iff`, `actualRRFibreDivisor_mult_pos` (with F v = support, a = toNat).
- `hK` with `ht` (A02): K = P + Σ_{p∈t} z_p·p + Σ_w c_w F_w with t vertical and P = div̂(f). The canonical-Cartier
  files give `frrCanonicalOmegaRel_infinite` (K.2 = 0) and O(K) ≅ ω. The missing step is: ω_{X_K} ≅ O_{X_K} at genus 1,
  i.e. a rational f whose horizontal divisor is K's (h⁰(ω_K) = 1 and deg K_K = 0). Not on either tree.
- `hP : I.pair K P = 0` is M5b, which is conditional on FRR's side (see § M5b).
Not compiled against FRR's closure: `FaltingsModuliMinimal`'s import closure on gifted-allen is 2094 local files,
too large for this container. FRR closes E08 with
`frrE08_formal_self_pair_zero (faltingsModuliPairing N X) (frrCanonicalOmegaRel X.C X.regular X.dim) (fun w => w.mult)
(fun p => (X.C₀.f p.1).asIdeal ≠ ⊥) (fun 𝔭 => (actualRRFibreDivisor X.C₀ X.regular 𝔭).1.support) …`.
`infiniteFibre` needs `[DecidableEq IP]`: use FRR's classical instance; `convert` may be needed if instances differ.
Consumer shape: `∀ X, FaltingsModuliMinimal N X → FaltingsModuliHasGenus N X 1 → (faltingsModuliPairing N X).pair K K = 0`.
FRR has no E08 Prop yet.

**FRR update (52af967f4, rr/FaltingsTheorem7a.lean on gifted-allen):** FRR instantiated `frrE08_formal_self_pair_zero`
(`faltingsTheorem7a`, `faltingsTheorem7a_of_balance`) and discharged `hA01` on their side (`faltingsTheorem7a_fibre_pair_zero`,
via `𝔭^h = (π)` and M5b for constants). Remaining named inputs: A02 horizontal half (ours) and M5b balance (theirs).
A02 consumer shape (hypothesis `hA02` of `faltingsTheorem7a_of_balance`):
`∃ f : X.C₀.X.functionFieldˣ, ∀ p : RR.Prime X.C₀, (X.C₀.f p.1).asIdeal = ⊥ →
  (frrCanonicalOmegaRel X.C X.regular X.dim).1 p = actualRRFiniteOrdDivisor X.C₀ X.regular f p`.

**Proved (milestone A02H, A02 horizontal half):** `RequestProject/Deligne/FRR/A02Horizontal.lean` (imports `C01Serre.lean`).
Receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_A02H_horizontal.txt`, audit `Verification/DeligneA02HAudit.lean`,
axioms [propext, Classical.choice, Quot.sound].
- On a curve over a field `k` as a `P1Cover k` with `Ω : RR.P1C.OmegaData C` (`ω = L_{Ω.w}`):
  `frrA02_h0_unit_pos [Nontrivial C.A0] : 0 < finrank k (ker (cech2 (C.L 1).r0 (C.L 1).r1))`;
  `frrA02_genus_eq Ω (hdeg : C.degL Ω.w = 0) : h⁰(ω) = h⁰(O) ∧ h¹(O) = h⁰(O)`;
  `frrA02_exists_omega_section [Nontrivial C.A0] Ω hdeg : ∃ s, cech2 (C.L Ω.w).r0 (C.L Ω.w).r1 s = 0 ∧ s ≠ 0`
  (a nonzero section of ω when deg ω = 0; uses `frrC01_degL_omega` below).
- On FRR's divisor shapes, degree `D.sum (fun p a => (a : ℝ) * deg p)` (definitionally FRR's `finiteGenericDegree deg D`):
  `frrA02_eq_zero_of_effective`, `frrA02_horizontal_eq`, and
  `frrA02_exists_principal ordDiv hinv horiz deg Kf hpos hvert hK g heff hord : ∃ f, ∀ p, horiz p → Kf p = ordDiv f p`.
  `frrA02_degree_zero_of_genus_one pairKF m S hm hfr hgen : S = 0` (deg K_K = 0 from `actual_fibre_right` at t = 1 and
  `FaltingsModuliHasGenus · 1` at one `w`, `m = w.mult ≠ 0`).
- FRR instantiation recipe for `hA02`: `frrA02_exists_principal (actualRRFiniteOrdDivisor X.C₀ X.regular)
  (actualRRFiniteOrdDivisor_inv X.C₀ X.regular) (fun p => (X.C₀.f p.1).asIdeal = ⊥) (RR.primeGenericDegree X.C₀ X.regular X.dim)
  (frrCanonicalOmegaRel X.C X.regular X.dim).1 hpos (fun p hp => RR.primeGenericDegree_vertical _ _ _ p hp) hK g heff
  (arakelovPrincipal_genericDegree X.C₀ X.regular X.dim g)`, with `hK` from `frrA02_degree_zero_of_genus_one` applied to
  `actual_fibre_right … K w 1` and `hgen w` (any `w : InfinitePlace K`; `w.mult ≠ 0`). Not compiled here (closure too large).
Inputs of `frrA02_exists_principal` (temporary scaffolding):
- `g`, `heff`: **DISCHARGED at genus one** (milestone A02G, worker wF2, see § A02G below; adapter uncompiled):
  `faltingsA02_exists_canonical_section N X hgen` gives FRR's `s`/`heff` for `faltingsTheorem7a_of_section`, and
  `faltingsTheorem7a_genusOne N X hmin hgen hM5b` is Theorem 7(a) without the section hypothesis. Historical note follows.
  A rational `g` with `K.1 p + ord_p g ≥ 0` at every horizontal `p`, i.e. a nonzero section of `O(K)|_{X_K}`.
  On a `P1Cover` model this is `frrA02_exists_omega_section`. On FRR's actual `X_K` it needs (i) algebraic Serre duality on
  `X_K` in both degrees (FRR's own `ArakelovAlgebraicSerreDualityRank` is the complex-fibre analogue and is unproved), or a
  comparison of FRR's generic `HR` with a `P1Cover` Čech model, and (ii) H⁰(O(D)) = {g : D + div g ≥ 0} for FRR's `divisorSheaf`.
- `hpos`: **PROVED** (milestone A02P, receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_A02P_degree_pos.txt`, audit
  `Verification/DeligneA02PAudit.lean`, standard axioms), `RequestProject/Deligne/FRR/A02DegreePos.lean`:
  `frrA02_maximalSpectrum_nonempty K L` (ℂ ⊗[K] L ≠ 0, flat over the field K, has a maximal ideal) and
  `frrA02_rank_pos_of_pointEquiv K L (e : Fin r ≃ MaximalSpectrum (ℂ ⊗[K] L)) : (0 : ℝ) < r`; receipt command 3 applies it to
  FRR's `primeHorizontalPointIndex K L` (byte-identical `FaltingsPrimeHorizontalSplit.lean` at gifted-allen `d7331a3bd`).
  Consumer patch `docs/consumer_patches/FaltingsZetaHorizontalDegreePos.lean`: `faltingsZetaHorizontalDegreePos_proof C hregular hdim :
  FaltingsZetaHorizontalDegreePos C hregular hdim` (rr/FaltingsZetaIrreducible.lean:129 at 0e6d5f1c2, exactly
  `∀ p, (C.f p.1).asIdeal = ⊥ → 0 < RR.primeGenericDegree C hregular hdim p`), by `RR.primeGenericDegree_eq_unitRank` and
  `actualRRRestrictionUnitPointIndexEquiv C E σ` at σ = (arbitrary w).embedding. Uncompiled (closure ~2100 modules). This closes
  both A02's `hpos` and FRR's zeta hypothesis.

## wF1 · C01 (§5, p.410): genus(D) − 1 = ((D,D) + (D,ω))/(2 log q_v); no (−1)-curves — intersection part **PROVED** (C01C); on FRR's surface via FRR's native adjunction (C01P, adapter uncompiled)

**Proved (milestone C01C):** `RequestProject/Deligne/FRR/C01Core.lean`, over any `AdditiveIntersection`. Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-31_C01C_core.txt`, audit `Verification/DeligneC01CAudit.lean`,
axioms [propext, Classical.choice, Quot.sound].
- `frrC01_genus_of_adjunction I D K χ logq hq hadj : (1 − χ) − 1 = (I.pair D D + I.pair D K) / (2 * logq)`, from
  `hadj : I.pair D D + I.pair D K = −2 * χ * logq` (C01's formula with p_a(D) = 1 − χ_{κ(v)}(O_D)).
- `frrC01_no_exceptional I D K d logq hd hq hmin hexc : False`: there is no D with (D, K) = −d·log q_v, d > 0, q_v > 1
  under `hmin : 0 ≤ I.pair D K` (FRR's `FaltingsModuliMinimal`).
- `frrC01_exceptional_of_adjunction`: (D,D) = (D,K) and χ = d give (D,K) = −d·log q_v (adjunction (−1)-curves are
  exceptional in the numerical sense).
Proposed consumer shape (not compiled; FRR's closure is too large here): for a vertical prime D over v,
`(faltingsModuliPairing N X).pair D D + (faltingsModuliPairing N X).pair D K = −2·χ_{κ(v)}(O_D)·log q_v`, where D is
`finitePrime (RR.Prime X.C₀) (InfinitePlace K) p` and χ_{κ(v)}(O_D) = dim_{κ(v)} H⁰(D, O_D) − dim_{κ(v)} H¹(D, O_D).
(D, D) is FRR's `actualRRVerticalSelfRestrictionDegree` (via `self_kernel`). Still OPEN, with no input on either tree:
(D, K) = deg(ω|_D)·log q_v for vertical D; coherent H⁰/H¹ of a vertical curve over κ(v); the adjunction
ω_D ≅ (ω ⊗ O(D))|_D; and deg ω_D = −2χ(O_D) (duality on D).

**Proved (milestone C01S, deg ω_D = −2χ(O_D) and H⁰/H¹ of a curve over κ(v)):** `RequestProject/Deligne/FRR/C01Serre.lean`.
Receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_C01S_degree_omega.txt`, audit `Verification/DeligneC01SAudit.lean`,
axioms [propext, Classical.choice, Quot.sound]. The curve is a `P1Cover k` over a field (finite locally free over ℙ¹_k, two
charts), ω_D the trace dual `L_{Ω.w}` (`RR.P1C.OmegaData C`), H⁰/H¹ the Čech `ker`/`coker` of `cech2`:
- instances `frrC01_h0_finiteDimensional B`, `frrC01_h1_finiteDimensional B` (any `CBun k A0 A1`);
- `frrC01_eulerChar_eq_finrank B : B.eulerChar = h⁰(B) − h¹(B)`;
- `frrC01_degL_omega Ω : C.degL Ω.w = -2 * (C.L 1).eulerChar` (deg ω_D = −2χ(O_D), from `p1Cover_finrank_h1_unit_eq_h0_omega`
  and `p1Cover_finrank_h0_unit_eq_h1_omega`);
- `frrC01_riemannRoch Ω t : h⁰(L_t) − h⁰(L_{w t⁻¹}) = C.degL t + χ(O)`;
- `frrC01_adjunction_of_p1Cover I Ω D K logq hdeg : I.pair D D + I.pair D K = -2 * χ(O_D) * logq` and
  `frrC01_genus_of_p1Cover I Ω D K logq hq hdeg : h¹(O_D) − h⁰(O_D) = (I.pair D D + I.pair D K) / (2 * logq)`, from
  `hdeg : I.pair D D + I.pair D K = (C.degL Ω.w : ℝ) * logq`.
Still OPEN (temporary scaffolding `hdeg`): (D,K) = deg(ω|_D)·log q_v and (D,D) = deg(O(D)|_D)·log q_v for FRR's pairing
(FRR's (D,D) is `actualRRVerticalSelfRestrictionDegree`, a native restriction degree on the actual scheme D); the adjunction
ω_D ≅ (ω ⊗ O(D))|_D; and a `P1Cover` presentation of FRR's vertical prime D over κ(v) with `OmegaData` (every proper CM curve
over a field is finite flat over ℙ¹, not formalized), identifying FRR's degree on D with `C.degL`. FRR closed the
no-exceptional half on their side (52af967f4).
Consumer shape (proposed): `(faltingsModuliPairing N X).pair D D + (faltingsModuliPairing N X).pair D K = −2·χ_{κ(v)}(O_D)·log q_v`.

**C01 on FRR's actual surface (milestone C01P, 2026-10-31):** FRR's tree already contains the geometry that `hdeg` stood for,
natively on the vertical component scheme (no `P1Cover` presentation needed):
`actualRRVerticalDivisorRestrictionDegree_intersection` ((D, E) = deg(O(E)|_D)·log q_v, rr/FaltingsRRVerticalRestrictionIntersection.lean),
`nativeCanonicalSerreWordPositiveIso` (adjunction ω_D ≅ (O(K) ⊗ O(D))|_D) and `nativeCanonicalRestriction_geometricDegree`
(deg ω_D = −2χ(O_D)), assembled in `actualRRCanonicalNativeWeightedDegree_add_self` (rr/FaltingsRRVerticalCanonicalPresentationDegree.lean).
What was missing is the evaluation of FRR's pairing on `finitePrime p`. Proved:
- ours, compiled: `RequestProject/Deligne/FRR/C01Pairing.lean` (`frrC01_single_kernelPair`, `frrC01_single_degree`, `frrC01_single_self`,
  `frrC01_self_add_canonical`); receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_C01P_pairing.txt`, audit
  `Verification/DeligneC01PAudit.lean`, standard axioms;
- `docs/consumer_patches/FaltingsC01PairingBridge.lean`, **compiled** (receipt command 3) against byte-identical copies of the 21-file closure
  of FRR's `ArakelovFiniteKernelInfinityGluing` at gifted-allen `0e6d5f1c2`: on `arakelovInfinityExtension (finiteKernelAdditiveIntersection κ hκ)
  (finiteGenericDegreeHom deg)` (= `actualRRIntersection`), with `deg p = 0`: `frrC01_extension_pair_finitePrime` ((p, E) = Σ_q E_q κ(p,q)),
  `frrC01_extension_pair_self` ((p, p) = κ(p, p)), `frrC01_extension_self_add_canonical`;
- `docs/consumer_patches/FaltingsC01VerticalAdjunction.lean` (UNCOMPILED, closure ~2100 modules): `faltingsC01VerticalAdjunction_proof N X p hp :
  (faltingsModuliPairing N X).pair D D + (faltingsModuliPairing N X).pair D K = −2 * (faltingsC01VerticalEuler X p hp : ℝ) * faltingsC01VerticalLogNorm X p hp`
  (FRR's confirmed shape), with the defining structure in the adapter: `faltingsC01VerticalPlace` (v under p), `faltingsC01VerticalEuler`
  (`originalVerticalComponent_anyLine_eulerDimension` of O_D on `originalVerticalComponentScheme X.C₀ p v hx` = h⁰(O_D) − h¹(O_D) over κ(v)),
  `faltingsC01VerticalLogNorm` (log N(v)). No hypothesis beyond FRR's theorems. Caveat: FRR's two vertical files are headed
  "SOURCE ONLY / UNCOMPILED" at `0e6d5f1c2`; the adapter compiles exactly when they do. The `P1Cover` route (C01S) is superseded for FRR.

## wF1 · handoff (end of session 3, 2026-10-31)

Done in this session: E09N (node thickness), E08F (E08 on FRR's divisor type; hW discharged by FaltingsModuliHasGenus at
g = 1 with fibre_right), C01C (genus formula from adjunction; no exceptional curves under minimality).
Open scaffolding hypotheses (all listed in the row sections): E08 `hA01`, `hK`/`ht` (A02), `hP` (M5b); C01 `hadj`.
Next, in order:
1. FRR: compile `frrE08_formal_self_pair_zero` in their tree (recipe in § E08). Our container cannot hold the
   2094-file closure.
2. A01 at the full fibre: deg(ω|_{F_v}) = 2g − 2. Route: O(F_v) ≅ O_X ⊗ (ϖ_v) up to class-group power
   (`actualRRFibre_exists_classPower`), so χ(O_{F_v}) = χ(O_{X_K}) by flatness. Then deg ω_{F_v} = −2χ(O_{F_v}) =
   2g − 2, and adjunction on F_v (with F_v² = 0) gives deg(ω|_{F_v}) = 2g − 2. This needs the same duality input as C01.
3. A02 at g = 1: a nonzero section of ω_{X_K} (h⁰ = g = 1) has divisor of degree 0, hence zero. So K_hor = div(f)_hor.
4. E09: the scheme-level n-gon (see § E09 "Why (a'), the n-gon and (c) stay open").
## wF1 · handoff (session 4, 2026-10-31)

Done: C01S (deg ω_D = −2χ(O_D), finite-dimensional H⁰/H¹, Riemann–Roch on a `P1Cover` over a field; C01 `hadj` and genus
formula reduced to `hdeg`), A02H (h⁰(ω) = h⁰(O) ≥ 1 at deg ω = 0 on a `P1Cover`; FRR-shaped `frrA02_exists_principal`).
FRR (52af967f4) instantiated E08 and discharged `hA01`; C01's no-exceptional half is closed there.
Open scaffolding: A02 `g`/`heff` (a section of O(K)|_{X_K} on FRR's actual generic fibre: needs algebraic Serre duality or a
`P1Cover` comparison for FRR's `HR`) and `hpos` (0 < deg of a horizontal prime); C01 `hdeg` (adjunction on FRR's scheme D);
M5b (FRR). Next: E09 (n-gon on the regular model from charts R[x,y]/(xy − ϖ), π_*ω free, gluing into
`FaltingsMumfordInput`); nothing started.

## wF2 · Z08 (§8, p.421): `FaltingsZetaSubvarietyFiniteProjection` — PROVED

(Section restored. It was dropped by commit 1376dfeef.)

Status: **proved for every field `K`** (FRR's statement has no `Infinite K` hypothesis; the finite
case is trivial with `π = 0`, `δ = #Kⁿ`).

Consumer shape: FRR's `ArithCoh.Faltings.Zeta.FaltingsZetaSubvarietyFiniteProjection K` closes by
`exact ArithCoh.Deligne.FRR.faltingsZetaSubvarietyFiniteProjection_proof K`. The theorem statement is
the `def` body verbatim and uses only Mathlib objects. The audit holds a character-for-character copy
of FRR's `def` and checks the `exact`.

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_FRR2Z08_linear_noether.txt`, audit
`Verification/DeligneFRR2Z08Audit.lean`. Axioms: [propext, Classical.choice, Quot.sound].
Files `RequestProject/Deligne/FRR/{AffineRootIntegral,LinearNoether,IntegralKrullDim,CharacterCount,ZetaFiniteProjection}.lean`:
* `isIntegral_of_affine_root`: if `F(a + c·t) = 0` and `F_top(c) ≠ 0`, then `t` is integral over `S ∋ a`.
* `linearNoether_exists`: linear Noether normalization over an infinite field. It yields algebraically
  independent elements of `im L` over which `A` is integral.
* `ringKrullDim_le_of_isIntegral_of_injective` (going up along `LTSeries`).
* `card_le_of_agree_on_subalgebra`: at most `δ` distinct characters over a `δ`-generated extension.
* `finiteProjection_of_infinite`, `faltingsZetaSubvarietyFiniteProjection_proof`.

Note for A06: `linearNoether_exists` is the affine, linear-forms statement. A06's projective statement
(two linear forms with no common zero on `X_σ`, finite chart) is not covered yet.

## wF2 · M5b `ArakelovPrincipalFiniteNormFormula` (rr/FaltingsArakelovAlgebraicMeromorphicDim.lean:149) — OPEN (global half and R3 proved)

Statement: for `f ∈ K(X)ˣ` and a horizontal prime `p ∉ supp div f`,
`Σ_q ord_q(f)·(p,q)_fin = − log principalFiniteMass(N_{L/K}(f|_p))`, where `L = primeHorizontalGenericField`.

**Proved: the global half** (namespace `ArithCoh.Deligne.FRR`, axioms [propext, Classical.choice, Quot.sound]).
Hypotheses: `A` is a domain, finite free over `ℤ`, with `[IsFractionRing A L]`, and `K ⊆ L` is a number field.
No normality is assumed and no projective `𝒪_K`-modules are used. This disposes of two of FRR's three listed obstacles.
* `FRR/OrderNormIndex.lean` (receipt `RECEIPT_2026-10-31_FRR2N1_order_norm_index.txt`, audit `Verification/DeligneFRR2NormAudit.lean`):
  * `natCard_quot_span_singleton_eq_natAbs_norm : #(A/aA) = |N_{A/ℤ} a|`
  * `isLocalization_int_of_isFractionRing : Frac A` is the localization of `A` at `ℤ ∖ 0`
  * **`log_card_quot_eq_neg_log_finiteMass_norm L K a ha : log #(A/aA) = −log ∏ᶠ w : FinitePlace K, w (N_{L/K} a)`**
* `FRR/OrderNormQuotient.lean` (receipt `RECEIPT_2026-10-31_FRR2N2_order_norm_quotient.txt`, audit `Verification/DeligneFRR2N2Audit.lean`):
  * `neg_log_finiteMass_eq_log_abs_norm : −log ∏ᶠ w x = log |N_{K/ℚ} x|`
  * **`log_card_quot_sub_eq_neg_log_finiteMass_norm_div L K a b : log #(A/aA) − log #(A/bA) = −log ∏ᶠ w (N_{L/K}(a/b))`**
  `∏ᶠ w : FinitePlace K, w x` is the body of FRR's `principalFiniteMass x`, so these apply by `show`/`exact`.

Together with wF3's `log_card_eq_sum_localLength` and `length_quotient_map_eq_localLength`
(`FRR/LocalLengthCard.lean`, `FRR/LocalLengthStalk.lean`), the right side of FRR's formula becomes
`Σ_{x ∈ D closed} (ℓ_{A_x}(A_x/aA_x) − ℓ_{A_x}(A_x/bA_x))·log #κ(x)` for `f|_p = a/b`.

**Open (precise):**
1. *(R1, scheme input)* `A := Γ(E.D, 𝒪)` for `E = horizontalCartier p`. Needed: `E.D` is affine;
   `A` is a domain, finite over `𝒪_K`, hence `Module.Free ℤ A` and `Module.Finite ℤ A`;
   `[IsFractionRing A (primeHorizontalGenericField C E)]`, compatible with FRR's `Algebra K L`.
   The domain property follows from `IsIntegral E.D`. Finiteness follows from proper + quasi-finite over `Spec 𝒪_K`.
2. *(R2)* `arakelovPrimeRestriction f = a/b` with `a, b ∈ A ∖ 0`. Take `b ∈ ℤ ∖ 0` clearing the denominators
   of a regular germ. FRR's definition picks `ρ_E` of a germ, so this is an unfolding.
3. *(R3, length additivity, FRR's obstacle 1)* — **PROVED** (receipt
   `RECEIPT_2026-10-31_FRR2R3_local_length_additivity.txt`, audit `Verification/DeligneFRR2R3Audit.lean`,
   axioms [propext, Classical.choice, Quot.sound]):
   * `FRR/HeightOneUFD.lean`: **`uniqueFactorizationMonoid_of_heightOne_principal hprin`** (Noetherian domain,
     height-one primes principal ⇒ UFD; Mathlib has no regular ⇒ UFD, so this is fed FRR's
     `local_heightOne_principal_of_regular_dim_le_two hregular hdim`); `height_span_prime_eq_one`.
   * `FRR/PrimeQuotLength.lean`: `length_quot_sup_span_eq_ord : ℓ_O(O/(P+(g))) = Ring.ord (O/P) ḡ`;
     `length_quot_sup_span_mul` (`h ∉ P`); `length_quot_sup_span_prod`; `ring_ord_atPrime_of_span_eq/_of_not_mem`.
   * `FRR/PrimeFactorLength.lean`: `HeightOnePrime O := {Q // Q.IsPrime ∧ Q.height = 1}`;
     `ring_ord_atPrime_eq_count`; **`length_quot_sup_span_eq_sum_ord`** (UFD, `ℕ∞`).
   * `FRR/PrimeFactorLengthFinite.lean`: `length_quot_sup_span_ne_top` (local, dim ≤ 2, `P ≠ ⊥`, `g ∉ P`);
     `length_quot_sup_span_toNat_eq_sum`; **`length_quot_sup_span_sub_eq_sum_of_heightOne_principal hprin hdim P hP
     ha hb haP hbP S hSa hSb`**:
     `(ℓ(O/(P⊔(a))).toNat : ℤ) − ℓ(O/(P⊔(b))).toNat = Σ_{Q∈S} ((ord_Q a).toNat − (ord_Q b).toNat)·ℓ(O/(P⊔Q)).toNat`,
     with `ord_Q = Ring.ord (Localization.AtPrime Q)` and `S` any finset of height-one primes containing those through `a` or `b`.
   * `FRR/DVRRingOrd.lean`: `exists_eq_unit_mul_pow_ring_ord` (`r = u·ϖ^{(Ring.ord R r).toNat}` in a DVR, so
     `frrCanonicalOrdFun_eq` turns FRR's `ord_q` into `Ring.ord`), `ring_ord_ringEquiv` (for `𝒪_{X,q} ≅ (𝒪_{X,x})_{I_q}`).
   Consumer still owes (part of R4): `I_q` at `x` is a height-one prime of `𝒪_{X,x}` with `(𝒪_{X,x})_{I_q} ≅ 𝒪_{X,q}`,
   and every height-one prime of `𝒪_{X,x}` through `a` or `b` is some `I_q` with `q ∈ supp div f`.
4. *(R4, bookkeeping)* Swap `Σ_q Σ_{x ∈ D∩Q}` with `Σ_{x ∈ D} Σ_{q ∋ x}`. FRR's `actualRRPrimeIdealAt`
   localizes in a fixed chart; this is wF3's `length_quotient_map_eq_localLength`. Also needed:
   `#κ(x) = #(A/m_x)` and the vanishing of the terms where `f` is a unit.

Consumer shape when 1–4 are done: `ArithCoh.Faltings.RR.arakelovPrincipalFiniteNormFormula_holds C hregular hdim f`
in an adapter `docs/consumer_patches/FaltingsArakelovPrincipalFiniteNormFormula.lean`. It is not written yet,
because items 1, 2 and 4 need FRR's private API (`actualRRPrimeIdealAt`, `actualRRDistinctPrimeMeeting_support`).
**Compile-check finding (2026-10-31):** the FRR import closure of `FaltingsArakelovAlgebraicMeromorphicDim` on
`claude/gifted-allen-66nogn` (9aef541d) is 2104 repo files (531 `rr/`, 1573 `RequestProject/`; only 746 of the latter
byte-identical to `codex/mumford-branch`), with no prebuilt oleans anywhere on this machine. Even the smallest ingredient closure
(`FaltingsRRActualIntersection`, which defines `actualRRDistinctPrimeFiniteIntersection`) is 1087 files. A
byte-identical scratch build of that closure does not fit the available disk (~5.5 GB) and the one-process limit, so the
adapter needs a machine with an FRR build (or FRR building it in-tree).


## wF1 · handoff (session 5, 2026-10-31)

Done (all pushed to `codex/mumford-branch`):
- A02P (`hpos`): `RequestProject/Deligne/FRR/A02DegreePos.lean`; consumer patch `docs/consumer_patches/FaltingsZetaHorizontalDegreePos.lean`
  closes FRR's `FaltingsZetaHorizontalDegreePos` (rr/FaltingsZetaIrreducible.lean:129 at `0e6d5f1c2`, shape matched) and A02's `hpos`.
- C01P: `RequestProject/Deligne/FRR/C01Pairing.lean`; compiled bridge `docs/consumer_patches/FaltingsC01PairingBridge.lean`; uncompiled
  `docs/consumer_patches/FaltingsC01VerticalAdjunction.lean` (FRR's confirmed C01 shape, χ via FRR's `originalVerticalComponent_anyLine_eulerDimension`).
- E09C: chart rings `R[x,y]/(xy − ϖⁿ)` and the n resolution chart maps (§ E09).
Open (exact):
- A02 `g`/`heff`: a nonzero section of O(K)|_{X_K} on FRR's X_K (needs `ArakelovAlgebraicSerreDualityRank`, A06's worker).
- C01: nothing on our side; FRR must compile rr/FaltingsRRVerticalRestrictionIntersection.lean and
  rr/FaltingsRRVerticalCanonicalCorrection.lean (headed SOURCE ONLY / UNCOMPILED), then the adapter.
- E09: dim 2 of the localized chart, transition isomorphisms, the scheme gluing (n-gon), π_*ω free (a'), the gluing (c) into
  `FaltingsMumfordInput`; Tate-parameter existence (v(j) < 0 ⇒ Tate curve up to quadratic twist).
- Item 4, `FaltingsZetaGenericCurveFacts` (rr/FaltingsZetaCorollary.lean:105; fields `h0_unit`, `serre`, `clifford`, all on FRR's actual
  `originalHRRank` of X_K): NOT started. None of the three is provable on our side without a comparison of FRR's `HR` on X_K with a model
  we control: `h0_unit` needs Γ(X_K, O) = K (proper + geometrically integral X_K: Γ is a finite field extension of K, geometrically a
  field ⇒ K); `serre` needs Serre duality on X_K (the same input as A02 `g`/`heff`, i.e. `ArakelovAlgebraicSerreDualityRank`) plus
  h⁰ = 0 in negative degree (H⁰(O(D)) = {f : D + div f ≥ 0} for FRR's `divisorSheaf`); `clifford` additionally needs, for effective D, E
  with h⁰ > 0, h⁰(D) + h⁰(E) ≤ h⁰(D + E) + 1 (multiplication of sections; over a non-algebraically-closed K one first base-changes to K̄,
  which needs flat base change of `originalHRRank` — the A05/X03 rows give this for O_K'), then h⁰(D) + h⁰(K − D) ≤ h⁰(K) + 1 = g + 1 and
  RR. On a `P1Cover` model, `serre` follows from `frrC01_riemannRoch` with h⁰ = 0 in negative degree (not yet proved for `P1Cover`).

## wF1 · handoff (session 6, 2026-10-31)

Done (pushed to `codex/mumford-branch`): E09K (24c6e8999) node regularity of R[x,y]/(xy − ϖ) (`frrChartLoc_regular`,
`frrChartLoc_ringKrullDim = 2`, `frrChartLoc_spanFinrank = 2`; R Noetherian domain, ϖ prime); E09X (48f644cf8) transition
isomorphisms (`frrTransAlgEquiv ϖ : B[1/u] ≃ₐ[R] B[1/v]`, `frrTrans_blowup`). See § E09.
Open, in order (nothing started beyond the analysis below):
3. Scheme gluing. Route: Mathlib's locally directed colimit (`Mathlib/AlgebraicGeometry/Gluing.lean`, section
   IsLocallyDirected; needs `∀ f, IsOpenImmersion (F.map f)` and `(F ⋙ forget).IsLocallyDirected`) rather than a raw
   `Scheme.GlueData` (whose cocycle on pullbacks is the expensive part). Poset J: charts `C i` (i = 1..n), overlaps `O i`
   (i = 1..n−1, O i ≤ C i, C (i+1)), one generic torus `T ≤ everything`. Rings: C i ↦ B = R[u,v]/(uv − ϖ); O i ↦ B[1/v_i]
   (≅ B[1/u_{i+1}] by `frrTransAlgEquiv`); T ↦ R[ϖ⁻¹][s, s⁻¹], with chart i mapping u_i ↦ ϖ^{2−i}s⁻¹, v_i ↦ ϖ^{i−1}s (these satisfy
   u_{i+1} = v_i⁻¹, v_{i+1} = u_i v_i², so the poset functor is well defined; functoriality is the ring identity that
   B_i → B_i[1/u] → T and B_i → B_i[1/v] → T agree). Locally directed check at C i: the images of O (i−1), O i are D(u), D(v), whose
   intersection D(uv) = D(ϖ) is the image of T (prime-ideal correspondence for localizations). The n-chart chain with
   `frrChartBlowup` then maps to Spec R[x,y]/(xy − ϖⁿ) (glue the morphisms; compatibility is `frrTrans_blowup`).
   CAVEAT (mathematical): the polynomial charts R[x,y]/(xy − ϖⁿ) do NOT Zariski-glue to the Weierstrass chart
   R[x,y]/(y² + xy − x³ − a₄x − a₆): the node's equation is ξη = (unit)·ϖⁿ only after Henselization (E09N's `frrNode_hensel_root`),
   with ξ, η power series. A global regular model needs either the blow-up of the Weierstrass model itself (charts
   R[x, y, y/x, …]/(…), computed from the actual a₄, a₆) or Raynaud/Mumford's ℤ-quotient of the infinite chain over a complete R
   (formal, plus Grothendieck existence). Neither exists on either tree. So "the n-gon with n nodes" can be closed for the
   resolution of the local model Spec R[x,y]/(xy − ϖⁿ), not yet for the Tate curve's global model.
   Also needed for FRR's node count: the fibre k[u,v]/(uv) at (u,v) is singular in FRR's sense (dim 1, spanFinrank 2), and
   regular at every other closed point of each chart's special fibre.
4. Tate parameter existence (v(j) < 0 ⇒ Tate curve over the completion, up to quadratic twist): not started; needs inverting
   j(q) = 1/q + 744 + … in ℤ((q)) (q as a power series in 1/j), and the isomorphism of Weierstrass curves with equal j over a
   complete field after a twist.
5. π_*ω free; 6. the gluing into `FaltingsMumfordInput` (see § E09 "Why (a'), the n-gon and (c) stay open"): not started.

## wF1 · Z15 `FaltingsZetaGenericCurveFacts` (rr/FaltingsZetaCorollary.lean:105 at gifted-allen 1b7722d70)

Coordinator redirect (session 7): FRR keeps the Tate model / Ogg input as a named classical hypothesis; E09 items (b) gluing
and (c) Tate-parameter inversion are dropped, and (a) (node count on k[u,v]/(uv)) was not started, so it is dropped too.
- Compiled core (milestone Z15C, receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_Z15C_clifford_product.txt`, audit
  `Verification/DeligneZ15CliffordAudit.lean`, standard axioms), `RequestProject/Deligne/FRR/ZCliffordProduct.lean`, namespace
  `ArithCoh.Deligne.FRR`. Setting: F/K fields, `v : AddValuation F (WithTop ℤ)`, `hK` (v = 0 on K×), `hres` (residue field K:
  v f = v g ⇒ ∃ c ∈ K, v(f − c•g) > v f), i.e. a K-rational place. Proved: `frrVal_linearIndependent`, `frrValSet_card_eq`
  (#{v f : 0 ≠ f ∈ V} = dim V for V finite-dimensional), **`frrVal_finrank_add_le_mul`** (dim V + dim W ≤ dim(V·W) + 1 for nonzero
  finite-dimensional V, W; Cauchy–Davenport on the value sets), `frrClifford_of_product` (Clifford's numerical step).
- Adapter (uncompiled) `docs/consumer_patches/FaltingsZetaGenericCurveFactsReduction.lean`, FRR's exact names:
  - `h0_unit`: as stated it is FALSE in general (X = ℙ¹ over 𝓞_L, L ≠ K: rank [L:K]). With FRR's `σ`, `hSmooth`, `hGI` it is
    FRR's own `originalNativeUnitH0_rank` (rr/FaltingsOriginalNativeUnitRankSeed.lean, SOURCE ONLY there): `frrZetaFacts_h0_unit`.
    FRR must add `hSmooth`/`hGI` where `hF` is produced (rr/FaltingsDeligneA02C01Imports.lean:71, 92 take `hF` as input).
  - `serre`: `frrZetaFacts_serre_of` reduces it to (i) duality `h¹(D) = h⁰(κ − D)` for all finite D, one κ with deg κ = 2g − 2, and
    (ii) `h⁰(D) = 0` for deg D < 0. FRR's named `ArakelovAlgebraicSerreDualityRank` is only the D = 0 case (h¹(O) = h⁰(ω), on the
    complex fibre), so it does not supply (i); (i) is A06's algebraic Serre duality, generalized to O(D). Not duplicated here.
  - `clifford`: `frrZetaFacts_clifford_of` reduces it to h0_unit, (i), `h⁰(κ) = g`, and the product inequality
    h⁰(D) + h⁰(κ − D) ≤ h⁰(κ) + 1 (both positive). The product inequality is `frrVal_finrank_add_le_mul` once FRR supplies:
    (iii) H⁰(X_K, O(D)) ≅ {f ∈ K(X) : D + div f ≥ 0} for `RR.divisorSheaf`, with multiplication H⁰(D)·H⁰(E) ⊆ H⁰(D + E);
    (iv) a finite K'/K with X(K') ≠ ∅ and flat base change of `originalHRRank` to K' (consumer patch FaltingsRRBaseChangeFinrank.lean);
    (v) the valuation of a K'-rational point on K'(X) satisfies `hK`, `hres` (residue field K' at a rational point).
  Optional item 3 of the redirect (étale-local thickness-1 at a node): skipped (no Henselization API used on our side beyond E09N).

## wF1 · handoff (session 7, 2026-10-31)

Done: Z15C (`frrVal_finrank_add_le_mul`, `frrClifford_of_product`, compiled) + the uncompiled reduction adapter above.
Open, exact: (i)–(v) above for `serre`/`clifford`; `h0_unit` needs FRR to thread `hSmooth`, `hGI` (statement change on FRR's side).
E09 (a)/(b)/(c): dropped by redirect; the session-6 plan for (b) above remains valid if revived.

## wF1 · Z15 session 8 (2026-10-31): (ii), (iii), final discharge shape

- Compiled (milestone Z15V, receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_Z15V_divisor_sections.txt`, audit
  `Verification/DeligneZ15DivisorSectionsAudit.lean`, standard axioms), namespace `ArithCoh.Deligne.FRR`:
  - `RequestProject/Deligne/FRR/ZChartSections.lean` (closure byte-identical to FRR's FiniteChartGluing, SchemeActionCore,
    H0SectionsCore, TwoChartGluing): `frrZRatSpace V hV φ` = {f : ∀ i, f φ_i ∈ Γ(V_i)}; `frrZRatSpace_mul`;
    `frrZChartRatEquiv : Γ(X, chartModule V g) ≃+ L(φ)` under FRR's germ condition `germ(g_ij) φ_j = φ_i`;
    `frrZHR0Equiv : HR φb F 0 ≃+ L(φ)` for `F ≅ chartModule V g` (Mathlib's derived-functor H⁰); `frrZHR0_nontrivial`.
    `frrZGerm` is FRR's `frrCanonicalGermK` by definition.
  - `RequestProject/Deligne/FRR/ZDivisorVanishing.lean`: `frrZ_dvr_exponent_nonneg` (f = uϖ^k ∈ R ⇒ k ≥ 0) and converse;
    `frrZ_nontrivial_of_finrank_ne_zero`; `frrZ_finsuppDegree_nonneg` (deg ≥ 0 on primes, deg E = 0, D + E ≥ 0 ⇒ deg D ≥ 0);
    `frrZ_prod_zpow_support`, `frrZ_prod_zpow_add`.
- Adapter (uncompiled, FRR names) `docs/consumer_patches/FaltingsZetaH0NegativeDegree.lean`:
  - (iii) `frrZ_divisorSheaf_H0Equiv : FaltingsZetaH0Lattice d ≃+ L(φ_D)` on FRR's own cover/frames (`frrZ_divisorCover`, as in
    `actualRRDivisorSheaf_principal`) via FRR's `frrCanonicalRep_divisorSheaf`; `frrZ_mem_L_effective`: f ∈ L(φ_D), f ≠ 0 ⇒
    D + div f ≥ 0 (`frrZ_ordAt_phi`: ord_q φ_{D,x} = D q from FRR's `frrCanonicalOrdAt_localEq`); `frrZ_divisorSheaf_mul`:
    H⁰(D) × H⁰(E) → H⁰(D + E) on a common cover.
  - (ii) **`faltingsZetaH0_eq_zero_of_degree_neg`** (FRR's exact `faltingsZetaH0`): nonzero class ⇒ f with D + div f ≥ 0, and
    `RR.arakelovPrincipal_genericDegree` (deg div f = 0) ⇒ deg D ≥ 0.
- `FaltingsZetaGenericCurveFactsReduction.lean`: FRR's requested shape `frrZetaFacts_of σ hSmooth hGI κ hdual hmul :
  FaltingsZetaGenericCurveFacts C hregular hdim`; `hneg` is now proved, h⁰(κ) = g and deg κ = 2g − 2 are derived from `hdual`
  (+ `frrZetaDivisorSheaf_zero`, FRR's Euler formula). Remaining inputs: `hdual` (A06, all-D duality) and `hmul`.
- Milestone Z15N (receipt `RECEIPT_2026-10-31_Z15N_normal_sections.txt`, audit `Verification/DeligneZ15NormalSectionsAudit.lean`):
  compiled `RequestProject/Deligne/FRR/ZNormalSections.lean` (`frrZ_ufd_isInteger_of_local`, `frrZ_exists_section_of_stalks`);
  adapter `docs/consumer_patches/FaltingsZetaDivisorSectionsReverse.lean`: `frrZ_mem_stalk_of_ord_nonneg` (FRR's UFD stalk and
  `frrCanonical_heightOne_point`), `frrZ_mem_L_of_effective`, **`frrZ_mem_L_iff`**: f ∈ L(φ_D) ↔ D + div f ≥ 0 (f ≠ 0).
  So (iii) holds integrally: H⁰(X, O(D)) ≃+ L(φ_D) = {0} ∪ {f : D + div f ≥ 0}, with H⁰(D)·H⁰(E) → H⁰(D + E).
- Open, exact: K-linearity of `frrZHR0Equiv` and the
  passage K ⊗_{O_K} (−) to the generic fibre (clearing vertical poles by a ∈ O_K); (iv) K'/K with X(K') ≠ ∅ + flat base change
  of `originalHRRank`; (v) `hK`, `hres` for the valuation of a K'-point. With (iii)-reverse, (iv), (v), `hmul` is compiled
  `frrVal_finrank_add_le_mul`. (i) not touched (A06).

## wF1 · handoff (session 8, 2026-10-31)

Done: Z15V (compiled ZChartSections, ZDivisorVanishing; adapter FaltingsZetaH0NegativeDegree with (ii)
`faltingsZetaH0_eq_zero_of_degree_neg` and (iii) forward + multiplication), Z15N (compiled ZNormalSections; adapter
FaltingsZetaDivisorSectionsReverse with (iii) reverse, `frrZ_mem_L_iff`), FRR's discharge shape `frrZetaFacts_of` in
FaltingsZetaGenericCurveFactsReduction (inputs left: `hdual` = A06, `hmul`). All three adapters are uncompiled (FRR closure
too big here); the FRR names they use were read at 1b7722d70 (FaltingsCanonicalCartier{Points,Order,KrullStep,DivisorChart,
Proof}, FaltingsRRPublicNamesUnfold, FaltingsArakelovPrincipal, FaltingsRRFibreDivisor).
Next, in order: (a) K-linearity of `frrZHR0Equiv` (base action on `HR` vs multiplication by `germ(φb r)`; through
`H0AddEquiv` = `Ext.addEquiv₀` this needs naturality of `H0AddEquiv` in the sheaf map `baseAct`), then
K ⊗_{O_K} H⁰(X, O(D)) ≅ {f : (D + div f)_hor ≥ 0} (clear vertical poles by a ∈ O_K; needs ord_q(a) for vertical q);
(b) (iv) K'/K with X(K') ≠ ∅ + flat base change of `originalHRRank` (FaltingsRRBaseChangeFinrank.lean); (c) (v) `hK`, `hres`
at a K'-point; then `hmul` = compiled `frrVal_finrank_add_le_mul`.

## wF1 · Z15 session 9 (2026-10-31): (iii) on X_K

- Compiled (milestone Z15G, receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_Z15G_generic_sections.txt`, audit
  `Verification/DeligneZ15GenericSectionsAudit.lean`), namespace `ArithCoh.Deligne.FRR`:
  - `ZGenericSections.lean`: **`frrZHR0Equiv_smul`** (O_K-compatibility: `frrZHR0Equiv (r • x) = germ(φb r) · frrZHR0Equiv x`),
    `frrZRatSubmodule` (L(φ) as an R-submodule of K(X), R acting by `hA : algebraMap r = germ(φb r)`), `frrZHR0LinearEquiv`
    (`HR φb F 0 ≃ₗ[R] L(φ)`), **`frrZGenericH0Equiv`** (`K ⊗[R] HR φb F 0 ≃ₗ[K] K·L(φ)`), `frrZ_finrank_generic`.
  - `ZTensorSpan.lean`: `frrZTensorSpanEquiv` (K ⊗_R M ≃ₗ[K] K·M for M ⊆ F), `frrZ_mem_span_iff` (y ∈ K·M ↔ ∃ r ≠ 0, r y ∈ M).
  - `ZClearVertical.lean`: **`frrZ_clear_vertical`** (δ multiplicative, T effective submonoid, every non-horizontal prime a zero of
    some t ∈ T ⇒ d ≥ 0 at horizontal primes gives t ∈ T with d + δ t ≥ 0).
- Adapter (uncompiled, FRR names) `docs/consumer_patches/FaltingsZetaGenericSections.lean`: O_K and K act on K(X) by FRR's
  `actualRRConst` (`IsFractionRing.lift`), `frrZ_const_eq_germ` (hA, rfl), `frrZ_H0Generic` (`K ⊗_{O_K} H⁰(X, O(D)) ≃ₗ[K] K·L(φ_D)`),
  **`frrZ_mem_generic_iff`**: f ≠ 0 ⇒ (f ∈ K·L(φ_D) ↔ ∀ q, (C.f q).asIdeal = ⊥ → 0 ≤ D q + ord_q f), using FRR's
  `actualRRConstOrd_pos` (vertical q: b ∈ (C.f q).asIdeal \ 0 has ord_q b ≥ 1) and `actualRRFiniteOrdDivisor_const_horizontal`;
  **`faltingsZetaH0_eq_finrank_generic`**: `faltingsZetaH0 D = finrank_K K·L(φ_D)`. So h⁰(D) is the K-dimension of the K-subspace
  {0} ∪ {f : (D + div f)_hor ≥ 0} of K(X), and (with `frrZRatSpace_mul`) K·L(D)·K·L(E) ⊆ K·L(D + E).
- Compiled (milestone Z15B, receipt `RECEIPT_2026-10-31_Z15B_basechange_product.txt`, audit
  `Verification/DeligneZ15BaseChangeProductAudit.lean`) `ZBaseChangeProduct.lean`: `frrZBC V = K'·V ⊆ F'`, `frrZBC_finrank`
  (= dim_K V when `K' ⊗_K F ↪ F'`, i.e. `hdisj : Injective (ι.liftBaseChange K')`), `frrZBC_mul`, **`frrZ_finrank_add_le_mul_of_baseChange`**
  (the product inequality over K from a K'-rational place of F', via compiled `frrVal_finrank_add_le_mul` over K').
- Adapter (uncompiled) `docs/consumer_patches/FaltingsZetaProductInequality.lean`: `frrZLK d = K·L(φ_D)`, `frrZLK_mul_le`
  (K·L(D)·K·L(E) ≤ K·L(D+E), common cover of `frrZ_divisorSheaf_mul`), **`frrZ_hmul_of_rationalPlace`**: FRR's exact `hmul` from
  (K', F', `hdisj`, v, `hK`, `hres`) and `hfin : ∀ d, Module.Finite K (K ⊗[𝓞 K] FaltingsZetaH0Lattice d)`.
  Route note: base change of H⁰ itself (`originalHRRank` of X_{K'}) is NOT needed: h⁰ is computed on X_K inside K(X) by (iii),
  and only the function field is base-changed (dimension of K-subspaces is preserved by `frrZBC_finrank`).
- FRR's compiled Z15 adapters (gifted-allen 66c7f01f3) mirrored into our consumer_patches (f7aaebbad); new adapters use the
  same conventions (`RR.`-qualified `actualRR*` names, explicit frame arguments).

## wF1 · handoff (session 9, 2026-10-31)

Done (pushed to `codex/mumford-branch`): Z15G (b23a4bfab), adapter mirror (f7aaebbad), Z15B (this commit). See § session 9 above.
Open, exact, to remove `hmul` from `frrZetaFacts_of` on FRR's surface — the inputs of `frrZ_hmul_of_rationalPlace`:
(iv-a) a closed point x of X_K (X_K = `genericFibre C` nonempty: flat + surjective onto Spec O_K, or the generic point of X
  specializes in the fibre) with K' := κ(x) finite over K (X_K locally of finite type over K — pullback of the projective C.f —
  then Mathlib's Jacobson/Nullstellensatz `finite_of_finite_type_of_isJacobsonRing` on an affine chart); X(K') ∋ `fromSpecResidueField`.
(iv-b) `hdisj`: K' ⊗_K K(X) ↪ F' for a field F': take F' := K(X) ⊗_K K' itself, which is a field iff X_K is geometrically
  integral at the generic point (from `hGI` + `hSmooth` ⇒ geometrically reduced); then `hdisj` is `liftBaseChange` of the identity
  (injective by definition). Needs: (K(X) ⊗_K K' is a domain, finite over K(X) ⇒ field) from `hGI`, `hSmooth`.
(v) v on F' = K'(X_{K'}): the order at the K'-rational point x' of X_{K'} lying over x (the diagonal point of x ⊗ κ(x)); O_{X_{K'},x'}
  is a DVR (smooth of relative dimension 1 at a rational point ⇒ regular local of dimension 1) with residue field K', so `hK`
  (constants are units) and `hres` (residue field K': f/g is a unit u, u ≡ c mod m) hold. The `hres` step is the compiled
  pattern of `frrVal`; what is missing is the identification of F' with Frac O_{X_{K'},x'}.
(vi) `hfin`: K ⊗_{O_K} H⁰(X, O(D)) finite-dimensional (only D = κ is used). Not proved on either tree (FRR carries
  `Module.Finite (𝓞 K) (HR …)` as hypotheses in BaseLinear/OKModel, OKDuality). Route: coherence of O(D) + properness of C.f.
`hdual` (A06) untouched. h0_unit, (ii), (iii) (integral and on X_K) are done.

## wF1 · Z15 session 10 (2026-10-31): (v) the K'-rational place

- FRR's compiled fixes (gifted-allen 386f4d49b) mirrored: `include hdim in` (GenericSections), `change … at h` and
  `unfold frrZLK at key hle` (ProductInequality); our copies are byte-identical to FRR's (069dd6f25).
- (iv-a) and (vi) are FRR's own (rr/FaltingsZetaProductInputs.lean: `genericFibre_exists_closedPoint_finite`, `frrZ_hfin`,
  `frrZ_hmul_of_rationalPlace_fin`); our duplicate was dropped before pushing.
- Compiled (milestone Z15D, receipt `RECEIPT_2026-10-31_Z15D_rational_place.txt`, audit `Verification/DeligneZ15RationalPlaceAudit.lean`),
  namespace `ArithCoh.Deligne.FRR`:
  - `ZResidueTensor.lean`: `frrZResφ π : O ⊗_K K' → K'` (o ⊗ c ↦ π(o)c), `frrZ_tensor_eq_aeval` (K' = K[α] ⇒ every element is
    p(1 ⊗ α), p ∈ O[X]), `frrZ_taylor`, `frrZ_eval_sub`.
  - `ZDVRPlace.lean`: `frrZNeg`/`frrZAddOf` (ℤᵐ⁰-valuation → `AddValuation _ (WithTop ℤ)`), `frrZDVRVal O F` (order of a DVR on
    F = Frac O), `frrZDVRVal_const` (`hK`), **`frrZDVRVal_rational`** (`hres` from O = j(K') + 𝔪).
  - `ZResidueLocal.lean`: O'' = `frrZResLoc π` = (O ⊗_K K')_{ker φ}; **`frrZResLoc_maximalIdeal`** (𝔪 = t·O''),
    **`frrZResLoc_isDVR`** (given `IsDomain (O ⊗_K K')`), **`frrZResLoc_residue`** (residue field K').
  - `ZRationalPlace.lean`: **`frrZ_rationalPlace`**: ι : O ⊗_K K' ↪ F' (field, every z = ι r / ι o, o ∈ O∖0) ⇒ ∃ v with
    v(ι(1 ⊗ c)) = 0 (c ≠ 0) and v f = v g ⇒ ∃ c, v f < v(f − ι(1 ⊗ c) g). This is (v) with O = O_{X_K,x} (a DVR: x closed on the
    regular curve X_K, i.e. the stalk of C.X at a horizontal height-one point), K' = κ(x), F' = K(X) ⊗_K K'.
  Smoothness is not needed for (v): the regularity of O'' comes from O being a DVR and K'/K separable (char 0).
- Compiled (milestone Z15E, receipt `RECEIPT_2026-10-31_Z15E_product_of_dvr.txt`, audit `Verification/DeligneZ15ProductOfDVRAudit.lean`)
  `ZProductOfDVR.lean`: `frrZι : O ⊗_K K' → F ⊗_K K'` (injective, generating), **`frrZ_finrank_add_le_mul_of_dvr`** (the product
  inequality over K from a DVR O of F = Frac O with residue map onto K', given `IsDomain (F ⊗_K K')`).
- Adapter (uncompiled) `docs/consumer_patches/FaltingsZetaProductOfDVR.lean`: **`frrZ_hmul_of_dvr`**: FRR's `hmul` from a DVR
  `O` with `K ⊆ O ⊆ K(X) = Frac O` (`IsScalarTower K O K(X)` for `frrZConstAlgebraK`), `π : O ↠ K'` (K' finite over K; separability
  is inferred from char 0) and `IsDomain (K(X) ⊗_K K')`; `hfin` is FRR's `frrZ_hfin`.

## wF1 · handoff (session 10, 2026-10-31)

Done (pushed): mirror of FRR's adapter fixes (069dd6f25), Z15D (v) `frrZ_rationalPlace`, Z15E `frrZ_finrank_add_le_mul_of_dvr` +
adapter `frrZ_hmul_of_dvr`. Open, exact, to instantiate `frrZ_hmul_of_dvr` on FRR's surface:
(a) the DVR. x := the closed point of `genericFibre_exists_closedPoint_finite`, P := `genericFibreι C x` ∈ C.X. Needed:
  O := `C.X.presheaf.stalk P` is a DVR (dimension 1: P lies over the generic point of Spec O_K and x is closed in X_K, so the
  closure of P is a horizontal curve; with `hregular` spanFinrank 𝔪 = 1, so 𝔪 is principal: Mathlib TFAE item 4);
  `Algebra O C.X.functionField` = `germToFunctionField`, `IsFractionRing` (Mathlib `functionField_isFractionRing_of_affine` on an
  affine chart, or FRR's `frrCanonical*` stalk lemmas); `Algebra K O` with `IsScalarTower K O K(X)` (O_K ∖ 0 are units in O since P
  is horizontal; the same `IsFractionRing.lift` as `actualRRConst`); π : O ↠ K' := κ(x): the residue field of C.X at P is κ(x)
  (the stalk map of `genericFibreι` at x is an iso: X_K → X is a localization; Mathlib has no direct lemma), as a K-algebra map
  compatible with the φ of `genericFibre_exists_closedPoint_finite`.
(b) (iv-b) `IsDomain (K(X) ⊗_K K')`. Route: K(X) = κ(η) for the generic point η of X_K (same localization identification as in
  (a), at the generic point); X_{K'} := genericFibre ×_K Spec K' is irreducible by `hGI` (Mathlib `GeometricallyIrreducible`
  definition applied to `Spec K' → Spec K`); the points of X_{K'} over η are the primes of κ(η) ⊗_K K' (Mathlib
  `Scheme.Pullback.carrierEquiv`), they are pairwise incomparable (zero-dimensional fibre) and each is a specialization of the
  generic point of X_{K'}, so κ(η) ⊗_K K' has exactly one prime; it is reduced (K'/K separable, `Algebra.IsSeparable` ⇒
  `IsReduced (F ⊗_K K')`), hence a field. `hSmooth` is not needed for (v) (regularity of O'' comes from O being a DVR).
`hdual` (A06) untouched.

## wF1 · Z15 session 11 (2026-10-31): (a) the DVR and (b) (iv-b), `hmul` from `hGI`

- Coordinator relay: FRR confirmed wF1 does both (a) and (b).
- Compiled (milestone Z15F, receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_Z15F_closed_point_product.txt`, audit
  `Verification/DeligneZ15ClosedPointProductAudit.lean`), namespace `ArithCoh.Deligne.FRR`, Mathlib only. Setting: `R` a domain,
  `K = Frac R`, `f : X ⟶ Spec R`, `frrZGenBase K = Spec.map (algebraMap R K)`, `frrZGenFib K f = pullback f (frrZGenBase K)` (FRR's
  `genericFibre C` for `R = 𝓞 K`, `f = C.f`), `frrZGenFibι K f = pullback.fst` (FRR's `genericFibreι C`).
  - `ZPreimmersionStalk.lean` (the general fibre-inclusion lemma): `frrZ_residueFieldMap_bijective`/`_isIso` (surjective on stalks,
    e.g. any preimmersion such as `f.fiberι s` or `X_K → X`, ⇒ `κ(g x) ≅ κ(x)`), `frrZ_stalkMap_bijective`/`_isIso` (+ flat ⇒
    `O_{Y,g x} ≅ O_{X,x}`: a flat local surjection is faithfully flat, so injective).
  - `ZGenericFibre.lean`: `frrZGenBase` is a flat preimmersion (localization), so `X_K → X` is one; `frrZ_genericFibre_range`
    (image `f⁻¹(⊥)`), `frrZ_fiber_two_points`, **`frrZ_genericFibre_closed_ne_generic`** (closed `x` ⇒ `ι x` not generic, using
    `dim f.fiber ⊥ = 1`).
  - `ZStalkDVR.lean`: `frrZ_stalk_dim_add_one_le` (FRR's `arakelovStalk_dim_add_one_le` proof, new name), `frrZ_exists_specialization`
    (universally closed over a non-field), `frrZ_isDVR_of_regular_dim_one` (`spanFinrank 𝔪 = dim = 1` ⇒ 𝔪 principal ⇒ DVR, Mathlib
    TFAE), **`frrZ_stalk_isDVR`**.
  - `ZGenericFibreResidue.lean`: `frrZBaseGerm f y` (= FRR's `germ ⊤ y (actualRRBaseConst C ·)`, definitionally),
    `frrZBaseGerm_isUnit_iff`, `frrZStalkK` (`K → O_{X,y}`, `y` over `⊥`), **`frrZStalkK_isScalarTower`** (with
    `IsFractionRing.lift c` on the function field: FRR's `frrZConstAlgebraK` for `c = actualRRConst C`), `frrZ_fromSpecStalk_comp`,
    **`frrZ_residue_compat`**, **`frrZ_residueFieldMap_stalkK`**, **`frrZResidueAlgEquiv : κ(ι x) ≃ₐ[K] κ(x)`** (`K` on `κ(x)` by the
    `φ` of `genericFibre_exists_closedPoint_finite`), `frrZ_residue_finite`.
  - `ZGeomIrredPoint.lean`: `frrZ_isDomain_of_unique_prime` (`K'/K` finite separable: `F ⊗_K K'` reduced via
    `FormallyUnramified.base_change` + `isReduced_of_field`; one prime ⇒ it is the nilradical `0`),
    **`frrZ_genericResidue_unique_prime`** (`Y ×_K K'` irreducible ⇒ `κ(η_Y) ⊗_K K'` has one prime: `Spec(κ(η) ⊗ K') ≅
    Spec κ(η) ×_Y (Y ×_K K')` embeds over `η`; the generic point lies over `η` and specialises to every such point; Artinian primes are
    maximal).
  - `ZGenericPointField.lean`: `frrZ_genericFibre_generic` (`ι η_{X_K} = η_X`), **`frrZFunctionFieldResidue : K(X) ≃ₐ[K] κ(η_{X_K})`**,
    **`frrZ_functionField_tensor_isDomain`** ((iv-b)).
  - `ZClosedPointProduct.lean`: **`frrZ_genericFibre_closedPoint_isDVR`** ((a)), **`frrZ_finrank_add_le_mul_of_closedPoint`** (the
    product inequality in `K(X)` from a closed point of `X_K`; all DVR/tower/finite/separable/domain instances are built inside).
- Adapter (uncompiled) `docs/consumer_patches/FaltingsZetaProductOfClosedPoint.lean`: **`frrZ_hmul_of_closedPoint`**: FRR's exact
  `hmul` from `hGI : GeometricallyIrreducible (genericFibreMap C)` alone (instantiation `R = 𝓞 K`, `f = C.f`,
  `c = RR.actualRRConst C`, `hcb = RR.actualRRConst_eq_algebraMap`, `x, φ` from `genericFibre_exists_closedPoint_finite`,
  `originalProjectiveCurve_isLocallyNoetherian`, `C.proper`, `C.relDimOne`, `RingOfIntegers.not_isField`; `hfin` = `frrZ_hfin`);
  **`frrZetaFacts_of_dual`**: `FaltingsZetaGenericCurveFacts C hregular hdim` from `σ, hSmooth, hGI, κ, hdual`.
  `FaltingsZetaProductOfDVR.lean` stays valid but is superseded (no DVR/domain inputs left).

## wF1 · handoff (session 11, 2026-10-31)

Done (pushed): Z15F, see § session 11. Z15's `hmul` has no remaining input beyond `hGI` (already an argument of `frrZetaFacts_of`).
Open, exact:
- FRR to compile `docs/consumer_patches/FaltingsZetaProductOfClosedPoint.lean` (imports their `FaltingsZetaProductInputs`,
  `FaltingsZetaGenericCurveFactsReduction` and our compiled `RequestProject.Deligne.FRR.ZClosedPointProduct`). Points to watch, if
  elaboration differs: the `letI` in the type of `frrZ_finrank_add_le_mul_of_closedPoint` must unify with the local instance
  `frrZConstAlgebraK` (same term `(IsFractionRing.lift (RR.actualRRConst_injective C)).toAlgebra`); `hcb` relies on
  `germ ⊤ y trivial (actualRRBaseConst C r)` ≡ `frrZBaseGerm C.f y r` (both `(ΓSpecIso.inv ≫ C.f.appTop ≫ germ).hom r`); the
  `genericFibre C` / `genericBaseMap K` / `genericFibreMap C` names unfold to `frrZGenFib K C.f` / `frrZGenBase K` / `pullback.snd`.
- `hdual` (A06, all-D duality) untouched; with it `frrZetaFacts_of_dual` closes `FaltingsZetaGenericCurveFacts`.

## wF2 · A02G (2026-10-31): A02 at genus one, the section `s`/`heff` of `faltingsTheorem7a_of_section`

Target: `faltingsTheorem7a_of_section` (rr/FaltingsDeligneA02C01Imports.lean:230 on gifted-allen) takes
`s : X.C₀.X.functionFieldˣ` and `heff : ∀ p horizontal, 0 ≤ K.1 p + ord_p s` (K = `frrCanonicalOmegaRel`).
- Compiled (milestone A02G, receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_A02G_genus_one_section.txt`, audit
  `Verification/DeligneA02GAudit.lean`, standard axioms), `RequestProject/Deligne/FRR/A02GenusOne.lean`, Mathlib only:
  `frrA02G_finrank_tower` (finrank_A (A ⊗_R M) = finrank_K (K ⊗_R M), R → K → A, K, A fields; `cancelBaseChange` +
  `finrank_baseChange`), `frrA02G_genus_eq_one` (deg K = 2g − 2 and deg K = 0 ⇒ g = 1), `frrA02G_horizontal_of_effective`.
- Adapter (uncompiled, FRR names at gifted-allen a68839cb9) `docs/consumer_patches/FaltingsA02GenusOneSection.lean`:
  - `Zeta.frrZ_exists_effective_of_h0_ne_zero d h0 : ∃ f, 0 ≤ d + div f` (the positive form of the proof of
    `faltingsZetaH0_eq_zero_of_degree_neg`: nonzero class of H⁰(X, O(D)) ↦ f ∈ L(φ_D) ↦ `frrZ_mem_L_effective`).
  - `faltingsA02_canonical_h0_eq_genus X σ : faltingsZetaH0 K.1 = finrank_K H¹(X_K, O)`, the chain
    `faltingsZetaH0 K.1 = originalHRRank O(K) 0` (`includeFinite K.1 = K` by `frrCanonicalOmegaRel_infinite`)
    `= originalHRRank ω 0` (`RR.arakelovPrincipal_originalHRRank_iso`, `frrCanonicalEOmega`)
    `= finrank_ℂ (ℂ ⊗_{𝓞_K} H⁰(X, ω))` (`frrA02G_finrank_tower`) `= finrank_ℂ H⁰(X_σ, ω_σ)` (`arithmeticPointH0`,
    `omegaAdj_locallyRankOne`) `= finrank_ℂ H¹(X_σ, O)` (A06 `arakelovAlgebraicSerreDualityRank_proof X.C σ X.smooth
    (omegaAdjKaehlerIso X.C σ X.smooth)`) `= finrank_K H¹(X_K, O)` (`originalArithmeticUnitComplexH1_finrank`).
    Route per FRR's pointers: no X_σ-vs-X_K comparison was built; the H⁰ sibling of `arithmeticPointH1` is `arithmeticPointH0`.
  - `faltingsA02_genericGenus_eq_one N X hgen : finrank_K H¹(X_K, O) = 1` (`faltingsA02_canonical_degree_zero` + FRR's
    `actualRRCanonicalDegree_from_existingS3B` at `w = arbitrary`); `faltingsA02_canonical_h0_eq_one`.
  - **`faltingsA02_exists_canonical_section N X hgen`**: FRR's `s`, `heff` (D + div s ≥ 0 even at every prime).
  - **`faltingsTheorem7a_genusOne N X hmin hgen hM5b : ⟨K, K⟩ = 0`**.
- Points to watch when FRR compiles: `exact h0` in `faltingsA02_genericGenus_eq_one` relies on `Finsupp.sum` ≡ `∑ p ∈ support`
  and `RR.primeGenericDegree` ≡ the private `actualRRPrimeGenericDegree` (the same defeq FRR's `faltingsModuliHasGenus_of_genus`
  uses through `congr 1`); `Prod.ext rfl (frrCanonicalOmegaRel_infinite …).symm` for `includeFinite K.1 = K`; the `letI` algebra
  pattern for `𝓞_K → K → ℂ` is the one of `originalHRPointBasis` (checked in the audit `example`).
- Open for row A02 at genus one: nothing on our side beyond FRR compiling the adapter. Theorem 7(a) still needs FRR's M5b (`hM5b`).

## wF2 · handoff (A02G, 2026-10-31)

Done: A02G (this section). Open, exact: FRR to compile `docs/consumer_patches/FaltingsA02GenusOneSection.lean` (imports their
`FaltingsDeligneA02C01Imports`, `FaltingsZetaH0NegativeDegree`, `FaltingsArakelovPrincipal`, `FaltingsRRActualCanonicalDegree`,
`FaltingsOriginalGenericGenus03`, `FaltingsRiemannRochBaseChange`, `FaltingsCanonicalCartierRiemannRoch`, `FaltingsRRActualGlobalIso`,
our `RequestProject.Deligne.ChartXSigma` (A06, byte-identical on gifted-allen) and compiled `RequestProject.Deligne.FRR.A02GenusOne`).
M5b (`hM5b`) is FRR's.
## wF1 · Z15 session 12 (2026-10-31): `hdual`, the algebraic core (duality for every lattice bundle `O(D)`)

Field check: `hdual` (`faltingsZetaH1 d = faltingsZetaH0 (κ − d)`) is `dim_K` of `K ⊗_{O_K} HR(X, O(D), q)`, i.e. it lives on the
generic fibre `X_K` over the number field `K`, not on `X_σ`. A06's route (Kähler differentials, `chartKaehlerDual`) needs `k`
algebraically closed of characteristic 0, so it does not apply on `X_K` directly. The route taken here needs neither: `κ` only has
to be SOME divisor, and the dual lattice of `O(D)` is described by the trace `Tr_{K(X)/K(x)}`, so no differentials are used at all
(`O(κ)|U₀` = inverse different of `Γ(U₀)` over `K[x]`, `O(κ)|U₁ = x⁻²·` inverse different over `K[y]`, i.e. `κ = div(dx)`).
- Compiled (milestone Z15L, receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_Z15L_dual_lattice.txt`, audit
  `Verification/DeligneZ15DualLatticeAudit.lean`, standard axioms), namespace `ArithCoh.Deligne.FRR`, over ANY field `k`:
  - `ZDualP1Mod.lean`: `zdEv` (`Hom_S(M, S) ≃ S^r`), `zdS0`/`zdS1` (restrictions of `Hom(E, ω_{ℙ¹})`: extension of scalars, and
    `dy ↦ x⁻² dx`), `zdS0_apply`, `zdS1_apply`, `zdS0_unique`, `zdS1_unique`, `zd_span_r1`, `zd_cech_iso`, `zd_dual_cech_iso`,
    **`zd_finrank_h1_eq_h0_dual`**, `zd_finrank_h0_eq_h1_dual`: `h¹(E) = h⁰(Hom(E, ω_{ℙ¹}))` for a rank-`r` bundle on `ℙ¹_k` given by
    chart modules over `k[x]`, `k[y]`, `k[x^±]` (D4d-1's `p1BundleData`).
  - `ZDualTrace.lean` (Mathlib only): **`zd_traceDual_mul`** (`(I·M)ᵛ = J·Mᵛ` if `I·J = 1`), `zdTrHom`, **`zdTrHom_bijective`**,
    `zdTrEquiv` (`Mᵛ ≃ₗ[A] Hom_A(M, A)`, `y ↦ (m ↦ Tr(y m))`, for `M` the `A`-span of a `K`-basis, `L/K` finite separable).
  - `ZDualLattice.lean`: `zdφ0 = aeval x`, `zdφ1 = aeval x⁻¹`, `zdφ01` (`T ↦ x`), injective for `x` transcendental; `zdLat φ a = Σ S·aᵢ`,
    `zdLatEquiv`, `zdLatCech` (Čech complex with inclusions in `F`), **`zd_lat_isQIso`** (it is `cech2 iA (rB g)`).
  - `ZDualLatticeSerre.lean`: `zdDual1 = x⁻²·b₁^∨`, `zd_b0_eq`, **`zd_dual_transition`** (the dual bundle is glued by `dualM g′`),
    **`zd_lattice_h1_eq_h0_dual`**, `zd_lattice_h0_eq_h1_dual`.
  - `ZDualLatticeTrace.lean`: **`zd_mem_lat_traceDual_iff`** (`Σ S·b^∨ = {z : Tr(z·Σ S·b) ⊆ S}`), **`zd_mem_lat_dual1_iff`**
    (`Σ k[y]·x⁻²b₁^∨ = {z : Tr(x² z·Σ k[y]b₁) ⊆ k[y]}`).
- Adapter (uncompiled) `docs/consumer_patches/FaltingsZetaDualLattice.lean`: **`frrZ_hdual_of_latticeModel`** (FRR's exact `hdual` from
  `hx : Transcendental K x` and, per divisor `d`, a lattice model with the comparisons `hD1`, `hD0`), `frrZetaFacts_of_latticeModel`.
- Compiled (milestone Z15M, receipt `RECEIPT_2026-10-31_Z15M_lattice_model.txt`, audit `Verification/DeligneZ15LatticeModelAudit.lean`):
  - `ZDualLatticeBasis.lean`: `zd_coord_unique`, **`zd_exists_glue`** (`Σ k[x^±]b₀ = Σ k[x^±]b₁` ⇒ `b₁ = b₀·g`, `g g′ = g′ g = 1`),
    `zd_mem_lat_iff_span`, **`zd_exists_lattice_basis`** (`S` a PID, `E = Frac S` via `φ` (`hfrac`): a finitely generated `S`-lattice
    spanning `F` over `E` is `Σ S·bᵢ` for an `E`-basis `b`).
  - `ZDualLatticeModel.lean`: `zdφ01_inv`, `zd_laurent_split`, **`zd_mem_lat01_iff`** (`Σ k[x^±]w = ⋃ₙ x⁻ⁿΣ k[x]w`),
    **`zd_mem_lat01_iff_inv`** (`= ⋃ₙ xⁿΣ k[y]w`), `zd_hfrac_inv`, **`zd_lattice_model_exists`** (from generators `a₀`, `a₁` of `I₀` over
    `k[x]`, `I₁` over `k[y]`, each spanning `F` over `E`, with `⋃ x⁻ⁿI₀ = ⋃ xⁿI₁`: `E`-bases `b₀`, `b₁` with `Σ k[x]b₀ = I₀`,
    `Σ k[y]b₁ = I₁`, a gluing `g`, and `h¹(I) = h⁰(Iᵛ)`).
  - Adapter: **`frrZ_hdual_of_sections`** (its proof term was type-checked against a mock with abstract `H1`, `H0` in place of FRR's
    `faltingsZetaH1`, `faltingsZetaH0`).
- A06's `P1CoverSerreRank` was checked as an alternative: it covers only chart-trivial `L_t` and needs `OmegaData` (`ω` chart-trivial),
  which A06 itself records as false in general; `zd_lattice_h1_eq_h0_dual` replaces it for arbitrary `O(D)`.

## wF1 · handoff (session 12, 2026-10-31)

Done: Z15L, Z15M (compiled, see § session 12). `hdual` is NOT yet discharged on FRR's surface. Exact remaining inputs of
`frrZ_hdual_of_sections` (Z15M removed the bases/gluing from (R2)), in order (all on `X_K`, `k = K`, `F = K(X)` with `frrZConstAlgebraK`):
(R1) Two affine charts. `x ∈ K(X)` non-constant (transcendental over `K`), `U₀ := X_K ∖ (poles of x)`, `U₁ := X_K ∖ (zeros of x)`
  affine with `Γ(U₀) ⊇ K[x]`, `Γ(U₁) ⊇ K[x⁻¹]` FINITE, and `U₀ ∩ U₁ = D(x) = D(x⁻¹)`. A06's `ChartFinite` (`A06.CF.finite_of_cover`,
  any field, valuative criterion) gives finiteness from a `SchemeP1Chart`; a chart of `X_K` itself is needed (A06 M13's `XC.chart` is on
  `X_σ`; its ProjChart/FormAvoid/DimOne construction is over ℂ: check whether `FormAvoid` uses only an infinite field — `K` is infinite).
  Take `E := K(x) ⊆ F`; `F/E` is finite (`[F : K(x)] = [Γ(U₀) : K[x]]`) and separable (char 0).
(R2) Lattices. The algebra is done (`zd_lattice_model_exists`: freeness, `E`-bases, gluing matrix). Still needed, for each `d`,
  with `I₀ := Γ(U₀, O(D))`, `I₁ := Γ(U₁, O(D))` inside `F` (session 8/9: `frrZ_mem_L_iff`, `frrZ_mem_generic_iff`): finitely many
  generators over `K[x]` (resp. `K[y]`): `I₀` is a fractional ideal of the finite `K[x]`-algebra `Γ(U₀)`, so `I₀ ⊆ s⁻¹Γ(U₀)` for some
  `s ≠ 0` and Noetherianity gives generators; `E·I₀ = F` (`I₀ ≠ 0` and `F = E·Γ(U₀)`); `hglue` (`⋃ x⁻ⁿI₀ = ⋃ xⁿI₁ = Γ(U₀ ∩ U₁, O(D))`,
  orders at the closed points of `U₀ ∩ U₁`); `hfrac` (`E = K(x)`).
(R3) `hD1`: `faltingsZetaH1 d = dim_K (I₀₁ / (I₀ + I₁))`. Needs (a) flat base change `K ⊗_{O_K} HR(X, O(D), 1) ≅ H¹(X_K, O(D)_K)`
  (FRR's `FaltingsRRBaseChangeFinrank.lean` consumer patch is the place) and (b) `H¹ = Čech` on the affine cover `{U₀, U₁}` of `X_K`
  (A06's `TwoChartHR.hr1Equiv`, which takes affine vanishing `affine_vanishing_H1` and `ChartSections`); or directly on `X` with a cover
  of `X` whose generic fibres are `U₀`, `U₁` and the localization `K ⊗ −`.
(R4) `hD0` and the choice of `κ`: `κ := div(dx)`, i.e. the divisor with `O(κ)|_{U₀} = Γ(U₀)ᵛ` (trace dual over `K[x]`, an invertible
  fractional ideal of the Dedekind ring `Γ(U₀)`: Mathlib `FractionalIdeal.dual`, `dual_eq_mul_inv`) and `O(κ)|_{U₁} = x⁻²·Γ(U₁)ᵛ`;
  these agree on `U₀ ∩ U₁` by `zd_dual_transition` at `D = 0`. Then chartwise `I₀ᵛ = I₀⁻¹·Γ(U₀)ᵛ = Γ(U₀, O(κ − D))`
  (`zd_traceDual_mul`, `zd_mem_lat_traceDual_iff`), so `H⁰(dual lattice) = Γ(U₀, O(κ−D)) ∩ Γ(U₁, O(κ−D)) = {f : (κ − D + div f)_hor ≥ 0}`,
  which is `faltingsZetaH0 (κ − d)` by session 9's `faltingsZetaH0_eq_finrank_generic`. To be proved: `κ` is an FRR divisor
  (`RR.Prime C →₀ ℤ`, horizontal part = closed points of `X_K` with the orders of `Γ(Uᵢ)ᵛ`; vertical part arbitrary, e.g. 0, since
  `faltingsZetaH0` only sees the horizontal part), and the valuation description of `Iᵛ` at each closed point (fractional ideal of a
  Dedekind domain ↔ its orders, `FractionalIdeal` + `IsDedekindDomain.HeightOneSpectrum.intValuation`).
`hmul`, `h0_unit` and (ii)/(iii) are done (sessions 8–11); with (R1)–(R4), `frrZ_hdual_of_sections` gives `hdual` and
`frrZetaFacts_of_dual` closes `FaltingsZetaGenericCurveFacts`. The hardest remaining item is (R3) (derived `H¹` over `O_K` vs two-chart
Čech `H¹` on `X_K`); (R1) and (R4) are geometry of the curve `X_K` over a field; nothing in (R1)–(R4) needs `ℂ`, Kähler differentials
or A06's `X_σ`.

## wF1 · Z15 session 13 (2026-10-31): route evaluation for `hdual`; (R1) the chart of `X_K`

**Route evaluation (coordinator/FRR suggestion: check `hdual` on `X_σ` via `arithmeticPointH0/H1`).** Decision: hybrid.
- H⁰ side and all lattices stay on `K(X)` over `K`. Reason: `faltingsZetaH0` is already a `K(X)`-space (session 9
  `faltingsZetaH0_eq_finrank_generic`, `frrZRatSpace`, `frrZGenericH0Equiv`); FRR divisors are horizontal primes of `X` = closed
  points of `X_K`, while on `X_σ` a horizontal prime `P` splits into `[κ(P):K]` points, so items (b)/(c) on `X_σ` would need a
  pullback-divisor theory for `complexLine (RR.divisorSheaf …)` (orders at the points of `X_σ` over `P`) that exists nowhere, and
  `ℂ(X_σ)` would need `X_σ` integral. `zd_lattice_*` (Z15L/M) work over any field, so `k = K`.
- H¹ side through `ℂ` (cheaper than a `K` version): `finrank_K (K ⊗ HR¹) = finrank_ℂ HR(X_σ, L_σ, 1)` is FRR's
  `arithmeticPointH1 C σ L hL` + `frrA02G_finrank_tower` (as in A02G). A `K` analogue of `arithmeticPointH1` would have to rebuild
  FRR's private `arithmeticCechH1`/`complexFibreSheafCechIso`/`directToOriginalComplexH` chain (rr/FaltingsRiemannRochBaseChange.lean);
  the general piece, `RelativeCech.cechComplexIso` (rr/FaltingsOrderedRelativeCechComparison.lean:198), is already general in the
  base map `g : Y ⟶ Spec R` (any affine `V ⊆ Y`), so no new general flat-base-change lemma was built this session.
- A06's Kähler route (c) is not used: it identifies `ω_σ` only, needs `ℂ`, and `κ` is free in `hdual` (any divisor); `κ := div(dx)`
  on `X_K` via the trace dual needs no differentials (session 12).

**A06 M13 over `K` (checked).** `ProjChart` (`PC.chartOfForms`), `ChartFinite` (`CF.finite_of_cover`) and `FormAvoid`
(`CharZero k`) are field-general. `DimOne.finite_primes` is NOT: it needs `res_surj` (residue fields = `k`, Nullstellensatz over
`ℂ`), false on `X_K`. Not needed: the forms of `XC.exists_forms` have no common zero on `X_K` since `X_σ → X_K` is surjective.

- Compiled (milestone Z15N, receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_Z15N_K_chart.txt`, audit
  `Verification/DeligneZ15KChartAudit.lean`), `ZKChart.lean` (imports A06 `ChartXSigma`, no A06 file edited), namespace
  `ArithCoh.Deligne.FRR`: `frrZKEmb` (`X_K → ℙᴺ_{𝓞 K}`, affine), `frrZ_embσ_eq`, `frrZ_complexFibreToGeneric_surjective`,
  `frrZ_sup_eq_top_of_surjective`, **`frrZ_exists_formsK`**, **`frrZKChart C σ hSmooth : SchemeP1Chart (baseHom (genericFibreMap C))`**
  (`U₀ ⊓ U₁ = D(x) = D(y)`, `xy = 1` are fields of the structure), **`frrZKChart_finite0/1`**, `frrZKChartV0/V1` + `_affine`
  (`Vᵢ = X ∩ D₊(ℓᵢ)` on the arithmetic surface), `frrZKChart_U/V` (`Uᵢ = ι⁻¹Vᵢ`), `frrZKChart_complex_sup`.

## wF1 · handoff (session 13, 2026-10-31)

Done: Z15N (R1, the chart of `X_K` and finiteness). `hdual` NOT yet discharged. Exact remaining items, in order (`L = RR.divisorSheaf
C hregular hdim (includeFinite … d)`, `F = K(X)` with `frrZConstAlgebraK`, `Vᵢ = frrZKChartV0/V1`):
(R1') Sections of `X_K` vs `X`: `Γ(X_K, ι⁻¹V) ≅ K ⊗_{𝓞 K} Γ(X, V)` as `K`-algebras for affine `V` (an `Algebra.IsPushout`; FRR's
  pattern is `complexFibreAffine_isPushout`, RequestProject/Jorgenson/OmegaAdjKaehler/{AffineTensor,AffineSections}.lean on
  gifted-allen, for `X_σ`; the `X_K` copy replaces `complexArithmeticBaseMap` by `genericBaseMap`). With it: `A₀ := K·germ(Γ(V₀, O))
  ⊆ F` is finite over `K[x]` (`frrZKChart_finite0`), `x := germ(ℓ₁/ℓ₀) ∈ F` (the chart's `x`), `F = Frac A₀`, `E := K(x)`,
  `[F : E] < ∞`, separable (char 0); `x` transcendental over `K` (else `A₀` finite over `K`, so `F` algebraic over `K`; contradicts
  `trdeg_K F = 1`, e.g. from a DVR `O ⊆ F` with residue field finite over `K` (Z15F `frrZ_genericFibre_closedPoint_isDVR`) whose
  uniformiser is transcendental). `hfrac` (`E = K(x)`) is then by definition of `E` as `IsFractionRing (K[x]) E`.
(R2) For each `d`: `I₀ := K·{f ∈ F : f·φ_D ∈ Γ(V₀, O)}` (the `V₀`-analogue of session 8's `frrZRatSpace`/`frrZChartRatEquiv`, which are stated for `Γ(X, ·)`),
  `I₁` likewise on `V₁`. Finite generation over `K[x]` (resp. `K[y]`): `s·I₀ ⊆ A₀` for a nonzero `s ∈ A₀` (clear the finitely many
  poles of `φ_D` on `V₀`), `A₀` Noetherian over `K[x]`; `span_E I₀ = F` (`I₀ ≠ 0`, `E·A₀ = F`); `hglue`: both sides are `K·Γ(V₀ ∩ V₁, L)`
  inside `F` (`V₀ ∩ V₁ = D(ℓ₁/ℓ₀)` on `V₀`, = `D(ℓ₀/ℓ₁)` on `V₁`; inverting `x` on `Γ(V₀, ·)` is restriction to the basic open).
(R3) `hD1`: `faltingsZetaH1 d = finrank_K (I₀₁ / (I₀ + I₁))`. Chain: `faltingsZetaH1 d = finrank_ℂ HR(X_σ, L_σ, 1)` (FRR
  `arithmeticPointH1 C σ L (RR.divisorSheaf_locallyRankOne …)` + `frrA02G_finrank_tower`, exactly as in
  docs/consumer_patches/FaltingsA02GenusOneSection.lean); `HR(X_σ, L_σ, 1) ≃ coker(Γ(W₀) × Γ(W₁) → Γ(W₀ ⊓ W₁))` for
  `Wᵢ = complexFibreToGeneric⁻¹ Uᵢ` (`frrZKChart_complex_sup`; `TwoChartHR.hr1Equiv` with
  `ArithCoh.ProjectiveFiniteness.affine_Hq_subsingleton_of_isQuasicoherent` for `hU` — `complexLine L` is quasicoherent as a pullback
  of a locally rank-one module — and `ChartSections` built from the next step); `Γ(Wᵢ, L_σ) ≅ ℂ ⊗_{𝓞 K} Γ(Vᵢ, L)` compatibly with
  restriction (FRR `RelativeCech.intersectionTensorEquiv` for `g = complexArithmeticBaseMap`, plus `complexFibreDirectIso` to pass from
  the rectangle `pullback C.f g` to `complexFibre`); finally `ℂ ⊗_{𝓞 K} M = ℂ ⊗_K (K ⊗_{𝓞 K} M)` and `K ⊗_{𝓞 K} Γ(Vᵢ, L) = Iᵢ`
  (localization at `𝓞 K ∖ 0`, sections inside `F`), and `finrank_ℂ (ℂ ⊗_K coker) = finrank_K coker` (flatness of `ℂ/K`).
(R4) `κ := div(dx)` as `RR.Prime C →₀ ℤ`: horizontal part from the orders of the invertible fractional ideals `A₀ᵛ` (trace dual over
  `K[x]`, Mathlib `FractionalIdeal.dual`, `A₀` Dedekind: Noetherian, dim 1, integrally closed by `hregular` at horizontal points via
  Z15F `frrZ_stalk_isDVR`) and `x⁻²·A₁ᵛ` at the closed points of `U₀`, `U₁`; vertical part 0. Then `hD0`:
  `faltingsZetaH0 (κ − d) = finrank_K (I₀ᵛ ∩ x⁻²I₁ᵛ)` via `faltingsZetaH0_eq_finrank_generic` and the chartwise identity
  `Iᵢᵛ = Iᵢ⁻¹·Aᵢᵛ` (`zd_traceDual_mul`, `zd_mem_lat_traceDual_iff`, `zd_mem_lat_dual1_iff`), with membership in `Iᵢ⁻¹Aᵢᵛ` read off
  from orders at the height-one primes of `Aᵢ` (`IsDedekindDomain.HeightOneSpectrum`), which are the horizontal primes meeting `Vᵢ`.
Then `frrZ_hdual_of_sections` (docs/consumer_patches/FaltingsZetaDualLattice.lean) gives `hdual`, and `frrZetaFacts_of_dual` closes
`FaltingsZetaGenericCurveFacts`. No general `𝓞_K → K` flat-base-change lemma was built (A06T3 worker: FRR's
`RelativeCech.cechComplexIso` is already base-map-general). Build note: A06's 231-module `ChartXSigma` closure was not built in
this worktree; its artifacts were copied from the byte-identical `/home/user/wt-a06` build (sources compared file by file).

## wF1 · Z15 session 14 (2026-10-31): (R1') the pushout `Γ(X_K, ι⁻¹V) = K ⊗ Γ(X, V)` and the chart field

- Compiled (milestone Z15P, receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_Z15P_K_pushout.txt`, audit
  `Verification/DeligneZ15KPushoutAudit.lean`, standard axioms), namespace `ArithCoh.Deligne.FRR`:
  - `ZKTensor.lean` (FRR's `AffineTensor`/`AffineSections` for `X_K`, new names): `frrZKScalar` (`𝓞 K → Γ(X, V)`, FRR's
    `affineScalar`), `frrZKScalar_spec`, `frrZK_isPullback`, `frrZK_tensor_isPullback`, **`frrZKTensorIso`**
    (`ι⁻¹V ≅ Spec (K ⊗[𝓞 K] Γ(X, V))`), **`frrZKSectionRingEquiv`** with `_includeLeft` (`c ⊗ 1 ↦` A06's `baseSecHom
    (baseHom (genericFibreMap C))`, abbreviation `frrZKBase`) and `_includeRight` (`1 ⊗ b ↦ ι^♯ b`).
  - `ZKPushout.lean`: **`frrZKSectionAlgEquiv : K ⊗[𝓞 K] Γ(X, V) ≃ₐ[K] Γ(X_K, ι⁻¹V)`**, `_tmul`, `frrZK_scalar_compat`,
    **`frrZK_isPushout`** (`Algebra.IsPushout (𝓞 K) K Γ(X, V) Γ(X_K, ι⁻¹V)`).
  - `ZKSecField.lean` (`X` integral; `K` on `K(X)` by any algebra with `hK : algebraMap K (r) = germ (baseHom C.f r)`, which FRR's
    `frrZConstAlgebraK` satisfies by `IsFractionRing.lift_algebraMap` + `frrZ_const_eq_germ`): `frrZKTensorToF` (`c ⊗ b ↦ c·germ b`),
    **`frrZKTensorToF_injective`** (localization at `𝓞 K ∖ 0`), **`frrZKSecToF : Γ(X_K, ι⁻¹V) →ₐ[K] K(X)`**, `_injective`, `_app`,
    **`frrZKSecToF_range`** (image `= K·germ Γ(X, V)`).
  - `ZKFieldTower.lean` (Mathlib + `zdφ0`): `A ⊆ F` finite over `K[x]`, `F = Frac A` ⇒ **`frrZK_finiteDimensional`**
    (`[F : K⟮x⟯] < ∞`), **`frrZK_transcendental`** (given any transcendental element), `frrZK_isSeparable` (char 0), `frrZKUnit`,
    **`frrZKUnit_hfrac`** (`hfrac` of `zd_lattice_model_exists` for `E = K⟮x⟯`), **`frrZK_exists_transcendental_of_local`** (a
    local non-field `K`-subalgebra of `F` has a transcendental element).
  - `ZKChartField.lean`: `frrZKRatio0/1` (`ℓ₁/ℓ₀` on `V₀`, `ℓ₀/ℓ₁` on `V₁`), `frrZKChart_x_eq`/`_y_eq` (rfl), `frrZKx`, `frrZKy`,
    **`frrZKx_mul_y`**, `frrZKJ0/J1`, **`frrZKA0`/`frrZKA1`** (`= K·germ Γ(Vᵢ)`, `frrZKA0_span`), **`frrZKA0_finite`/`frrZKA1_finite`**,
    `frrZKA0_frac`/`frrZKA1_frac`, **`frrZKx_transcendental`**, **`frrZKx_finiteDimensional`**, **`frrZKx_isSeparable`**.
  - `ZKChartGeneric.lean`: `frrZKChartV_inf_eq0/1` (`V₀ ⊓ V₁ = D(ℓ₁/ℓ₀) = D(ℓ₀/ℓ₁)` on `X`), `frrZK_germ_eq_zero`,
    **`frrZK_generic_mem_V`** (`η ∈ V₀ ∧ η ∈ V₁` from `Nonempty X_K` and a transcendental element of `K(X)`).
- Inputs these leave to the adapter (all FRR theorems, none new content): `Nonempty (genericFibre C)` and the DVR (FRR's
  `genericFibre_exists_closedPoint_finite` + Z15F `frrZ_genericFibre_closedPoint_isDVR`; the stalk `O_{X,ι p}` is a local
  `K`-subalgebra of `K(X)` that is not a field, so `frrZK_exists_transcendental_of_local` gives `htr`).

- Compiled (milestone Z15Q, receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_Z15Q_lattice_chart.txt`, audit
  `Verification/DeligneZ15LatticeChartAudit.lean`, standard axioms), (R2):
  - `ZChartSectionsOn.lean` (generic `X` integral, cover `Vᵢ ∋ η`): `frrZ_germ_mem_of_cover` (gluing germs),
    **`frrZRatOn V hV W hW φ`** (`L_W(φ) = {f : ∀ i, f φᵢ ∈ germ Γ(W ⊓ Vᵢ)}`), `frrZRatOn_mono`, `frrZRatOn_germ_mul`,
    `frrZRatOn_mul`, **`frrZRatOn_one_iff`** (`L_W(1) = germ Γ(W)`), **`frrZChartRatOnEquiv`** (`Γ(W, chartModule V g) ≃+ L_W(φ)`),
    `_apply`, `_smul` (`Γ(W)`-linear), `_res` (restriction is the identity on `K(X)`).
  - `ZRatOnBasicOpen.lean`: `frrZ_germ_basicOpen_clear`, `frrZ_exists_refinement`, **`frrZRatOn_of_refinement`**,
    **`frrZRatOn_basicOpen_iff`** (`L_{D(x₀)}(φ) = ⋃ₙ x₀⁻ⁿ L_W(φ)`, `W` affine), **`frrZRatOn_exists_ne_zero`** (`L_W(φ) ≠ 0`).
  - `ZKLatticeFG.lean` (algebra): **`frrZK_span_eq_top`** (`K(x)·A = F`), `frrZKAlgF`, **`frrZK_lattice_fg`**, `frrZK_lat_le_span`,
    **`frrZK_lattice_span_top`**.
  - `ZKLatticeChart.lean`: `frrZ_hgt_inv`, `frrZRatOn_congr`, **`frrZK_mem_span_ratOn_iff`** (`K·L_W = {m : ∃ r ∈ 𝓞 K ∖ 0, r m ∈ L_W}`),
    `frrZK_span_ratOn_germ_mul`, **`frrZK_span_ratOn_bound`**, `frrZK_germ_span_le`, `frrZK_span_mono_field`, **`frrZK_lattice0`**
    (`I₀ = K·L_{V₀}(φ) = zdLat (zdφ0 K x) a₀`, `span_{K(x)} a₀ = ⊤`).
  - `ZKLatticeGlue.lean`: `frrZKy_eq_inv`, `frrZKUnit_inv_coe`, `frrZK_unit_zpow_smul`, **`frrZK_lattice1`** (`I₁ = zdLat (zdφ1 K x) a₁`),
    `frrZK_glue_side`, **`frrZK_hglue`** (exactly `hglue` of `zd_lattice_model_exists`).
  - `ZKTranscendental.lean`: `frrZK_transcendental_of_local_hom`, **`frrZK_exists_transcendental_of_stalk`** (`htr` from a non-field
    stalk over `⊥`, FRR's constants interface `c`, `hc`, `hcb` as in Z15F).
- Adapter (uncompiled) **`docs/consumer_patches/FaltingsZetaDualLatticeK.lean`**: `frrZ_constK_hK`, `frrZ_closedPoint_dvr`, **`frrZ_htr`**,
  **`frrZ_hη`**, `frrZ_hx`, `frrZE` (`= K⟮x⟯`), `frrZxE`, `frrZφD`, **`frrZI0`/`frrZI1`**, `frrZ_hgtD`, **`frrZ_hdual_of_comparisons`**
  (FRR's `hdual` with everything but the comparisons discharged), `frrZetaFacts_of_comparisons`. Not type-checked (no FRR build here);
  argument orders were checked against the compiled cores' signatures.

- Compiled (milestone Z15R, receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_Z15R_lattice_coh.txt`, audit
  `Verification/DeligneZ15LatticeCohAudit.lean`): `ZKLatticeH1.lean`: `zd_range_cech_map` (image of `zdLatCech` is `zdLat b₀ ⊔ zdLat b₁`),
  `zd_cech_quot_equiv`, **`frrZK_lat01_eq`** (`Σ K[x^±]b₀ = I₀₁ := K·L_{V₀⊓V₁}(φ)`), **`frrZK_h1_finrank_eq`** ((R3)(a));
  `ZKLatticeH0.lean`: `zd_ker_cech_equiv` (`ker zdLatCech ≃ zdLat a ⊓ zdLat a'`), `zdTrDual0`/`zdTrDual1` (trace duals of a
  subspace, basis-free), **`zd_h0_dual_finrank`** ((R4)(a)). Adapter: **`frrZ_hdual_of_lattice_comparisons`**,
  `frrZetaFacts_of_lattice_comparisons`, `frrZI01`.

## wF1 · handoff (session 14, 2026-10-31)

Done (pushed): Z15P (R1'), Z15Q (R2), Z15R ((R3)(a), (R4)(a)). `hdual` NOT yet discharged. The only remaining inputs are the two comparisons in `hcmp` of
`frrZ_hdual_of_comparisons`, for each `d`, FRR cover `(V, hxV, B)` of `d.support`, and lattice model `(b₀, b₁, g)` with
`zdLat (zdφ0 K x) b₀ = I₀(d)`, `zdLat (zdφ1 K x) b₁ = I₁(d)` (`Iᵢ(d) = K·L_{Vᵢ}(φ_D)`, `E = K⟮x⟯`):
(R3) `hD1`: `faltingsZetaH1 d = finrank_K (zdLat (zdφ01 K x) b₀ ⧸ range (zdLatCech x hg))`. Steps:
  (a) DONE (Z15R `frrZK_h1_finrank_eq`): the right side is `finrank_K (I₀₁ ⧸ (I₀ ⊔ I₁))`, `I₀₁ = frrZI01`; the remaining
      target is the hypothesis of `frrZ_hdual_of_lattice_comparisons`, `faltingsZetaH1 d = finrank_K (I₀₁ ⧸ (I₀ ⊔ I₁))`;
  (b) `faltingsZetaH1 d = finrank_ℂ HR(X_σ, complexLine L, 1)` (FRR `arithmeticPointH1 C σ L (RR.divisorSheaf_locallyRankOne …)` +
      `frrA02G_finrank_tower`, as in docs/consumer_patches/FaltingsA02GenusOneSection.lean);
  (c) `HR(X_σ, L_σ, 1) ≃ coker(Γ(W₀) × Γ(W₁) → Γ(W₀ ⊓ W₁))`, `Wᵢ = complexFibreToGeneric⁻¹ Uᵢ` (`frrZKChart_complex_sup`,
      A06 `TwoChartHR.hr1Equiv`, `ArithCoh.ProjectiveFiniteness.affine_Hq_subsingleton_of_isQuasicoherent`);
  (d) `Γ(Wᵢ, L_σ) ≅ ℂ ⊗_{𝓞 K} Γ(Vᵢ, L)` compatibly with restriction (FRR `RelativeCech.intersectionTensorEquiv` for
      `complexArithmeticBaseMap`, `complexFibreDirectIso`); `Γ(Vᵢ, L) ≃ L_{Vᵢ}(φ_D)` (`frrZChartRatOnEquiv` with
      `(frrZRepD …).choose_spec.2.some`, restriction: `frrZChartRatOnEquiv_res`, base action: `frrZChartRatOnEquiv_smul`);
  (e) `ℂ ⊗_{𝓞 K} M = ℂ ⊗_K (K ⊗_{𝓞 K} M)`, `K ⊗_{𝓞 K} L_{Vᵢ} ≃ Iᵢ` (`frrZTensorSpanEquiv`), right exactness of `ℂ ⊗_K −`,
      `finrank_ℂ (ℂ ⊗_K N) = finrank_K N`.
(R4) `κ` and `hD0`: `faltingsZetaH0 (κ − d) = finrank_K (ker zdLatCech(dual))`; DONE (Z15R `zd_h0_dual_finrank`): the right side
  is `finrank_K (zdTrDual0 x I₀ ⊓ zdTrDual1 x I₁)` (`I₀ᵛ ∩ x⁻² I₁ᵛ`, trace of `K(X)/K(x)`), the hypothesis of
  `frrZ_hdual_of_lattice_comparisons`. Remaining steps: (a) `Aᵢ = frrZKA0/A1` are Dedekind (finite over
  `K[x]` ⇒ Noetherian, dim 1; normal since their localizations are the stalks `O_{X,y}`, `y` horizontal, DVRs by Z15F
  `frrZ_stalk_isDVR`); (b) `Iᵢᵛ = Iᵢ⁻¹ · Aᵢᵛ` (`zd_traceDual_mul`; Mathlib `FractionalIdeal.dual_eq_mul_inv`); (c) define
  `κ : RR.Prime C →₀ ℤ` by the orders of `A₀ᵛ` at the horizontal primes meeting `V₀` and of `x⁻²A₁ᵛ` at those meeting `V₁` (agreeing
  on `V₀ ⊓ V₁` by `zd_dual_transition` at `D = 0`), vertical part `0`; (d) `K·L(φ_{κ−d}) = I₀ᵛ ∩ x⁻² I₁ᵛ` by orders at the height-one
  primes of `Aᵢ` (= horizontal primes meeting `Vᵢ`; session 8 `frrZ_mem_L_iff` gives `L(φ_D) = {f : D + div f ≥ 0}`), then
  `faltingsZetaH0_eq_finrank_generic`.
Then `frrZetaFacts_of_comparisons` closes `FaltingsZetaGenericCurveFacts`.

## wF1 · Z15 session 15 (2026-10-31): (R4) algebra — Dedekind charts, duals by orders, `κ`

- Compiled (milestone Z15S, receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_Z15S_dual_orders.txt`, audit
  `Verification/DeligneZ15DualOrdersAudit.lean`, standard axioms), namespace `ArithCoh.Deligne.FRR`, Mathlib + Z15R only:
  - `ZKCountMem.lean` (`B` Dedekind, `F = Frac B`): `zdOrd v z := count_v (z)`, `zd_le_one_of_count_nonneg`, **`zd_mem_iff_count`**
    (`z ∈ J ↔ ∀ v, count_v J ≤ ord_v z`), `zdDivIdeal n = ∏ v^{n v}`, `zdDivIdeal_ne_zero`, `count_zdDivIdeal`,
    **`zd_mem_zdDivIdeal_iff`**, `zd_eq_zdDivIdeal`, **`zd_count_of_mem_iff`** (a fractional ideal cut out by `n ≤ ord` has count `n`).
  - `ZKDualCount.lean`: **`zd_isIntegrallyClosed_of_iInf`** (`B = ⋂_q O_q`, `O_q ⊆ F` integrally closed ⇒ `B` integrally closed),
    **`zd_isIntegralClosure`**, **`zd_isDedekindDomain`** (`B` finite over a Dedekind `R`, normal, `F/Frac R` finite separable ⇒ `B`
    is the integral closure of `R` in `F`, Dedekind); `zd_trDual0_coe` (`zdTrDual0 x M = traceDual K[X] E I` when `K[X] → E` is
    `zdφ0`), `zd_trDual1_mem` (`z ∈ zdTrDual1 x M ↔ x²z ∈ traceDual K[X] E I` when `K[X] → E` is `zdφ1`), `zd_traceDual_coe_eq`
    (`Iᵛ = Bᵛ·I⁻¹`, `dual_eq_mul_inv`), `zd_traceDual_mem_iff`, **`zd_trDual0_mem_iff`**, **`zd_trDual1_mem_iff`**
    (`z ∈ Iᵛ ↔ ∀ v, count_v(Bᵛ) [− ord_v x²] − count_v I ≤ ord_v z`).
  - `ZKDualOrders.lean`: places `U ≃ HeightOneSpectrum B` with `ord_u = zdOrd (π u)`: **`zd_count_of_places`** (`I = {−δ ≤ ord}` ⇒
    `count_v I = −δ(π⁻¹v)`), `zd_mem_dual_places`, `zd_support_count_finite`, **`zd_trDual0_places`**, **`zd_trDual1_places`**
    (`z ∈ Iᵛ ↔ ∀ u, δ u + count_{πu}(Bᵛ) [− ord_u x²] ≤ ord_u z`); `zdKappaFun`, `zdKappaFun_support_finite`, **`zdKappa U₀ U₁ κ₀ κ₁`**
    (`Q →₀ ℤ`: `κ₀` on `U₀∖U₁`, `κ₁` on `U₁∖U₀`, `min` on `U₀ ∩ U₁`, `0` elsewhere — no overlap compatibility is needed, the
    intersection of the two dual conditions is the `min` condition), **`zd_dual_places_iff`** (chart descriptions + `hor ⊆ U₀ ∪ U₁` ⇒
    `P₀ ∧ P₁ ↔ ∀ q horizontal, 0 ≤ (κ − d) q + ord q`).
- Shape check (FRR `frrZetaFacts_of_dual`, rr/FaltingsZetaProductOfClosedPoint.lean): `κ` is arbitrary; `deg κ = 2g − 2` is not an
  input (it follows inside FRR from `hdual` + Euler). So (R4) needs no degree computation.

- Compiled (milestone Z15T, receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_Z15T_coker_base_change.txt`, audit
  `Verification/DeligneZ15CokerBaseChangeAudit.lean`): `ZKCokerBaseChange.lean` ((R3) step 6): `zd_exact_baseChange_mkQ`,
  `zd_surjective_baseChange_mkQ`, `zdCokerBaseChangeEquiv` (`(L⊗N)/im(L⊗f) ≃ₗ[L] L⊗(N/im f)`), **`zd_finrank_coker_baseChange`**,
  **`zd_finrank_coker_congr`**, **`zd_finrank_coker_cech2`** (`dim_L coker(cech2 (L⊗r₀) (L⊗r₁)) = dim_K coker(cech2 r₀ r₁)`, via A06
  `cech2_baseChange`), **`zd_range_cech2_incl`** (`im(cech2 incl incl) = (I₀ ⊔ I₁).comap I₀₁.subtype`). Adapter
  (`FaltingsZetaDualLatticeK.lean`, uncompiled): `frrZI0_le_I01`, `frrZI1_le_I01`, **`frrZ_h1_lattice_baseChange`**.

## wF1 · handoff (session 15, 2026-10-31)

Done (pushed): Z15S ((R4) algebra), Z15T ((R3) step 6). `hdual` NOT yet discharged; `hcmp` of
`frrZ_hdual_of_lattice_comparisons` is still open in both halves. Exact remaining steps (`L = RR.divisorSheaf … (includeFinite … d)`,
`F = K(X)`, `Vᵢ = frrZKChartV0/V1`, `Aᵢ = frrZKA0/A1`, `E = frrZE = K⟮x⟯`, `xE = frrZxE`):
(R3) `faltingsZetaH1 d = finrank_K (I₀₁ ⧸ (I₀ ⊔ I₁).comap I₀₁.subtype)`. By `frrZ_h1_lattice_baseChange` it suffices to give
  `HR(X_σ, complexLine C σ L, 1) ≃ₗ[ℂ] (ℂ ⊗_K I₀₁) ⧸ range (cech2 (ℂ ⊗ incl₀) (ℂ ⊗ incl₁))` plus step 1:
  1. `faltingsZetaH1 d = finrank_ℂ HR(baseHom (complexFibreMap C σ), complexLine C σ L, 1)`: the `calc` of
     docs/consumer_patches/FaltingsA02GenusOneSection.lean (`frrA02G_finrank_tower (𝓞 K) K ℂ _`, then
     `(arithmeticPointH1 C σ L (RR.divisorSheaf_locallyRankOne …)).finrank_eq`), FRR names only;
  2. `A06.hr1Equiv (baseHom (complexFibreMap C σ)) (complexLine C σ L) (frrZKChart_complex_sup …) hU hV S`, `Wᵢ =
     complexFibreToGeneric⁻¹ Uᵢ` affine, `hU`/`hV` from `ArithCoh.ProjectiveFiniteness.affine_Hq_subsingleton_of_isQuasicoherent`
     (`complexLine L` quasicoherent: pullback of the locally rank-one `L`, `complexLine_locallyRankOne`);
  3. the `ChartSections S` with `M₀ = ℂ ⊗_K I₀`, `M₁ = ℂ ⊗_K I₁`, `M₀₁ = ℂ ⊗_K I₀₁`, `rᵢ = (inclusion …).baseChange ℂ`:
     `aᵢ : Γ(Wᵢ, L_σ) ≃ₗ[ℂ] ℂ ⊗_K Iᵢ` is the composite of (i) FRR `RelativeCech.intersectionTensorEquiv C.f
     (complexArithmeticBaseMap K σ) L O hO hE ⊤ (isAffineOpen_top _) {i} _` (rectangle `pullback C.f g` over `Vᵢ`) and
     `complexFibreDirectIso` (rectangle → `Wᵢ`, as in `arithmeticComplexH1`), (ii) `ℂ ⊗_{𝓞K} (frrZChartRatOnEquiv …)`
     (`𝓞K`-linear by `frrZChartRatOnEquiv_smul` and `frrZ_constK_hK`), (iii) `TensorProduct.AlgebraTensorModule.cancelBaseChange`
     (`ℂ ⊗_K (K ⊗_{𝓞K} M) ≃ ℂ ⊗_{𝓞K} M`), (iv) `ℂ ⊗_K frrZTensorSpanEquiv` (`K ⊗_{𝓞K} L_{Vᵢ}(φ) ≃ Iᵢ`); `h0`, `h1`: FRR's
     restriction lemma for `intersectionTensorEquiv` (rr/FaltingsOrderedRelativeCechComparison.lean, the `I ⊆ J` lemma after
     `intersectionTensorEquiv`), `frrZChartRatOnEquiv_res`, naturality of (iii), (iv) on pure tensors. Needs FRR's
     `FaltingsRiemannRochBaseChange` closure (101 modules on gifted-allen 014fa3d37, 9 in `rr/`) compiled for a check.
(R4) `faltingsZetaH0 (κ − d) = finrank_K (zdTrDual0 xE I₀ ⊓ zdTrDual1 xE I₁)`, `κ := zdKappa U₀ U₁ κ₀ κ₁ …`,
  `Uᵢ = {q : RR.Prime C | (C.f q.1).asIdeal = ⊥ ∧ q.1 ∈ Vᵢ}`, `κ₀ u = −count_{π₀ u}(dual K[X] E 1)`,
  `κ₁ u = −(count_{π₁ u}(dual K[X] E 1) − ord_u x²)`. Composition: `faltingsZetaH0_eq_finrank_generic` for `κ − d`, then
  `Submodule.ext`: `z = 0` trivial; `z ≠ 0`: `frrZ_mem_generic_iff` on the left, `zd_dual_places_iff` (with `e₀` from
  `zd_trDual0_places`, `e₁` from `zd_trDual1_places`, `ord u z = frrCanonicalOrdAt C hregular u.1 _ (Units.mk0 z hz)`) on the right.
  Geometric inputs still to prove:
  (G0) instances on chart `i` (local, one chart at a time — the two `Algebra K[X] E` differ): `Algebra K[X] E := (zdφ0 K xE).toAlgebra`
     (chart 1: `zdφ1`), `IsFractionRing K[X] E` (`IsFractionRing.of_field` + `frrZKUnit_hfrac`; chart 1 via `y = x⁻¹`,
     `frrZKy_eq_inv`), `Algebra K[X] Aᵢ := frrZKPolyAlg Aᵢ xᵢ`, `IsScalarTower K[X] Aᵢ F` and `K[X] E F`, `Module.Finite`
     (`frrZKA0_finite`/`frrZKA1_finite`), `IsFractionRing Aᵢ F` (`frrZKA0_frac`/`frrZKA1_frac` + `IsFractionRing.of_field`), finite
     separable (`frrZKx_finiteDimensional`, `frrZKx_isSeparable`); then `zd_isDedekindDomain` once (G1) gives normality;
  (G1) chart order description: for `f ≠ 0`, `f ∈ K·L_{Vᵢ}(φ_D) ↔ ∀ q ∈ Uᵢ, 0 ≤ d q + ord_q f` (the `Vᵢ`-analogue of FRR
     `frrZ_mem_generic_iff`: `frrZK_mem_span_ratOn_iff`, sections over `W ⊓ V_j` as intersections of stalks, FRR
     `frrZ_mem_stalk_of_ord_nonneg`, vertical clearing `frrZ_clear_vertical` applied to `(d + div f)` filtered to `q ∈ Vᵢ`).
     At `d = 0` with `frrZRatOn_one_iff` this is `Aᵢ = ⋂_{q ∈ Uᵢ} O_{X,q}`, hence normality via `zd_isIntegrallyClosed_of_iInf`
     (`O_{X,q}` a DVR, FRR `frrCanonical_stalk_dvr`);
  (G2) `πᵢ : Uᵢ ≃ HeightOneSpectrum Aᵢ`, `πᵢ q = (𝔪_q ∩ Aᵢ)` (prime of `Γ(Vᵢ)` of the point `q`, `K`-spanned), injective by
     affineness of `Vᵢ`, surjective (a height-one prime of `Aᵢ` is a point of `Vᵢ` over `⊥` whose stalk has dimension one), and
     `ord_q z = zdOrd (πᵢ q) z` (`(Aᵢ)_{πᵢ q} = O_{X,q}` inside `F`; both orders are the normalized valuation of that DVR);
  (G3) `Iᵢ(d)` as a nonzero fractional ideal of `Aᵢ` (`Aᵢ·Iᵢ ⊆ Iᵢ` by `frrZRatOn_germ_mul`, finitely generated `frrZK_lattice_fg`,
     nonzero `frrZRatOn_exists_ne_zero`) with `(Iᵢ : Set F) = ↑(frrZIᵢ …)`;
  (G4) `∀ q horizontal, q ∈ U₀ ∨ q ∈ U₁` (the generic point of a horizontal prime lies on `X_K = ι⁻¹(U₀ ∪ U₁)`, `frrZKChart`), and
     finiteness of `κ₀`, `κ₁` (`zd_support_count_finite`; `ord x²` is a Finsupp in FRR).

## wF1 · Z15 session 16 (2026-10-31): (R4) geometric inputs G0, G1, G3, G4 and (R3) step 2

- Compiled (milestone Z15U, receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_Z15U_chart_places.txt`, audit
  `Verification/DeligneZ15ChartPlacesAudit.lean`, standard axioms), Mathlib + A06 + our tree only:
  - `ZKChartCover.lean`: `frrZKW0/W1` (`Wᵢ = complexFibreToGeneric⁻¹ Uᵢ`), `frrZKW0_affine`/`frrZKW1_affine`,
    `frrZ_complexLine_isQuasicoherent`, **`frrZK_complexH1Equiv`** ((R3) step 2: `HR(baseHom (complexFibreMap C σ), complexLine C σ L, 1)
    ≃ₗ[ℂ] M₀₁ ⧸ range (cech2 r₀ r₁)` for every `ChartSections` model `S` on `W₀`, `W₁`; only `LocallyRankOne L` is assumed),
    `frrZK_complexH1_finrank`; **`frrZK_horizontal_mem_chart`** ((G4): `(C.f q).asIdeal = ⊥ ⇒ q ∈ V₀ ∨ q ∈ V₁`).
  - `ZKChartDedekind.lean` ((G0)): `zdChartAlgE w`, `zdChartAlgF w` (`K[X]` acting through `w = x` resp. `x⁻¹`), `zd_chart_towerE`,
    `zd_chart_towerA`, **`zd_chart_isFractionRing`** (`E = K⟮x⟯ = Frac K[w]` for both `w`), `zd_chart_isIntegralClosure`,
    **`zd_chart_isDedekindDomain`**, `zd_chart0_isDedekindDomain`/`zd_chart1_isDedekindDomain` (inputs: `A`, generator `a = x` resp. `b = x⁻¹`,
    `Module.Finite`, `IsFractionRing A F`, `IsIntegrallyClosed A`, `[K(X):K(x)]` finite separable); **`zd_chart0_places`**,
    **`zd_chart1_places`**: given `π : U ≃ HeightOneSpectrum A` with `ord = zdOrd ∘ π`, `I` nonzero with `(M : Set F) = I` and
    `z ∈ I ↔ ∀ u, −δ u ≤ ord_u z`, there is a finitely supported `κᵢ` with `z ∈ zdTrDual0 xE M ↔ ∀ u, δ u − κ₀ u ≤ ord_u z`
    (resp. `zdTrDual1`, `κ₁` including `−ord_u x²`), exactly the `e₀`, `e₁` of `zd_dual_places_iff`. The two charts' algebra
    structures never meet (all `letI` inside the proofs).
  - `ZKPlaceDVR.lean` ((G2) algebra): `zdOrd_mul`, `zdOrd_zpow`, `zdOrd_algebraMap_eq_zero`, `zd_exists_ord_one`,
    **`zd_ord_nonneg_iff`** (`z ≠ 0`: `ord_v z ≥ 0 ↔ ∃ b s, s ∉ v, z s = b`), **`zd_ord_eq_of_dvr`** (a DVR `O ⊆ F` with
    `O ∖ 0 = {ord_v ≥ 0}`: every `z = u ϖᵏ` has `zdOrd v z = k`; FRR's `frrCanonicalOrdAt` is `frrCanonicalOrdFun_spec`'s `k`).
  - `ZKChartOrders.lean` ((G1)): **`frrZ_mem_ratOn_iff_ord`** (`f ∈ L_W(φ) ↔ ∀ y ∈ W, 0 ≤ D y + ord_y f`), `frrZConstUnitR`,
    `frrZConstMonoidR`, `frrZRatOnR`, **`frrZ_mem_span_ratOn_iff_ord`** (`f ∈ K·L_W(φ) ↔ ∀ y horizontal in W, 0 ≤ D y + div f y`),
    for any open `W ∋ η`, in particular `W = Vᵢ`. FRR inputs (hypotheses here; each is an existing lemma of our uncompiled FRR-surface adapters):
    `hdmem` = `frrZ_ordAt_mem_stalk` + `frrZ_ordAt_nonneg_of_stalk`, `hdnormal` = `frrZ_mem_stalk_of_ord_nonneg`, `hDφ` =
    `frrZ_ordAt_phi`, `hc0`/`hch`/`hcv` = `frrZConst_effective`/`actualRRFiniteOrdDivisor_const_horizontal`/`frrZConst_vertical_zero`,
    `hR` = `frrZ_const_eq_germ`.
  - `ZKChartNormal.lean`: `frrZ_stalk_range_integral`, **`frrZ_mem_span_germ_iff`** (`K·germ Γ(W) = ⋂_{y horizontal in W} O_{X,y}`),
    **`frrZ_chart_isIntegrallyClosed`** ((G1) at `d = 0`: `Aᵢ` normal, with `frrZKA0_span`, `frrCanonical_stalk_dvr`);
    `zd_subalgebra_isFractionRing`, **`zdFracOf`** ((G3): `Aᵢ`-stable `K`-subspace with `c·M ⊆ Aᵢ`, `c ≠ 0`, as a fractional
    ideal; `zdFracOf_coe`, `zdFracOf_ne_zero`; `Aᵢ·Iᵢ ⊆ Iᵢ` is `frrZK_span_ratOn_germ_mul`, `c` from `frrZK_span_ratOn_bound`).

- Compiled (milestone Z15V, receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_Z15V_chart_dual.txt`, audit
  `Verification/DeligneZ15ChartDualAudit.lean`, standard axioms), Mathlib + our tree only — (R4) composed:
  - `ZKAffinePlaces.lean` ((G2) local): `frrZPsi : A →+* O_{X,q}`, `frrZPrimeOf = A ∩ 𝔪_q`, `frrZ_mem_primeIdealOf_iff`,
    **`frrZ_stalk_isLocalization`** (`O_{X,q} = A_{P_q}` from `IsAffineOpen.isLocalization_stalk`), **`frrZ_mem_stalk_iff`**,
    `frrZPrimeOf_ne_bot`; abstract in `W` affine, `S ⊆ Γ(W)`, `A = {g s/g t : t ∈ S}`.
  - `ZKAffinePlacesEquiv.lean` ((G2)): `frrZChartPts`, `frrZChartPlace_injective` (`IsAffineOpen.fromSpec_primeIdealOf`),
    `frrZChartPlace_surjective` (`q = fromSpec (g⁻¹ v)`; codimension one because `O_{X,q} = A_v` is a DVR), **`frrZChartPlaceEquiv`**,
    `frrZChartPlace_mem_stalk_iff`, `frrZChartPlace_stalk_dvr`, **`frrZChartPlace_ord`**.
  - `ZKChartPlacesK.lean`: `frrZConstSub`, **`frrZ_horizontal_iff_const`**, **`frrZ_mem_span_germ_iff_const`**, `frrZKA0/A1_mem_iff`,
    **`frrZKPlaceEquiv0/1`**, **`frrZKPlace0/1_ord`** ((G2) on `V₀`, `V₁` with `U = {q : RR.Prime C | (C.f q.1).asIdeal = ⊥ ∧ q.1 ∈ Vᵢ}`).
  - `ZKChartKappa.lean` (moved from `ZKChartDedekind`, restated with explicit exponents): **`zdChart0Kappa`**, **`zdChart1Kappa`**,
    `_support_finite`, `zd_chart0_places`/`zd_chart1_places` (`… ↔ ∀ u, δ u − zdChartᵢKappa u ≤ ord u z`).
  - `ZKChartLatticeK.lean` ((G3)): **`frrZK_lattice_fractionalIdeal`**.
  - `ZKChartKappaK.lean`: `frrZKConstUnit`, `frrZPts`, `frrZKA0/A1_isFractionRing` (instances), `frrZKOrd`,
    `frrZK_chart_integrallyClosed`, **`frrZKA0_isDedekindDomain`**, **`frrZKA1_isDedekindDomain`**, `frrZK_ord0/1`, **`frrZKKappa0/1`**,
    **`frrZKKappa`** (`zdKappa`; depends on the charts and FRR's `div`, not on `d`).
  - `ZKChartDualK.lean`: **`frrZK_chart0_dual`**, **`frrZK_chart1_dual`**, **`frrZK_dual_places_iff`** (for `z ≠ 0`:
    `z ∈ zdTrDual0 xE I₀(d) ⊓ zdTrDual1 xE I₁(d) ↔ ∀ q, (C.f q.1).asIdeal = ⊥ → 0 ≤ (κ − d) q + div z q`).
  FRR inputs (named hypotheses, instantiated in `docs/consumer_patches/FaltingsZetaDualOrdersK.lean`, uncompiled): `div =
  RR.actualRRFiniteOrdDivisor C hregular`, `hdmul` (`_mul`), `hdmem` (`frrZ_ordAt_mem_stalk`, `frrZ_ordAt_nonneg_of_stalk`), `hdnormal`
  (`frrZ_mem_stalk_of_ord_nonneg`), `hc0`/`hch`/`hcv` (constants), `hpres` (`frrCanonicalOrdFun_spec`), `hdvr` (`frrCanonical_stalk_dvr`),
  `hDφ` (`frrZ_ordAt_phi`), `hgt` (`frrZ_hgtD`).

## wF1 · handoff (session 16, 2026-10-31)

Done (pushed): Z15U, Z15V (compiled, standard axioms). Adapters (uncompiled): `docs/consumer_patches/FaltingsZetaDualOrdersK.lean`
((R4) on FRR's surface: `frrZDiv`, `frrZ_hdmem`, `frrZ_hdnormal`, `frrZKConstUnit_eq`, `frrZ_hc0/hch/hcv/hpres/hdvr`, instances
`frrZ_A0_dedekind`/`frrZ_A1_dedekind`, **`frrZKappaFRR`**, **`frrZ_hD0`**, **`frrZ_hdual_of_h1`**) and
`docs/consumer_patches/FaltingsZetaH1ChartSections.lean` ((R3) steps 1, 2, 6: `FrrZChartModel`, **`frrZ_h1_of_chartSections`**,
**`frrZ_hdual_of_chartSections`**, `frrZetaFacts_of_chartSections`). `hdual` NOT yet discharged. Status of `hcmp`:
- (R4) half: discharged in source by `frrZ_hD0` (every step compiled in our tree except the FRR-name instantiation in the adapter).
- (R3) half: reduced to ONE object, for each `d` and FRR cover `(V, hxV, B)`: `S : FrrZChartModel C hregular hdim σ hSmooth hGI d hxV B`,
  i.e. an `A06.ChartSections (baseHom (complexFibreMap C σ)) (complexLine C σ L) W₀ W₁ r₀ r₁` with `M₀ = ℂ ⊗_K I₀(d)`,
  `M₁ = ℂ ⊗_K I₁(d)`, `M₀₁ = ℂ ⊗_K I₀₁(d)`, `rᵢ = (Submodule.inclusion (frrZIᵢ_le_I01 …)).baseChange ℂ` (`Algebra K ℂ := σ.toAlgebra`),
  `Wᵢ = frrZKW0/W1` (`complexFibreToGeneric⁻¹ Uᵢ`). Remaining steps (3)–(5): `aᵢ : Γ(Wᵢ, L_σ) ≃ₗ[ℂ] ℂ ⊗_K Iᵢ` as the composite of
  (i) FRR `RelativeRectangle.tensorModuleEquiv C.f (complexArithmeticBaseMap K σ) L Vᵢ hVᵢ ⊤ (isAffineOpen_top _)`
  (rr/FaltingsOrderedRelativeRectangleComparison.lean:283; `Γ(Spec ℂ, ⊤) ⊗_{𝓞K} Γ(Vᵢ, L) ≃ Γ(first⁻¹ Vᵢ ⊓ ⊤, coefficient L)`),
  transported along `complexFibreDirectIso` / `complexLineDirectBaseChangeIso` (`first⁻¹ Vᵢ` ↔ `Wᵢ`) and `ΓSpecIso` (`Γ(Spec ℂ) ≅ ℂ`);
  (ii) `ℂ ⊗_{𝓞K} (Γ(Vᵢ, L) ≃ Γ(Vᵢ, chartModule) ≃ L_{Vᵢ}(φ_D))` (`(frrZRepD …).choose_spec.2.some`, `frrZChartRatOnEquiv`, `𝓞K`-linear
  by `frrZChartRatOnEquiv_smul` + `frrZ_const_eq_germ`); (iii) `TensorProduct.AlgebraTensorModule.cancelBaseChange`; (iv)
  `ℂ ⊗_K frrZTensorSpanEquiv`. `h0`/`h1` from `tensorModuleEquiv_restrict_curve` (:381), `frrZChartRatOnEquiv_res`, and naturality of
  (iii), (iv) on pure tensors. `Wᵢ ⊓ W₀₁`: the same with `V₀ ⊓ V₁` (affine: `frrZKChart`'s `infx`, or separatedness).
- FRR closure cost (measured at 8cafd3ac5 with `git show`-based import walk): `FaltingsRiemannRochBaseChange` closure = 225 modules
  (14 in `rr/`, 155 not built here, 120 of FRR's `RequestProject` files differ from ours, so a separate byte-identical scratch project is
  needed); the existing 21-module scratch project `/home/user/wt-frr1-scratch/adapt2` costs 50 MB (≈ 2.4 MB/module), so ≈ 0.55 GB:
  affordable (disk 5.1 GB free). The (R4) adapter's closure (`FaltingsRRFibreDivisor`, 2081 modules) is NOT affordable; check its
  lemmas against minimal sub-closures (`frrZ_hpres`/`frrZ_hdvr`: `FaltingsCanonicalCartierOrder`, 372 modules). Neither was built.

## M5b-CPU · `ArakelovComplexPointUniformizer C` (rr/FaltingsArakelovAlgebraicMeromorphicLocalFormPoints.lean:312 at gifted-allen f77213dcd) — PROVED (worker wF3)

FRR statement: for every complex point `y` of `X_σ`, open `U ∋ x = arakelovComplexPointCenter C σ y` and `π ∈ Γ(U, O)` with
`𝔪_x = (germ π)`, `germ π ≠ 0`, some affine `W ∋ y` of `X_σ`, `W ≤ ι⁻¹U`, has `(y.val).ker.ideal ⟨W, hW⟩ = (ι.appLE U W hWU π)`.
No hypothesis beyond FRR's (`C`, `[IsIntegral C.X]`).

- Ours, compiled (receipt `RECEIPT_2026-10-31_CPU_uniformizer.txt`, audit `Verification/DeligneCPUAudit.lean`, namespace
  `ArithCoh.Deligne.FRR`, axioms [propext, Classical.choice, Quot.sound]):
  - `CPUKernel.lean`: `frrCPU_ker_eq_span` (`ker Φ = (t − Φ t)` over Ω-generators), `frrCPU_ker_localization`,
    `frrCPU_simpleRoot_factor` (`P = (X − t)Q`, `Q(t) = P'(t) ≠ 0`), **`frrCPU_generator_mem`** (`g·(j a − φ₀ a) ∈ (j π)`, `Φ g ≠ 0`).
  - `CPUCore.lean`: `frrCPU_adjoin_image_eq_top`, `frrCPU_exists_common_denominator`, **`frrCPU_ker_away_eq_span`** (on any
    localization `B_g` and any `Ψ` detecting `ker Φ`, `ker Ψ = (j π)`).
  - `CPUAlgebraic.lean`: `frrCPU_adjoin_range_denominators`, **`frrCPU_isIntegral_of_maximal`** (Zariski: `ker φ₀` maximal among
    primes over `0 ⊆ R` ⇒ every `φ₀ a` algebraic over `K`), **`frrCPU_exists_simpleRoot_poly`** (char 0: minpoly separable, clear
    denominators into `R[X]`).
  - `CPUChain.lean`: `frrCPU_two_le_topologicalKrullDim`, **`frrCPU_fibre_prime_eq`** (`p₀ < p ≤ q` over `⊥` in an affine open and
    `dim f⁻¹(⊥) ≤ 1` ⇒ `q = p`).
  - `CPUStalk.lean`: `frrCPU_local_generation`, `frrCPU_mem_maximalIdeal_iff`, **`frrCPU_primeIdealOf_eq_ker`**.
  - `CPUPointEval.lean`, `CPUPointSetup.lean`: evaluation at `Spec Ω`-points (`frrCPU_stalkClosedPointTo_germ`), structure maps
    `frrCPUBaseMap` (`Spec` of it is `V → X → Spec R`, finite type) and `frrCPUScalarMap` (= FRR's `affineSectionScalarMap`),
    `frrCPU_square_sections`, `frrCPU_point_scalar`, `frrCPU_quasiCompact_of_field`.
  - `CPUPoint.lean`: **`frrCPU_point_uniformizer`** (general scheme form; see § BRANCH_STATUS entry).
- FRR patches:
  - `docs/consumer_patches/FaltingsArakelovComplexPointUniformizerScheme.lean` (COMPILED against byte-identical copies of the
    23-file closure of `RequestProject.Jorgenson.OmegaAdjKaehler.AffineSections` at f77213dcd): `frrCPU_complexFibre_isAffineHom`,
    `frrCPU_complexFibre_adjoin` (from `complexFibreAffine_isPushout`), **`frrCPU_complexPointUniformizer`** (inputs `C.proper`,
    `C.relDimOne`, `complexFibre_arithmetic_condition`, `complexArithmeticBaseMap_eq_spec`).
  - `docs/consumer_patches/FaltingsArakelovComplexPointUniformizer.lean`: **`RR.arakelovComplexPointUniformizer_holds C`**,
    a one-line term (`arakelovComplexPointCenter` unfolds by definition). Checked against a mock that carries FRR's definitions of
    `arakelovComplexPointCenter` and `ArakelovComplexPointUniformizer` verbatim; FRR's real import (~2100 modules) not rebuilt.
- Consequence for FRR: `arakelovPrincipal_pair_eq_zero_of_uniformizer` loses its `hP` input
  (`hP := RR.arakelovComplexPointUniformizer_holds C`); M5b there is then conditional only on the in-support balance `hS`.

## Hodge · FRR's Hodge-index inputs (rr/FaltingsHodgeIndexInput.lean at gifted-allen 152785fc7, worker wF2)

Consumers: `faltingsHodge_theorem4d` and siblings (rr/FaltingsHodgeIndexSignature.lean) take `hsplit`, `hfd`, `S`/`hS`.
Compiled cores (Mathlib only, standard axioms): `RequestProject/Deligne/FRR/HodgeFibreDegree.lean`
(receipt `RECEIPT_2026-10-31_HFD_fibre_degree.txt`, audit `Verification/DeligneHFDAudit.lean`),
`RequestProject/Deligne/FRR/HodgeVerticalSolve.lean` (receipt `RECEIPT_2026-10-31_HVS_vertical_split.txt`,
audit `Verification/DeligneHVSAudit.lean`). FRR-name adapters (uncompiled, FRR closure ~2100 modules) in `docs/consumer_patches/`.

### H-FD `FaltingsHodgeFibreDegree N X F` — FALSE for arbitrary `F`; reduced to horizontal primes for every `F`

* **Falsity as stated (F is a free parameter).** `FaltingsHodgeFullFibreInput` pins the components (all vertical primes over `v`)
  but not the multiplicities: `faltingsHodgeFullFibreInput_double F` (multiplicities `2a_C`) is again a valid input
  (`O(2F_v)|_C` has native degree `2·0`). `faltingsHodgeFibreDegree_not_double N X hgen hg F`: if `FaltingsModuliHasGenus N X g`,
  `g ≠ 1`, the row fails for `F` or for its double (core `frrHFD_not_both`; witness `D = frrCanonicalOmegaRel`, `deg D = 2g − 2`
  by `ArakelovPairingSpec.actual_fibre_right`; `log N(v) > 0`; a finite place exists, `frrHFD_nonempty_place`). By H03 every valid
  `F` has multiplicities `λ_v·a_v` (radical of the fibre form), so the row holds at most for `λ_v = 1`, i.e. for the actual
  `RR.actualRRFibreHodgeInput` (`div ϖ = h·F_v`). FRR should instantiate `F := fun v => RR.actualRRFibreHodgeInput X.C₀ X.regular X.dim v`.
* **Proved reduction** `faltingsHodgeFibreDegree_iff_horizontal N X F` (every `F`): the row ⇔ `∀ v, ∀ q horizontal,
  (F_v, q) = log N(v)·deg q`. Vertical `q` over `v`: `(F_v, q) = Σ_j (q, C_j) a_j = 0` (`faltingsHodge_fibreMatrix_row_zero`);
  over `v' ≠ v`: `faltingsHodge_pair_vertical_distinct_places`; `deg q = 0`; archimedean part:
  `faltingsHodge_pair_vertical_includeInfinite`; linear extension: core `frrHFD_of_primes`.
* **OPEN (exactly):** for `F = RR.actualRRFibreHodgeInput` and horizontal `q`: `(F_v, q) = log N(v)·deg q`, i.e.
  `Σ_C a_C·actualRRNativePrimeRestrictionDegree C q = rank_{𝓞_K} H⁰(q̄, O)` (conservation of number). Routes: (a) it is
  `h⁻¹×` the constant case `f = ϖ`, `𝔭^h = (ϖ)`, of M5b's `ArakelovPrincipalFiniteNormFormula` (`(c, q) = log #Γ(c ∩ q)` is FRR's
  `actualRRPrimeMeeting_log_card_eq_finiteIntersection`; needs R1 `Γ(q̄)` finite over `𝓞_K` and R4 local–global, R3 is proved;
  `#(A/ϖA) = N(ϖ)^{rank A}` is FRR2N1); (b) from `hM5b` at `f = ϖ` (already a premise of `faltingsHodge_theorem4d`), given
  `c_w(ϖ) = −log |ϖ|_w`: `arakelovLogAbs` of a constant at a complex point plus `ComplexRationalPoint X.C₀ σ` nonempty
  (for `complexFibreGlobalAreaMeasure_real_univ_ne_zero`). Neither is in the tree.

### H-VS `FaltingsHodgeVerticalSplit N X F` — PROVED from `hfd` and almost-all irreducibility

`faltingsHodgeVerticalSplit_of_fibreDegree N X F hfd hirr` (`docs/consumer_patches/FaltingsHodgeVerticalSplit.lean`). At each
reducible `v`: integral matrix `n_ij = deg(O(C_j)|_{C_i})` (`(C_i,C_j) = n_ij log N(v)`), `β_i = Σ_q D_q deg(O(q)|_{C_i})`,
`M a = 0`, radical `ℝ·a` (H03 + connectedness from `X.geomIrred`), `a·β = (F_v, D)/log N(v) = 0` (`hfd`); core
**`frrHVS_solve_real`** (`range_ℚ M = a^⊥` by symmetry and rank–nullity, then clear denominators) gives `m_v`, `z_v`; then
`m = Π m_v`. At irreducible `v` the single component `p` has `a_p (p, D) = (F_v, D) = 0`. Since `theorem4d` already takes `hfd`
and `S`/`hS` (= `FaltingsHodgeAlmostAllIrreducible`), its `hsplit` premise is redundant. No content beyond H-FD and H-AI remains.

### H-AI `FaltingsHodgeAlmostAllIrreducible X` — reduced to finiteness of the singular places

`faltingsHodgeAlmostAllIrreducible_of_singular_finite X hfin`
(`docs/consumer_patches/FaltingsHodgeAlmostAllIrreducible.lean`), `hfin : {v | (faltingsNoetherFibreSingularSet X.C₀ v).Nonempty}.Finite`:
two components over `v` meet (first step of FRR's connectedness chain, positive finite intersection ⇒ nonempty meeting support),
and a meeting point is singular on `X_v` (Deligne `meet_mem_fibreSingularSet`). What `FaltingsModuliSurface` provides and is used:
`integral`, `dim`, `geomIrred`. **OPEN:** `hfin` (= N12-F, docs/FALTINGS_NOETHER_MODULI_ROWS.md): `smooth` (generic fibre)
spreads out — Mathlib has `Scheme.Hom.isOpen_smoothLocus` and `Algebra.IsSmoothAt.of_formallySmooth_fiber`; still needed:
flatness/finite presentation instances for `X.C₀.f`, properness ⇒ the image of the non-smooth locus is closed and misses the
generic point, and smooth ⇒ regular fibre stalk (N12F1's test algebra). `semistable` does not help (it allows nodes everywhere).

### H-T5 `FaltingsTheorem5BaseChange g N` — not attempted

Analysis only: it constrains the free slot `N.omegaHat` across fields (`(ω̂', ω̂') = e·(ω̂, ω̂)`); at a non-canonical `N` the
archimedean coefficients of `ω̂` at `K'` are unconstrained by `eOmegaHat` and change `(ω̂', ω̂')` by `2 Σ_w r_w ε_w (2g − 2)`, so the
row is meaningful only at the canonical `N` (M5ce, undefined). At that `N` it needs the minimal regular model of `X ⊗ 𝓞_{K'}`
(E09 resolution of the `A_n` points), `ω_{X'} = π^*ω_X` (crepant for semistable), and the splitting of `D_{K'}` into sections.
H05, H12: skipped (as instructed).

## Lambda · N11 / X02: `λ(RΓ(ω̂)) = λ(p_*ω)` and `λ(RΓ(2ω̂)) = λ(p_*ω^{⊗2})` (worker wF3, 2026-10-31)

Consumers: rr/FaltingsLambdaRGammaLine.lean (`lambdaLattice` = `𝔡(H⁰)·𝔡(H¹)⁻¹·𝔱(H¹)·𝔱(H⁰)⁻¹`, `lambdaLine`) and
rr/FaltingsNoetherTheorem6Lambda.lean (`faltingsCanonicalLambdaOmega(2)`, fed to `FaltingsMumfordInput` whose docstring
reads `lam1 = λ(p_*ω)`, `lam2 = λ(p_*ω^{⊗2})`). Neither file has an explicit Prop for the identification; the shape
needed is an equality of FRR's built line with the `det H⁰` line. Cores (compiled, standard axioms):
`RequestProject/Deligne/FRR/{LambdaDetAlgebra,LambdaLine,LambdaH1Omega,LambdaH1OmegaSq}.lean`, receipt
`verification/universal_weierstrass/RECEIPT_2026-10-31_LAM_lambda_detH0.txt`, audit `Verification/DeligneLambdaAudit.lean`.
Adapter (uncompiled, FRR names): `docs/consumer_patches/FaltingsLambdaOmegaDetH0.lean`.

**Item 1, PROVED from the named input `RelativeDualityTrace X.C`** (plus its own premise `hCF`, below).
`frrLambdaH1OmegaEquiv`: `H¹(X, ω) ≅ 𝓞_K` via the trace (it is bijective by A06's rank one). The adapter proves
`RR.faltingsCanonicalLambdaOmega_lattice`, which says `λ₁.lattice = 𝔡(H⁰(O(ω̂)))·(u)⁻¹` with `u = det_{b₁}(1 ⊗ g)` and
`g` the class of trace 1. It also proves `RR.faltingsCanonicalLambdaOmega_eq_detH0`, which says
`λ₁ = (RR.faltingsCanonicalDetH0OmegaLine).reframe u` as metrized lines. Here the det-H⁰ line has lattice `𝔡(H⁰)`
in the coordinate `det b₀ ⊗ g^∨` and log-metric `log ν_w(vol) − log|u|_w`. Finally `…_degree_detH0` says the
degrees are equal. Torsion terms: `𝔱(H¹) = 𝔱(H⁰) = 1` (`frrLambda_torsionIdeal_eq_top`; `H⁰` by FRR's
`originalArithmeticH0_isTorsionFree_direct`).

**Premise `hCF : Module.IsTorsionFree (𝓞 K) H¹(X, 𝒪)` — OPEN, flagged.** It is the hypothesis of
`RelativeDualityTrace` as stated in A06, so no new input is introduced. It is necessary: `H¹(X, ω)_tors` is dual to
`H¹(X, 𝒪)_tors`. This is cohomological flatness, `h⁰(X_v, 𝒪) = 1`. For FRR's `FaltingsModuliSurface` it holds
classically, because the fibres are reduced (field `semistable`) and geometrically connected. That proof needs
fibre base change for `H⁰`, which this repo does not have. For Theorem 7(b) (`C` not semistable) it is a genuine
hypothesis (Raynaud: it can fail for wild multiple fibres). Options are to name it as a classical input
(cohomological flatness for reduced fibres), or to restate `RelativeDualityTrace` without the premise; the second
would be false in general.

**Item 2: `RelativeDualityTrace` does NOT imply `H¹(X, ω^{⊗2}) = 0`.** It concerns only `H¹(𝒪)` and `H¹(ω)`.
Twisted duality with `M = ω^{-1}` gives an exact sequence
`0 → Ext¹(H¹(X, ω^{-1})_tors, 𝓞_K) → H¹(X, ω^{⊗2}) → Hom(H⁰(X, ω^{-1}), 𝓞_K) → 0`.
The quotient term vanishes from `deg ω_K^{-1} < 0` on the generic fibre. The sub term is fibre content: it is the
jumps of `h⁰(X_v, ω_v^{-1})`. **Chosen named classical inputs** (`Prop`s, in `LambdaH1OmegaSq.lean`):
`FrrLambdaTopBaseChange C F` and `FrrLambdaFibreH1Vanishing C F`.
- `FrrLambdaTopBaseChange C F` is `H¹(X,F)/𝔭H¹(X,F) ≅ H¹(X_s,F_s)` at closed `s` (EGA III 7.7.10).
- `FrrLambdaFibreH1Vanishing C F` is `H¹(X_s, F_s) = 0`. For `F ≅ ω^{⊗2}` with `X` relatively minimal and
  `g ≥ 2`, this is fibre Serre duality together with `H⁰(X_v, ω_v^{-1}) = 0`; the latter uses ω nef and the
  fibres being numerically connected.

PROVED from these two inputs: Nakayama over `𝓞_K` (`frrLambda_subsingleton_of_forall_maximal`) and
`frrLambda_h1_subsingleton` (`H¹(X, F) = 0`). In the adapter: `RR.faltingsCanonicalLambdaOmega2_lattice`
(`λ₂.lattice = 𝔡(H⁰(O(2ω̂)))`; with the same metric, `λ₂` is the det-H⁰ line, with no reframe).

Remaining: `hCF`; the two Item-2 inputs at `F = O(ω̂+ω̂)`; and compiling the adapter against FRR's closure (it was
not built here).
## § R08 · Corollary to Theorem 3, `covolume_eq` of `FaltingsR08LevelCore` (rr/FaltingsR08.lean:237 at gifted-allen da5b4c3e0, worker wF2)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_R08_covolume_chi.txt`, audit `Verification/DeligneR08Audit.lean`
(27 declarations, axioms [propext, Classical.choice, Quot.sound]); adapter `docs/consumer_patches/FaltingsR08CovolumeChi.lean`
(uncompiled; FRR's private texts and the adapter proof terms mock-checked in `Verification/DeligneR08AdapterMock.lean`, all `rfl`).

**Status of the field.** `FaltingsR08LevelCore` takes `rk`, `data : FaltingsT2VolumeData …`, `lattice ⊂ InfinitePlace K → ℂ^rk` freely, and
`covolume_eq` is stated for `pi (data w).vol`. `data.vol` is a free measure (only constrained by `theorem1` through the free `v`), so
the field is a construction obligation, not a theorem; it cannot be proved for free `data`/`lattice`. It is also not satisfiable by the
actual H⁰ when `K` has a real place: **`frrR08_not_isZLattice_euclidean_of_isReal`** (a full lattice in `Π_w ℂ^rk` has `ℤ`-rank
`2 rk (r₁ + r₂)`, an injective image of a full `M ⊂ K^rk` has rank `rk (r₁ + 2r₂)`; e.g. `K = ℚ`, `rk = 1`: rank `1 ≠ 2`).
What is proved instead is the same identity for FRR's actual H⁰ lattice and actual metric:

Core (Mathlib + FRR3C only, namespace `ArithCoh.Deligne.FRR`):
* `R08Jacobian`: `frrR08_covolume_smul`, `frrR08_covolume_comap_symm` (`covol(T L) = |det T|·covol L`), **`frrR08MatrixMap_det`**
  (`|det_ℝ (F on (K⊗ℝ)^r)| = |N_{K/ℚ}(det F)|`).
* `R08PiCovolume`: **`frrR08_covolume_pi`** (`covol(Π L_i, Π μ_i) = Π covol(L_i, μ_i)`), discreteness/fullness of `Π L_i`.
* `R08SteinitzFrame`: **`frrR08_exists_steinitzFrame`** (`M = F·Π J_i`, `J_i ≠ 0`, `det F ≠ 0`, for `M ⊂ K^r` f.g. spanning).
* `R08DetIdeal`: `frrR08DetSpan M = span{det(v₁…v_r) : v_j ∈ M}` (`det M ⊂ Λ^r K^r = K`), `frrR08DetIdeal`;
  `frrR08DetSpan_eq_of_frame` (`det M = det F · Π J_i`), **`frrR08DetIdeal_absNorm_of_frame`**.
* `R08Covolume`: **`frrR08_covolume_eq_absNorm_detIdeal`**: `covol(frrR08Lattice M, 2^{r₂ r}vol) = N(det M)·√|d_K|^r`, i.e.
  `−log covol(M ⊂ M_ℝ) + (r/2) log|d_K| = −log N(det M)`; plus `frrR08Lattice_discrete`, `frrR08Lattice_isZLattice`.
* `R08Coordinates`: `frrR08CoordMap b` (= FRR's `originalHRMixedMap` with `originalHRBasis := b`), `frrR08CoordMap_range`,
  `frrR08CoordImage_span`; torsion `H`: `K ⊗ H = 0`, rank `0`, `#H_tors = #H`, rank-0 covolume `1`.
* `R08HaarChi`: `frrR08HaarChiExpr b0 b1 c` (= FRR's `originalPointNormHaarChi`), `frrR08BaseCovolume_eq` (`= √|d_K|`),
  `frrR08_isTorsion_of_finite`, `frrR08_torsion_finite`, `frrR08DetDegree b0 c = −log N(det H⁰_free) − log c` (= `deĝ(det H⁰)` for the metric
  with `‖ε‖ = c`, `ε = det b0`), **`frrR08HaarChiExpr_eq_detDegree`** (`H¹` torsion: `χ' = deĝ(det H⁰) + log #H⁰_tors − log #H¹`),
  **`frrR08_covolume_eq_exp_haarChiExpr`** (`covol(H⁰, c·ref) = #H⁰_tors·exp(−χ' − log #H¹ + rk·log covol O_K)`).

FRR names (adapter, namespace `ArithCoh.Faltings.R08`, R08's section variables `C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI`):
* `frrR08GreenNorm D` (abbrev for `actualRRGreenLambdaNorm … (complexRationalPoint_preconnected …) … D`);
* **`frrR08_greenHaarChi_eq_detDegree D n hfin`**, `hfin : Finite (frrR08H1 C₀ hregular hdim (n • D))` (the `hfin` of
  `FaltingsR08LevelCore.toLevel`): `actualRRGreenHaarChi … (n • D) = frrR08DetDegree (originalHRBasis … 0) (originalPointHaarDensity …) +
  log #H⁰(X, O(nD))_tors − log #H¹(X, O(nD))`;
* **`frrR08_covolume_eq_exp_greenHaarChi D n hfin`**: `ZLattice.covolume (originalHRMixedLattice … 0) (originalHRZeroHaar … ν) =
  #H⁰_tors · exp(−actualRRGreenHaarChi … (n • D) − log #frrR08H1 … + originalHRRank … 0 · log (RR.actualRRBaseCovolume K))`
  — FRR's `covolume_eq` for the actual lattice/measure, with `rk = originalHRRank … 0 = h⁰(X_K, O(nD))` and the extra `#H⁰_tors`.

OPEN (exactly):
1. **Transport to `FaltingsT2VolumeData` coordinates** (FRR side): for totally complex `K`, a frame
   `Fin rk → K ⊗ ℝ ≅ Π_w ℂ^rk` (orthonormal `φ` of `data w`) and `pi (data w).vol` = the transport of `originalHRZeroHaar`.
   This is X02/T1-N: Theorem 1's metric on `λ(RΓ(X_w, O(nD))) = det Γ(X_w, O(nD))` must equal `actualRRGreenLambdaNorm`
   (FRR's own roadmap: "switch to the Theorem-1 metric"). The Jacobian of the frame change is `frrR08_covolume_comap_symm`.
   With a real place this step is impossible as stated (above); FRR's field should then be restated on `originalHRMixedSpace`.
2. **`H⁰(X, O(nD))` torsion free** (FRR side; `HR (baseHom C₀.f) L 0`): removes the factor `#H⁰_tors` (FRR's corollary file asserts it).
3. Instantiating `hfin` for `n ≥ n₀` is FRR's `frrR08_H1_finite` (needs the generic-curve facts / `hdual`, wF1's lane).

## wF1 · handoff (session 17, 2026-10-31): (R3) steps 3–5

- Coordinator: FRR compiled all hdual adapters (gifted-allen ff2042f6a, standard axioms); our `docs/consumer_patches` copies of
  `FaltingsZetaDualLatticeK`, `-DualOrdersK`, `-H1ChartSections`, `-ProductOfClosedPoint` now mirror theirs byte-for-byte.
  Closure build (tasks 2, 3) cancelled; `/home/user/frr-closure-r3` build outputs deleted (sources only, 2.8 MB).
- Compiled (milestone Z15W, receipt `RECEIPT_2026-10-31_Z15W_R3_chart.txt`): `ZR3ChartBase` (step 4–5: `frrR3ChartGen`,
  `frrR3ChartGen_natural`), `ZR3Fibres`, `ZR3ChartInter` (`frrR3_chartV01_affine`, `frrR3_W0_eq`, `frrR3_W1_eq`).
- Adapters, mock-checked only (FRR signatures copied verbatim from ff2042f6a, FRR bodies sorried in scratch mock
  `/home/user/wt-frr1-scratch/r3mock`, never committed): `FaltingsZetaR3Rectangle` (`frrR3Tensor` = FRR `tensorModuleEquiv` with
  base `S ≃+* Γ(Y,⊤)` and rectangle `= W`; `frrR3Tensor_restrict` from `tensorModuleEquiv_restrict_curve`),
  `FaltingsZetaR3Fibres` (`frrR3G2 : K ⊗_{𝓞K} Γ(V,L) ≃ₗ[K] Γ(X_K ×_X V, L_K)`, `frrR3G1 : ℂ ⊗_K Γ(U,L_K) ≃ₗ[ℂ] Γ(X_σ ×_{X_K} U, ·)`,
  `frrR3SecIso`, `_res` lemmas; route via TWO rectangle comparisons, no `complexFibreDirectIso` needed),
  `FaltingsZetaR3Geom` (**`frrR3Geom`**, **`frrR3Geom_res`**), `FaltingsZetaR3Model` (**`frrR3ChartA`**, `_res`,
  **`frrR3ChartSections`**: A06 `ChartSections` on any `W₀ = X_σ ×_X V₀`, `W₁` with `Mᵢ = ℂ ⊗_K K·L_{Vᵢ}(φ)`, `rᵢ = ℂ ⊗ inclusion`).
- EXACT remaining step (not written): in a new adapter importing `FaltingsZetaR3Model`, `FaltingsZetaH1ChartSections`,
  `RequestProject.Deligne.FRR.ZR3ChartInter`, define for each `d hxV B`
  `frrZChartModel : FrrZChartModel C hregular hdim σ hSmooth hGI d hxV B :=
    frrR3ChartSections (RR.divisorSheaf_locallyRankOne C hregular hdim _) (frrZ_cover_generic hxV)
      (frrZRepD C hregular hdim d hxV B).choose_spec.1 (frrZ_const_eq_germ C) (frrZRepD …).choose_spec.2.some (i₀ := x₀)
      (frrZKChartV0_affine …) (frrZKChartV1_affine …) (frrR3_chartV01_affine …) hη.1 hη.2
      (frrZI0_le_I01 …) (frrZI1_le_I01 …) (frrR3_W0_eq …) (frrR3_W1_eq …)`
  (`hη = frrZ_hη`, `x₀` any point, e.g. `genericPoint C.X`; local instances `frrZConstAlgebra`, `frrZConstAlgebraK`,
  `frrZConst_tower`; `frrR3I` is `frrZI0/I1/I01` up to `frrZRatOnR`/`frrZRatOn` coercion, defeq). Then
  `frrZ_hdual := frrZ_hdual_of_chartSections … (fun d V hxV B => frrZChartModel …)` discharges FRR's `hdual`.
  Then compile all five adapters on FRR's side.
