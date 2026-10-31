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

### E09 step (2) (N02 at g = 1 via Tate curves; ord_v of the section = #nodes, N04) — local cusp part **PROVED** (milestone E09T); global part OPEN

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
- (c) gluing over B to an instance of FRR's `ArithCoh.Faltings.Noether.FaltingsMumfordInput C lam1 lam2 μ` at g = 1
  (field `ord : ∀ v, faltingsNoetherSectionOrd (faltingsMumfordLine lam1 lam2) s v = faltingsNoetherNodeCount C v`,
  rr/FaltingsIfaceMumford.lean); at g = 1, λ₂ = λ₁ so the Mumford line is λ₁^{⊗12}. No FRR Prop is closed by `exact`
  yet. FRR has no separate N04 Prop; N04 is that `ord` field.
Step (3) (archimedean norm comparison) stays with FRR.

## wF1 · E08 (Theorem 7(a), p.419): ⟨ω_X, ω_X⟩ = 0, genus 1 — intersection core **PROVED** (E08C); geometric inputs OPEN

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
Still OPEN, used above only as hypotheses: (F_v, K) = (2g − 2)·log q_v for the full fibre (needs A01, FRR's
`FaltingsHodgeFullFibreInput`); the decomposition hK (A02); hP (M5b); hW (`fibre_right` with deg K_K = 0). The
instantiation on FRR's `faltingsModuliPairing N X`, `frrCanonicalOmegaRel` has not been compiled. FRR has no E08 Prop yet.
Proposed shape: `∀ X, FaltingsModuliSemistable X.C → FaltingsModuliMinimal N X → genus 1 →
(faltingsModuliPairing N X).pair K K = 0`.

## wF1 · C01 (§5, p.410): genus(D) − 1 = ((D,D) + (D,ω))/(2 log q_v); no (−1)-curves — OPEN

Nothing is proved in Lean. "No exceptional curves" is now FRR's `FaltingsModuliMinimal` (see the E08 FRR reply). As an
explicit hypothesis it settles that half of C01 by definition: an exceptional curve has (D, K) < 0.
FRR has no C01 shape and asked us to define it in the adapter. Proposed shape, not yet compiled against their closure:
for a vertical prime D over v,
`(faltingsModuliPairing N X).pair D D + (faltingsModuliPairing N X).pair D K = −2·χ_{κ(v)}(O_D)·log q_v`,
with χ_{κ(v)}(O_D) = dim_{κ(v)} H⁰(D, O_D) − dim_{κ(v)} H¹(D, O_D). For a component with H⁰(O_D) = κ' ⊋ κ(v), the
formula needs χ over κ(v). Still owed: deg(ω|_D) for vertical D (FRR's `actualRRVerticalSelfRestrictionDegree`),
coherent H⁰/H¹ of a vertical curve over κ(v), and the adjunction ω_D = (ω ⊗ O(D))|_D. No input for these exists on
either tree.

## wF1 · handoff (end of session 2, 2026-10-31)

Done: E09D (`ebb36326b`), E09T (`ac3394e51`, the Tate curve at the cusp), E08C (the intersection core of E08).
Next, in order (coordinator-confirmed after E09T/E08C verification):
1. E09 (b'), node thickness. Proof plan for the specialised Tate equation f = y² + xy − x³ − a₄x − a₆ over a
   complete DVR (a₄ = q₀·A, a₆ = −q₀·unit, by `frrTate_Δ_eq`'s factorisation of a₄, a₆ through X):
   - Thickness is the Jacobian quotient R[x,y]_𝔪/(f, f_x, f_y). Here f_y = 2y + x, so x = −2y, and
     f_x = y − 3x² − a₄ becomes h(y) = y − 12y² − a₄.
   - h′ = 1 − 24y is a unit on 𝔪, so Hensel gives a unique root y₀ ∈ (q₀). Note that 𝔪 = (y, ϖ).
   - The quotient is R/(g(y₀)) with g(y) = −y² + 8y³ + 2a₄y − a₆. Then g(y₀) = q₀·unit, so the thickness is
     v(q₀) = v(Δ_min).
   - Model check, easy: for xy − c the Jacobian ideal is (x, y, c), so the quotient is R/(c).
   - Then the n-gon: charts R[x,y]/(xy − ϖ), with n singular points, against FRR's `faltingsNoetherNodeCount`.
     This needs a scheme model, which is the hard part.
2. Instantiate `frrE08_self_pair_zero` on FRR's `faltingsModuliPairing N X` with K = `frrCanonicalOmegaRel`, in
   `/home/user/wt-frr1-scratch/adapt` against byte-identical copies of rr/FaltingsModuliMinimal.lean's closure. A01
   ((F_v, K) = 0, via `FaltingsHodgeFullFibreInput`) and A02 enter as hypotheses, listed as open. `hmin` is
   `FaltingsModuliMinimal` (mind FRR's double-namespace name until they fix it).
3. C01: compile the proposed shape, then the adjunction itself. This needs deg ω|_D (FRR's
   `actualRRVerticalSelfRestrictionDegree`) and χ_{κ(v)}(O_D) for vertical D.


---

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

## wF2 · M5b `ArakelovPrincipalFiniteNormFormula` (rr/FaltingsArakelovAlgebraicMeromorphicDim.lean:149) — OPEN (global half proved)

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
3. *(R3, length additivity, FRR's obstacle 1)*. At a closed point `x ∈ D`, `O = 𝒪_{X,x}` is a regular
   local ring of dimension 2, with `I_p = (π)` and `O/π = A_x`. Needed:
   `Σ_{q ∋ x} ord_q(f)·ℓ_O(O/(I_p + I_q)) = ℓ_{A_x}(A_x/a) − ℓ_{A_x}(A_x/b)`.
   Route: height-one primes of `O` are principal (FRR's `local_heightOne_principal_of_regular_dim_le_two`),
   so `O` is a UFD. Then `ã = u·∏ π_q^{ord_q}`, `ℓ_O(O/(π, g)) = ℓ_{A_x}(A_x/ḡ)`
   (`Noether.length_restrictScalars_of_surjective`), and `Ring.ord` is multiplicative on the 1-dimensional
   local domain `A_x`.
4. *(R4, bookkeeping)* Swap `Σ_q Σ_{x ∈ D∩Q}` with `Σ_{x ∈ D} Σ_{q ∋ x}`. FRR's `actualRRPrimeIdealAt`
   localizes in a fixed chart; this is wF3's `length_quotient_map_eq_localLength`. Also needed:
   `#κ(x) = #(A/m_x)` and the vanishing of the terms where `f` is a unit.

Consumer shape when 1–4 are done: `ArithCoh.Faltings.RR.arakelovPrincipalFiniteNormFormula_holds C hregular hdim f`
in an adapter `docs/consumer_patches/FaltingsArakelovPrincipalFiniteNormFormula.lean`. It is not written yet,
because items 1, 2 and 4 need FRR's private API (`actualRRPrimeIdealAt`, `actualRRDistinctPrimeMeeting_support`).

