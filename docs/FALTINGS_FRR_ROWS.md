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
Higher-rank `H⁰` covolume (item 3): NOT done. FRR's `actualRRHaarChi` takes an arbitrary realization `j`/`μ`.
The route is FRR's χ additivity applied to `⊕ J_i`, plus the rank-one case, plus `card_tensor_ringOfIntegers_eq_pow`
on torsion. It needs a decomposition `M ≅ ⊕ J_i ⊕ M_tors` (Steinitz), which Mathlib lacks, and torsion
commuting with flat base change.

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
- (b') the n-gon: for v(q₀) = n the Weierstrass node has thickness n (local ring ≅ R[[x,y]]/(xy − q₀)), and the
  minimal regular model's fibre has exactly n singular points, i.e. FRR's `faltingsNoetherNodeCount C v = v(Δ_min)`.
  Needs blow-ups (not available) or a direct model; also the existence of the Tate parameter (v(j) < 0 ⇒ the curve
  is a Tate curve over the completion, up to a quadratic twist in the non-split case).
- (c) gluing over B to an instance of FRR's `ArithCoh.Faltings.Noether.FaltingsMumfordInput C lam1 lam2 μ` at g = 1
  (field `ord : ∀ v, faltingsNoetherSectionOrd (faltingsMumfordLine lam1 lam2) s v = faltingsNoetherNodeCount C v`,
  rr/FaltingsIfaceMumford.lean); at g = 1, λ₂ = λ₁ so the Mumford line is λ₁^{⊗12}. No FRR Prop is closed by `exact`
  yet. FRR has no separate N04 Prop; N04 is that `ord` field.
Step (3) (archimedean norm comparison) stays with FRR.

## wF1 · E08 (Theorem 7(a), p.419): ⟨ω_X, ω_X⟩ = 0, genus 1 — OPEN, with a **FLAG**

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

Reduction (for the record; nothing of it is built on our side yet): (i) every fibre component D has
(ω, D) = 0 (from C01 adjunction + no (−1)-curves + Σ_D a_D(ω, D) = (ω, F_v) = deg ω_K = 0 in genus 1);
(ii) ω_K ≅ O_K, so K = div(f) + V + Σ_w c_w F_w with V vertical (A02); (iii) principal divisors are
orthogonal (M5b, FRR); (iv) H03 (`faltingsHodge_fibre_square_zero_iff`, FRR) makes V a real combination
of fibres, hence V² = 0; fibres at infinity pair to ε_w·deg = 0.

## wF1 · C01 (§5, p.410): genus(D) − 1 = ((D,D) + (D,ω))/(2 log q_v); no (−1)-curves — OPEN

Not started. Remarks: (1) for a component D with H⁰(D, O_D) = κ' ⊋ κ(v) the formula must read with
χ_{κ(v)}(O_D) (arithmetic genus over κ(v)): (D,D) + (D,ω) = −2χ_{κ(v)}(O_D)·log q_v; (2) "no exceptional
curves" is not a consequence of FRR's `FaltingsModuliSemistable` (blow-up example above): it is a
minimality hypothesis.

## wF1 · handoff (end of session 1, 2026-10-31)

Done: E09D (commit `ebb36326b`). Next, in order: (1) E09 step (2) local part — on a DVR, minimal Weierstrass
model with multiplicative reduction: v(Δ) = n and the closed fibre (after resolution) is an n-gon, i.e.
`faltingsNoetherNodeCount = v(Δ)`; reuse `weierstrass_sectionOrd`. (2) Agree with FRR on the minimality
hypothesis for E08/C01 (flag above) before stating their consumer shapes. (3) C01 adjunction needs
deg(ω|_D) for vertical D on FRR's `actualRRVerticalSelfRestrictionDegree`; no input for it exists on either
tree yet. Scratch tree for compiling adapters against FRR closures: `/home/user/wt-frr1-scratch/adapt`
(copy the closure from gifted-allen, symlink `.lake/packages`).

---

## wF2 · Z08 (§8, p.421): `FaltingsZetaSubvarietyFiniteProjection` — PROVED

Status: **proved for every field `K`** (FRR's statement has no `Infinite K` hypothesis; the finite
case is trivial with `π = 0`, `δ = #Kⁿ`).

Consumer shape: FRR's `ArithCoh.Faltings.Zeta.FaltingsZetaSubvarietyFiniteProjection K` closes by
`exact ArithCoh.Deligne.FRR.faltingsZetaSubvarietyFiniteProjection_proof K`. The theorem statement is
the `def` body verbatim and uses only Mathlib objects. The audit file holds a character-for-character
copy of FRR's `def` and checks the `exact`.

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_FRR2Z08_linear_noether.txt`, audit
`Verification/DeligneFRR2Z08Audit.lean`. Axioms: [propext, Classical.choice, Quot.sound].

Proved (namespace `ArithCoh.Deligne.FRR`):
* `FRR/AffineRootIntegral.lean`: `isIntegral_of_affine_root`. If `F(a + c·t) = 0` with `a ∈ S` and
  `F_top(c) ≠ 0`, then `t` is integral over `S`.
* `FRR/LinearNoether.lean`: `linearNoether_exists`, linear Noether normalization over an infinite field.
  From `k` elements of the image of `L : Kⁿ →ₗ A` over which `A` is integral, it produces `k' ≤ k`
  algebraically independent ones over which `A` is still integral.
* `FRR/IntegralKrullDim.lean`: `ringKrullDim_le_of_isIntegral_of_injective`. Uses going up along
  `LTSeries`.
* `FRR/CharacterCount.lean`: `card_le_of_agree_on_subalgebra`. Distinct `K`-points over a `δ`-generated
  extension number at most `δ` (Dedekind independence).
* `FRR/ZetaFiniteProjection.lean`: `finiteProjection_of_infinite` and
  `faltingsZetaSubvarietyFiniteProjection_proof`.

Note for A06 (finite linear projection of a curve to ℙ¹): `linearNoether_exists` is the affine,
linear-forms Noether normalization (any f.g. `K`-algebra, `K` infinite). It does not yet give the
projective statement A06 needs: two linear forms with no common zero on `X_σ`, with `Γ(X_σ ∩ D₊(ℓ₀))`
finite over `ℂ[ℓ₁/ℓ₀]`.

## wF2 · Z-row M5b `ArakelovPrincipalFiniteNormFormula` (rr/FaltingsArakelovAlgebraicMeromorphicDim.lean:149) — OPEN

Status: **open**. Work in progress, see the wF2 handoff below.

