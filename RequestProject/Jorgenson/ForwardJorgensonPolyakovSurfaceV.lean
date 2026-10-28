module

public import RequestProject.Jorgenson.ForwardJorgensonPolyakovSurface

/-!
# Polyakov on `X_σ`: the Duhamel potential `V`

We discharge the three analytic hypotheses of `polyakov_surface` (hderiv, hzero, hinf).
For `A_u = e^{uΦ}A` let `W_u(t) = ∑_i e^{-tλ_i(u)} Re⟨b_i, M_Φ b_i⟩_u` (`weightedHeat`),
`Z(u) = ∑_{λ_i(u)=0} Re⟨b_i, M_Φ b_i⟩_u` (`zeroModeTrace`), `a(u) = (∫Φdµ_u)/π` and
`c(u) = (1/12π)∫ΦK_u dµ_u - W_{log H}(Φ)/(8π)`.

* `integral_tsum_mul_exp`, `integral_heatVariation_div`: per `u`,
  `∫_t^∞ heatVariation(s,u)/s ds = W_u(t) - Z(u)` with `L¹` bound `‖Φ‖_∞ θ_u(t)`.
* `measurable_hvT`: joint measurability of the heat variation in `(s,u)` (Carathéodory plus
  difference quotients); `fubini_heatVariation`: `∫_t^∞ (θ_1-θ_0)/s ds = ∫₀¹ (W_u(t) - Z(u)) du`.
* `duhamelTail` `X(t) = ∫_t^∞ (θ_1-θ_0)/s`: `X' = -(θ_1-θ_0)/t` and `X → 0` at `∞`, so
  `V = X + ∫₀¹ Z` satisfies hderiv and hinf with `V_∞ = ∫₀¹ Z(u) du`.
* `seeley_weightedHeat`: the weighted Seeley expansion at each `A_u`; measurability of `a`, `Z`.
* `tendsto_duhamelTail`: dominated convergence in `u` under `UniformSeeley`
  (`|W_u(t) - a(u)/t| ≤ C` for `u ∈ [0,1]`, `t ∈ (0,t₁]`).
* `leading_eq_of_tendsto`: the abstract argument identifying `∫₀¹ a = b_1 - b_0` and `c_1 = c_0`.
* `polyakov_surface_V`, `polyakov_surface_V_curvature`, `polyakov_surface_V_flat`: the formula
  `log det Δ_{e^Φ A} - log det Δ_A = ∫₀¹ Z - (1/12π)(∫ΦK₀dµ₀ - ¼∑∫Φ_iρ_iΔ_euclΦ_i) + W_{log H}(Φ)/(8π)`.
* `integral_zeroModeTrace_of_finrank_one`, `polyakov_surface_scalar`: with one zero mode `z`,
  `∫₀¹ Z = log ‖ι_1 z‖² - log ‖z‖²` (`= log vol_1 - log vol_0` for `z = 1`).

The single analytic input not proved here is `UniformSeeley` (uniformity of the weighted Seeley
remainder over the compact conformal family).
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped InnerProductSpace Topology ENNReal

namespace ArithCoh.Jorgenson.PolyakovSurfaceV


variable {ι : Type*} {lam a : ι → ℝ} {K : ℝ}

theorem countable_of_summable_exp (h : Summable fun i => Real.exp (-lam i)) : Countable ι := by
  have hs := h.countable_support
  have : Function.support (fun i => Real.exp (-lam i)) = univ :=
    Set.eq_univ_of_forall fun i => (Real.exp_pos _).ne'
  rw [this] at hs
  exact Set.countable_univ_iff.mp hs

theorem mul_exp_le {t l : ℝ} (ht : 0 < t) :
    l * Real.exp (-t * l) ≤ 2 / t * Real.exp (-(t / 2) * l) := by
  have h1 : t * l / 2 ≤ Real.exp (t * l / 2) := by
    linarith [Real.add_one_le_exp (t * l / 2)]
  have h2 : Real.exp (-t * l) = Real.exp (-(t / 2) * l) * Real.exp (-(t * l / 2)) := by
    rw [← Real.exp_add]; ring_nf
  rw [h2, Real.exp_neg]
  have hE := Real.exp_pos (t * l / 2)
  have hE2 := Real.exp_pos (-(t / 2) * l)
  rw [show l * (Real.exp (-(t / 2) * l) * (Real.exp (t * l / 2))⁻¹) =
    (t * l / 2) / Real.exp (t * l / 2) * (2 / t) * Real.exp (-(t / 2) * l) by field_simp]
  have : (t * l / 2) / Real.exp (t * l / 2) ≤ 1 := (div_le_one hE).mpr h1
  nlinarith [mul_pos (div_pos two_pos ht) hE2]

theorem summable_mul_exp (hl : ∀ i, 0 ≤ lam i)
    (hsum : ∀ s, 0 < s → Summable fun i => Real.exp (-s * lam i)) {t : ℝ} (ht : 0 < t) :
    Summable fun i => lam i * Real.exp (-t * lam i) :=
  Summable.of_nonneg_of_le (fun i => mul_nonneg (hl i) (Real.exp_pos _).le)
    (fun _ => mul_exp_le ht) ((hsum _ (half_pos ht)).mul_left _)

theorem integral_Ioi_mul_exp {t l : ℝ} (hl : 0 < l) :
    ∫ s in Ioi t, l * Real.exp (-s * l) = Real.exp (-t * l) := by
  have h := integral_exp_mul_Ioi (a := -l) (by linarith) t
  simp_rw [show ∀ s, -s * l = -l * s from fun s => by ring]
  rw [integral_const_mul, h]
  field_simp

theorem integrableOn_Ioi_mul_exp {t l : ℝ} (hl : 0 < l) :
    IntegrableOn (fun s => l * Real.exp (-s * l)) (Ioi t) := by
  have h := integrableOn_exp_mul_Ioi (a := -l) (by linarith) t
  simp_rw [show ∀ s, -s * l = -l * s from fun s => by ring]
  exact h.const_mul l

theorem lintegral_term_le (hl : ∀ i, 0 ≤ lam i) (ha : ∀ i, |a i| ≤ K) {t : ℝ} (i : ι) :
    ∫⁻ s in Ioi t, ‖lam i * Real.exp (-s * lam i) * a i‖ₑ ≤
      ENNReal.ofReal (K * Real.exp (-t * lam i)) := by
  rcases (hl i).eq_or_lt with h0 | hpos
  · simp [← h0]
  · have hint : IntegrableOn (fun s => lam i * Real.exp (-s * lam i) * |a i|) (Ioi t) :=
      (integrableOn_Ioi_mul_exp hpos).mul_const _
    have heq : ∀ s, ‖lam i * Real.exp (-s * lam i) * a i‖ₑ =
        ENNReal.ofReal (lam i * Real.exp (-s * lam i) * |a i|) := by
      intro s
      rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs, abs_mul, abs_of_nonneg
        (mul_nonneg hpos.le (Real.exp_pos _).le)]
    simp_rw [heq]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun s =>
      mul_nonneg (mul_nonneg hpos.le (Real.exp_pos _).le) (abs_nonneg _)), integral_mul_const,
      integral_Ioi_mul_exp hpos]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (ha i) (Real.exp_pos _).le

theorem tsum_lintegral_le (hl : ∀ i, 0 ≤ lam i) (ha : ∀ i, |a i| ≤ K) (hK : 0 ≤ K)
    (hsum : ∀ s, 0 < s → Summable fun i => Real.exp (-s * lam i)) {t : ℝ} (ht : 0 < t) :
    ∑' i, ∫⁻ s in Ioi t, ‖lam i * Real.exp (-s * lam i) * a i‖ₑ ≤
      ENNReal.ofReal (K * ∑' i, Real.exp (-t * lam i)) := by
  rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg hK (Real.exp_pos _).le)
    ((hsum t ht).mul_left K)]
  exact ENNReal.tsum_le_tsum fun i => lintegral_term_le hl ha i

/-- Termwise integration of `∑ λ e^{-sλ} a` over `(t, ∞)`. -/
theorem integral_tsum_mul_exp (hl : ∀ i, 0 ≤ lam i) (ha : ∀ i, |a i| ≤ K) (hK : 0 ≤ K)
    (hsum : ∀ s, 0 < s → Summable fun i => Real.exp (-s * lam i)) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s => ∑' i, lam i * Real.exp (-s * lam i) * a i) (Ioi t) ∧
    (∫ s in Ioi t, ∑' i, lam i * Real.exp (-s * lam i) * a i) =
      (∑' i, Real.exp (-t * lam i) * a i) - ∑' i, (if lam i = 0 then a i else 0) ∧
    (∫ s in Ioi t, ‖∑' i, lam i * Real.exp (-s * lam i) * a i‖) ≤
      K * ∑' i, Real.exp (-t * lam i) := by
  haveI : Countable ι := countable_of_summable_exp (by simpa using hsum 1 one_pos)
  have hmeas : ∀ i, AEStronglyMeasurable (fun s => lam i * Real.exp (-s * lam i) * a i)
      (volume.restrict (Ioi t)) := fun i => by fun_prop
  have hfin := tsum_lintegral_le hl ha hK hsum ht
  -- measurability of the sum: continuity on `Ioi t`
  have hcont : ContinuousOn (fun s => ∑' i, lam i * Real.exp (-s * lam i) * a i) (Ioi t) := by
    refine continuousOn_tsum (u := fun i => K * (lam i * Real.exp (-t * lam i)))
      (fun i => by fun_prop) ((summable_mul_exp hl hsum ht).mul_left K) ?_
    intro i s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (hl i) (Real.exp_pos _).le), mul_comm]
    refine mul_le_mul (ha i) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hl i))
      (mul_nonneg (hl i) (Real.exp_pos _).le) hK
    nlinarith [hl i, hs.out.le]
  have hsm : AEStronglyMeasurable (fun s => ∑' i, lam i * Real.exp (-s * lam i) * a i)
      (volume.restrict (Ioi t)) := hcont.aestronglyMeasurable measurableSet_Ioi
  have hlin : ∫⁻ s in Ioi t, ‖∑' i, lam i * Real.exp (-s * lam i) * a i‖ₑ ≤
      ENNReal.ofReal (K * ∑' i, Real.exp (-t * lam i)) := by
    refine (lintegral_mono fun s => enorm_tsum_le_tsum_enorm).trans ?_
    rw [lintegral_tsum fun i => (hmeas i).enorm]
    exact hfin
  have hint : IntegrableOn (fun s => ∑' i, lam i * Real.exp (-s * lam i) * a i) (Ioi t) :=
    ⟨hsm, lt_of_le_of_lt hlin ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_, ?_⟩
  · rw [integral_tsum hmeas (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfin)]
    have hs1 : Summable fun i => Real.exp (-t * lam i) * a i :=
      Summable.of_norm_bounded ((hsum t ht).mul_right K) fun i => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (ha i) (Real.exp_pos _).le
    have hs2 : Summable fun i => (if lam i = 0 then a i else 0) :=
      Summable.of_norm_bounded ((hsum t ht).mul_right K) fun i => by
        split_ifs with h
        · rw [h, mul_zero, Real.exp_zero, one_mul, Real.norm_eq_abs]; exact ha i
        · simpa using mul_nonneg (Real.exp_pos (-t * lam i)).le hK
    rw [← hs1.tsum_sub hs2]
    congr 1; funext i
    rcases (hl i).eq_or_lt with h0 | hpos
    · simp [← h0]
    · rw [integral_mul_const, integral_Ioi_mul_exp hpos, if_neg hpos.ne']; ring
  · rw [integral_norm_eq_lintegral_enorm hsm]
    exact ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg hK (tsum_nonneg fun i => (Real.exp_pos _).le)) hlin


/-- If `X' = -θ/t` with `θ = b/t + c + O(t^α)` on `(0, τ]`, then `X - b/t + c log t` is bounded
on `(0, τ]`. -/
theorem bounded_of_twoTerm {θd X : ℝ → ℝ} {b c τ B α : ℝ} (hτ : 0 < τ) (hα : 0 < α)
    (hexp : ∀ t, 0 < t → t ≤ τ → |θd t - b / t - c| ≤ B * t ^ α)
    (hX : ∀ t, 0 < t → HasDerivAt X (-θd t / t) t) :
    ∃ M, ∀ t, 0 < t → t ≤ τ → |X t - b / t + c * Real.log t| ≤ M := by
  set g : ℝ → ℝ := fun t => X t - b / t + c * Real.log t with hg
  set g' : ℝ → ℝ := fun t => -θd t / t + b / t ^ 2 + c / t with hg'
  have hgd : ∀ t, 0 < t → HasDerivAt g (g' t) t := by
    intro t ht
    have h1 := ((hX t ht).sub ((hasDerivAt_inv ht.ne').const_mul b)).add
      ((Real.hasDerivAt_log ht.ne').const_mul c)
    convert h1 using 1
    simp only [hg']; field_simp; ring
  have hg'b : ∀ t, 0 < t → t ≤ τ → |g' t| ≤ B * t ^ (α - 1) := by
    intro t ht htτ
    have heq : g' t = -(θd t - b / t - c) / t := by
      simp only [hg']; field_simp; ring
    rw [heq, abs_div, abs_neg, abs_of_pos ht, div_le_iff₀ ht,
      Real.rpow_sub_one ht.ne', mul_div_assoc', div_mul_cancel₀ _ ht.ne']
    exact hexp t ht htτ
  have hpow : ∀ t, 0 < t → HasDerivAt (fun s => s ^ α / α) (t ^ (α - 1)) t := by
    intro t ht
    have := (Real.hasDerivAt_rpow_const (p := α) (Or.inl ht.ne')).div_const α
    convert this using 1
    field_simp
  have hD : Convex ℝ (Ioc (0 : ℝ) τ) := convex_Ioc 0 τ
  have hint : interior (Ioc (0 : ℝ) τ) = Ioo 0 τ := interior_Ioc
  have hmono (s : ℝ) (hs : s = 1 ∨ s = -1) :
      MonotoneOn (fun t => s * g t + B * (t ^ α / α)) (Ioc 0 τ) := by
    have hd : ∀ t, 0 < t → HasDerivAt (fun t => s * g t + B * (t ^ α / α))
        (s * g' t + B * t ^ (α - 1)) t :=
      fun t ht => ((hgd t ht).const_mul s).add ((hpow t ht).const_mul B)
    apply monotoneOn_of_deriv_nonneg hD
    · exact fun t ht => (hd t ht.1).continuousAt.continuousWithinAt
    · rw [hint]; exact fun t ht => (hd t ht.1).differentiableAt.differentiableWithinAt
    · rw [hint]
      intro t ht
      rw [(hd t ht.1).deriv]
      have hb := hg'b t ht.1 ht.2.le
      rcases hs with rfl | rfl
      · linarith [neg_abs_le (g' t)]
      · linarith [le_abs_self (g' t)]
  refine ⟨|g τ| + 2 * |B| * (τ ^ α / α), fun t ht htτ => ?_⟩
  have hτm : τ ∈ Ioc (0 : ℝ) τ := ⟨hτ, le_rfl⟩
  have htm : t ∈ Ioc (0 : ℝ) τ := ⟨ht, htτ⟩
  have h1 := hmono 1 (Or.inl rfl) htm hτm htτ
  have h2 := hmono (-1) (Or.inr rfl) htm hτm htτ
  have hp0 : 0 ≤ t ^ α / α := div_nonneg (Real.rpow_nonneg ht.le _) hα.le
  have hpτ : t ^ α / α ≤ τ ^ α / α :=
    div_le_div_of_nonneg_right (Real.rpow_le_rpow ht.le htτ hα.le) hα.le
  simp only at h1 h2
  change |g t| ≤ _
  rw [abs_le]
  constructor
  · nlinarith [abs_nonneg B, le_abs_self B, neg_abs_le B, neg_abs_le (g τ), le_abs_self (g τ),
      mul_le_mul_of_nonneg_left hpτ (abs_nonneg B), mul_nonneg (abs_nonneg B) hp0]
  · nlinarith [abs_nonneg B, le_abs_self B, neg_abs_le B, neg_abs_le (g τ), le_abs_self (g τ),
      mul_le_mul_of_nonneg_left hpτ (abs_nonneg B), mul_nonneg (abs_nonneg B) hp0]

/-- **Identification of the singular coefficients.** If `X' = -θ/t`, `θ = b/t + c + O(t^α)`
and `X - β/t` converges at `0⁺`, then `β = b` and `c = 0`. -/
theorem leading_eq_of_tendsto {θd X : ℝ → ℝ} {b c β ℓ τ B α : ℝ} (hτ : 0 < τ) (hα : 0 < α)
    (hexp : ∀ t, 0 < t → t ≤ τ → |θd t - b / t - c| ≤ B * t ^ α)
    (hX : ∀ t, 0 < t → HasDerivAt X (-θd t / t) t)
    (hlim : Tendsto (fun t => X t - β / t) (𝓝[>] 0) (𝓝 ℓ)) : β = b ∧ c = 0 := by
  obtain ⟨Mg, hMg⟩ := bounded_of_twoTerm hτ hα hexp hX
  set M := Mg + |ℓ| + 1
  -- `h t = (b - β)/t - c log t` is eventually bounded by `M`
  have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), |X t - β / t - ℓ| < 1 := by
    have := (Metric.tendsto_nhds.mp hlim) 1 one_pos
    filter_upwards [this] with t ht
    rwa [Real.dist_eq] at ht
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 τ := Ioc_mem_nhdsGT hτ
  have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), |(b - β) / t - c * Real.log t| ≤ M := by
    filter_upwards [hev1, hev2] with t h1 h2
    have hg := hMg t h2.1 h2.2
    have heq : (b - β) / t - c * Real.log t =
        (X t - β / t - ℓ) + ℓ - (X t - b / t + c * Real.log t) := by ring
    rw [heq]
    have := abs_sub (X t - β / t - ℓ + ℓ) (X t - b / t + c * Real.log t)
    have := abs_add_le (X t - β / t - ℓ) ℓ
    simp only [M]; linarith
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := eventually_mem_nhdsWithin
  -- multiply by `t`
  have hβ : β = b := by
    have ht0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto' 0 0 rfl)
    have h1 : Tendsto (fun t => t * ((b - β) / t - c * Real.log t)) (𝓝[>] 0) (𝓝 0) := by
      have hM : Tendsto (fun t : ℝ => M * t) (𝓝[>] 0) (𝓝 0) := by
        simpa using ht0.const_mul M
      refine squeeze_zero_norm' ?_ hM
      filter_upwards [hbound, hpos] with t hb ht
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos ht, mul_comm]
      exact mul_le_mul_of_nonneg_right hb ht.le
    have h2 : Tendsto (fun t => c * (Real.log t * t ^ (1 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_log_mul_rpow_nhdsGT_zero one_pos).const_mul c
    have h3 : Tendsto (fun t => t * ((b - β) / t - c * Real.log t) +
        c * (Real.log t * t ^ (1 : ℝ))) (𝓝[>] 0) (𝓝 (b - β)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hpos] with t ht
      rw [Real.rpow_one]; field_simp; ring
    have := tendsto_nhds_unique h3 (by simpa using h1.add h2)
    linarith
  refine ⟨hβ, ?_⟩
  by_contra hc
  have hcpos : 0 < |c| := abs_pos.mpr hc
  have hev3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), Real.log t < -((M + 1) / |c|) :=
    Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot _)
  obtain ⟨t, h1, h3⟩ := (hbound.and hev3).exists
  rw [hβ, sub_self, zero_div, zero_sub, abs_neg, abs_mul] at h1
  have hM : 0 ≤ M := (mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans h1
  have hq : 0 ≤ (M + 1) / |c| := div_nonneg (by linarith) hcpos.le
  have hlog : (M + 1) / |c| < |Real.log t| := by
    rw [abs_of_neg (a := Real.log t) (by linarith)]
    linarith
  have := (div_lt_iff₀' hcpos).mp hlog
  linarith

/-- On a one-dimensional subspace, the diagonal sum over a unit vector is the Rayleigh quotient
of any nonzero vector. -/
theorem sum_re_inner_of_finrank_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S : Submodule ℂ E) (hS : Module.finrank ℂ S = 1) {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι = 1) (e : ι → E) (he : ∀ k, e k ∈ S) (hn : ∀ k, ‖e k‖ = 1)
    (X : E →L[ℂ] E) {s : E} (hs : s ∈ S) (hs0 : s ≠ 0) :
    ∑ k, (⟪e k, X (e k)⟫_ℂ).re = (⟪s, X s⟫_ℂ).re / ‖s‖ ^ 2 := by
  obtain ⟨k₀, hk₀⟩ := Fintype.card_eq_one_iff.mp hcard
  rw [Fintype.sum_eq_single k₀ fun j hj => absurd (hk₀ j) hj]
  have hb0 : (⟨e k₀, he k₀⟩ : S) ≠ 0 := by
    intro h
    have h' := congrArg Subtype.val h
    have := hn k₀
    simp only [Submodule.coe_zero] at h'
    rw [h', norm_zero] at this; exact zero_ne_one this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hb0).mp hS ⟨s, hs⟩
  have hsc : s = c • e k₀ := by
    have := congrArg Subtype.val hc; simpa using this.symm
  have hc0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hsc; exact hs0 hsc
  rw [hsc, norm_smul, hn k₀, mul_one, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hc0)
  field_simp

end ArithCoh.Jorgenson.PolyakovSurfaceV

namespace ArithCoh.Archimedean

open ArithCoh.Jorgenson.ZetaContinuity ArithCoh.Jorgenson.PolyakovSurface
  ArithCoh.Jorgenson.PolyakovSurfaceV

set_option synthInstance.maxHeartbeats 400000

variable {K : Type} [Field K] [NumberField K]
  {C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (genericFibreMap C)} {L : C.X.Modules}

local instance polyakovSurfaceVPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- The diagonal weight coefficient `c_i(u) = Re ⟨b_i, M_Φ b_i⟩_{A_u}`. -/
def ComplexFibreSmoothWeight.weightCoeff (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ)
    (i : ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P (W.conformalArea A u) H) : ℝ :=
  (⟪complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P (W.conformalArea A u) H i,
    W.l2Mul P (W.conformalArea A u) H
      (complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P (W.conformalArea A u) H i)⟫_ℂ).re

/-- The weighted heat trace `W_u(t) = ∑_i e^{-tλ_i(u)} Re⟨b_i, M_Φ b_i⟩_u`. -/
def ComplexFibreSmoothWeight.weightedHeat (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (t u : ℝ) : ℝ :=
  ∑' i, Real.exp (-t * W.lam P A H u i) * W.weightCoeff P A H u i

/-- The zero-mode part `Z(u) = ∑_{λ_i(u) = 0} Re⟨b_i, M_Φ b_i⟩_u` (`= W_u(∞)`). -/
def ComplexFibreSmoothWeight.zeroModeTrace (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) : ℝ :=
  ∑' i, if W.lam P A H u i = 0 then W.weightCoeff P A H u i else 0

theorem ComplexFibreSmoothWeight.abs_weightCoeff_le (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) (i : ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P (W.conformalArea A u) H) :
    |W.weightCoeff P A H u i| ≤ W.bound := by
  unfold ComplexFibreSmoothWeight.weightCoeff
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  have hb := (complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P
    (W.conformalArea A u) H).orthonormal.norm_eq_one i
  rw [hb, one_mul]
  refine ((W.l2Mul P (W.conformalArea A u) H).le_opNorm _).trans ?_
  rw [hb, mul_one]
  exact W.l2Mul_norm_le P (W.conformalArea A u) H

theorem ComplexFibreSmoothWeight.heatVariation_div (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {s : ℝ} (hs : 0 < s) (u : ℝ) :
    W.heatVariation P A H s u / s =
      ∑' i, W.lam P A H u i * Real.exp (-s * W.lam P A H u i) * W.weightCoeff P A H u i := by
  unfold ComplexFibreSmoothWeight.heatVariation
  rw [div_eq_iff hs.ne', mul_comm, ← tsum_mul_left]
  congr 1; funext i
  unfold ComplexFibreSmoothWeight.weightCoeff
  ring

/-- Per-`u` termwise integration: `∫_t^∞ (heatVariation(s,u)/s) ds = W_u(t) - Z(u)`. -/
theorem ComplexFibreSmoothWeight.integral_heatVariation_div (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {t : ℝ} (ht : 0 < t) (u : ℝ) :
    IntegrableOn (fun s => W.heatVariation P A H s u / s) (Ioi t) ∧
    (∫ s in Ioi t, W.heatVariation P A H s u / s) =
      W.weightedHeat P A H t u - W.zeroModeTrace P A H u ∧
    (∫ s in Ioi t, ‖W.heatVariation P A H s u / s‖) ≤ W.bound * W.heatTrace P A H t u := by
  obtain ⟨h1, h2, h3⟩ := integral_tsum_mul_exp (lam := W.lam P A H u) (a := W.weightCoeff P A H u)
    (fun i => complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg C σ hSmooth L P
      (W.conformalArea A u) H i)
    (W.abs_weightCoeff_le P A H u) W.bound_nonneg (fun s hs => W.heat_summable P A H hs u) ht
  have hcongr : EqOn (fun s => W.heatVariation P A H s u / s)
      (fun s => ∑' i, W.lam P A H u i * Real.exp (-s * W.lam P A H u i) * W.weightCoeff P A H u i)
      (Ioi t) := fun s hs => W.heatVariation_div P A H (ht.trans hs) u
  refine ⟨h1.congr_fun hcongr.symm measurableSet_Ioi, ?_, ?_⟩
  · rw [setIntegral_congr_fun measurableSet_Ioi hcongr, h2]; rfl
  · rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs => congrArg norm (hcongr hs))]
    exact h3

/-- The heat trace is continuous in time on `(0, ∞)`. -/
theorem ComplexFibreSmoothWeight.heatTrace_continuousOn (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) : ContinuousOn (fun s => W.heatTrace P A H s u) (Ioi 0) := by
  intro s₀ hs₀
  have hs₂ : 0 < s₀ / 2 := half_pos hs₀
  have hc : ContinuousOn (fun s => W.heatTrace P A H s u) (Ioi (s₀ / 2)) := by
    refine continuousOn_tsum (u := fun i => Real.exp (-(s₀ / 2) * W.lam P A H u i))
      (fun i => by fun_prop) (W.heat_summable P A H hs₂ u) ?_
    intro i s hs
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    have := complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg C σ hSmooth L P
      (W.conformalArea A u) H i
    nlinarith [hs.out]
  exact (hc.continuousAt (Ioi_mem_nhds (by linarith [hs₀.out]))).continuousWithinAt


theorem ComplexFibreSmoothWeight.heatTrace_continuous_u (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {s : ℝ} (hs : 0 < s) : Continuous (fun u => W.heatTrace P A H s u) :=
  continuous_iff_continuousAt.2 fun u => (W.heatTrace_hasDerivAt P A H hs u).continuousAt

/-- The heat variation truncated below at time `t`, divided by time. -/
def ComplexFibreSmoothWeight.hvT (W : ComplexFibreSmoothWeight C σ hSmooth L) (t : ℝ)
    (p : ℝ × ℝ) : ℝ :=
  W.heatVariation P A H (max p.1 t) p.2 / max p.1 t

/-- **Joint measurability** of the (truncated) heat variation in `(s, u)`. -/
theorem ComplexFibreSmoothWeight.measurable_hvT (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {t : ℝ} (ht : 0 < t) : Measurable (W.hvT P A H t) := by
  have hmax : ∀ s : ℝ, 0 < max s t := fun s => lt_of_lt_of_le ht (le_max_right _ _)
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ℝ → ℝ → ℝ, Θ = fun u s => W.heatTrace P A H (max s t) u := ⟨_, rfl⟩
  have hΘm : Measurable (Function.uncurry Θ) := by
    subst hΘ
    refine measurable_uncurry_of_continuous_of_measurable
      (fun s => W.heatTrace_continuous_u P A H (hmax s)) (fun u => ?_)
    have hc : Continuous (fun s : ℝ => W.heatTrace P A H (max s t) u) :=
      (W.heatTrace_continuousOn P A H u).comp_continuous (continuous_id.max continuous_const)
        (fun s => hmax s)
    exact hc.measurable
  obtain ⟨Dn, hDn⟩ : ∃ Dn : ℕ → ℝ × ℝ → ℝ, Dn = fun (n : ℕ) (p : ℝ × ℝ) =>
      ((1 : ℝ) / ((n : ℝ) + 1))⁻¹ * (Θ (p.2 + 1 / ((n : ℝ) + 1)) p.1 - Θ p.2 p.1) := ⟨_, rfl⟩
  have hDm : ∀ n, Measurable (Dn n) := by
    intro n
    have h1 : Measurable fun p : ℝ × ℝ => Θ (p.2 + 1 / ((n : ℝ) + 1)) p.1 :=
      hΘm.comp ((measurable_snd.add_const _).prodMk measurable_fst)
    have h2 : Measurable fun p : ℝ × ℝ => Θ p.2 p.1 :=
      hΘm.comp (measurable_snd.prodMk measurable_fst)
    rw [hDn]
    exact (h1.sub h2).const_mul _
  have hseq : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity⟩
  have hlim : Tendsto Dn atTop (𝓝 fun p : ℝ × ℝ => W.heatVariation P A H (max p.1 t) p.2) := by
    rw [tendsto_pi_nhds]
    intro p
    have hd := (W.heatTrace_hasDerivAt P A H (hmax p.1) p.2).tendsto_slope_zero_right
    refine (hd.comp hseq).congr fun n => ?_
    rw [hDn, hΘ]
    simp only [Function.comp_apply, smul_eq_mul]
  have hv : Measurable fun p : ℝ × ℝ => W.heatVariation P A H (max p.1 t) p.2 :=
    measurable_of_tendsto_metrizable hDm hlim
  exact hv.div (measurable_fst.max measurable_const)


theorem ComplexFibreSmoothWeight.exists_heatTrace_bound (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {t : ℝ} (ht : 0 < t) : ∃ Θ : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, W.heatTrace P A H t u ≤ Θ := by
  obtain ⟨Θ, hΘ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (W.heatTrace_continuous_u P A H ht).continuousOn
  exact ⟨Θ, fun u hu => (le_abs_self _).trans (hΘ u hu)⟩

theorem ComplexFibreSmoothWeight.hvT_of_lt (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {t s : ℝ} (hs : t < s) (u : ℝ) :
    W.hvT P A H t (s, u) = W.heatVariation P A H s u / s := by
  simp only [ComplexFibreSmoothWeight.hvT, max_eq_left hs.le]

/-- **Fubini for the Duhamel potential.** For `t > 0`,
`∫_t^∞ (θ_1(s) - θ_0(s))/s ds = ∫₀¹ ∫_t^∞ heatVariation(s,u)/s ds du`. -/
theorem ComplexFibreSmoothWeight.fubini_heatVariation (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s => (W.heatTrace P A H s 1 - W.heatTrace P A H s 0) / s) (Ioi t) ∧
    (∫ s in Ioi t, (W.heatTrace P A H s 1 - W.heatTrace P A H s 0) / s) =
      ∫ u in (0 : ℝ)..1, ∫ s in Ioi t, W.heatVariation P A H s u / s := by
  have hm := W.measurable_hvT P A H ht
  obtain ⟨Θ, hΘ⟩ := W.exists_heatTrace_bound P A H ht
  have hEq : ∀ u, EqOn (fun s => W.hvT P A H t (s, u)) (fun s => W.heatVariation P A H s u / s)
      (Ioi t) := fun u s hs => W.hvT_of_lt P A H hs u
  have hint : Integrable (W.hvT P A H t)
      ((volume.restrict (Ioi t)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [integrable_prod_iff' hm.aestronglyMeasurable]
    constructor
    · exact Eventually.of_forall fun u =>
        (W.integral_heatVariation_div P A H ht u).1.congr_fun (hEq u).symm measurableSet_Ioi
    · refine IntegrableOn.of_bound measure_Ioc_lt_top
        (hm.norm.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioi t))).aestronglyMeasurable
        (W.bound * Θ) ?_
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun u hu => ?_)
      have hn : ∫ s in Ioi t, ‖W.hvT P A H t (s, u)‖ =
          ∫ s in Ioi t, ‖W.heatVariation P A H s u / s‖ :=
        setIntegral_congr_fun measurableSet_Ioi fun s hs => congrArg norm (hEq u hs)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _), hn]
      exact (W.integral_heatVariation_div P A H ht u).2.2.trans
        (mul_le_mul_of_nonneg_left (hΘ u ⟨hu.1.le, hu.2⟩) W.bound_nonneg)
  have hinner : ∀ s ∈ Ioi t, (∫ u in Ioc (0 : ℝ) 1, W.hvT P A H t (s, u)) =
      (W.heatTrace P A H s 1 - W.heatTrace P A H s 0) / s := by
    intro s hs
    have hs0 : 0 < s := ht.trans hs
    rw [W.heatTrace_sub_eq_integral P A H hs0, intervalIntegral.integral_of_le zero_le_one,
      ← integral_div]
    exact integral_congr_ae (Eventually.of_forall fun u => W.hvT_of_lt P A H hs u)
  constructor
  · have h1 : IntegrableOn (fun s => ∫ u in Ioc (0 : ℝ) 1, W.hvT P A H t (s, u)) (Ioi t) :=
      hint.integral_prod_left
    exact h1.congr_fun hinner measurableSet_Ioi
  · rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_fun measurableSet_Ioi hinner]
    have hsw := integral_integral_swap (f := fun s u => W.hvT P A H t (s, u)) hint
    rw [hsw]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    exact setIntegral_congr_fun measurableSet_Ioi (hEq u)


/-- The Duhamel tail `X(t) = ∫_t^∞ (θ_1(s) - θ_0(s))/s ds`. -/
def ComplexFibreSmoothWeight.duhamelTail (W : ComplexFibreSmoothWeight C σ hSmooth L) (t : ℝ) : ℝ :=
  ∫ s in Ioi t, (W.heatTrace P A H s 1 - W.heatTrace P A H s 0) / s

theorem ComplexFibreSmoothWeight.duhamelTail_split (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    W.duhamelTail P A H a = (∫ s in a..b, (W.heatTrace P A H s 1 - W.heatTrace P A H s 0) / s) +
      W.duhamelTail P A H b := by
  have hi := (W.fubini_heatVariation P A H ha).1
  unfold ComplexFibreSmoothWeight.duhamelTail
  rw [intervalIntegral.integral_of_le hab, ← setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
    (hi.mono_set (Ioi_subset_Ioi hab)), Ioc_union_Ioi_eq_Ioi hab]

theorem ComplexFibreSmoothWeight.heatDiff_continuousOn (W : ComplexFibreSmoothWeight C σ hSmooth L) :
    ContinuousOn (fun s => (W.heatTrace P A H s 1 - W.heatTrace P A H s 0) / s) (Ioi 0) :=
  ((W.heatTrace_continuousOn P A H 1).sub (W.heatTrace_continuousOn P A H 0)).div
    continuousOn_id fun _ hs => (ne_of_gt hs)

/-- `X'(t) = -(θ_1(t) - θ_0(t))/t`. -/
theorem ComplexFibreSmoothWeight.duhamelTail_hasDerivAt (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (W.duhamelTail P A H)
      (-((W.heatTrace P A H t 1 - W.heatTrace P A H t 0) / t)) t := by
  have ha : 0 < t / 2 := half_pos ht
  have hi := (W.fubini_heatVariation P A H ha).1
  have hc := W.heatDiff_continuousOn P A H
  have hd : HasDerivAt (fun b => ∫ s in t / 2..b,
      (W.heatTrace P A H s 1 - W.heatTrace P A H s 0) / s)
      ((W.heatTrace P A H t 1 - W.heatTrace P A H t 0) / t) t := by
    apply intervalIntegral.integral_hasDerivAt_right
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      exact hi.mono_set Ioc_subset_Ioi_self
    · exact hc.stronglyMeasurableAtFilter isOpen_Ioi t ht
    · exact hc.continuousAt (Ioi_mem_nhds ht)
  have h2 := hd.const_sub (W.duhamelTail P A H (t / 2))
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (show t / 2 < t by linarith)] with b hb
  rw [W.duhamelTail_split P A H ha hb.out.le]
  ring

theorem ComplexFibreSmoothWeight.duhamelTail_tendsto (W : ComplexFibreSmoothWeight C σ hSmooth L) :
    Tendsto (W.duhamelTail P A H) atTop (𝓝 0) := by
  have hi := (W.fubini_heatVariation P A H one_pos).1
  have h := intervalIntegral_tendsto_integral_Ioi 1 hi tendsto_id
  have h2 : Tendsto (fun b => W.duhamelTail P A H 1 -
      ∫ s in (1 : ℝ)..b, (W.heatTrace P A H s 1 - W.heatTrace P A H s 0) / s) atTop
      (𝓝 (W.duhamelTail P A H 1 - W.duhamelTail P A H 1)) := tendsto_const_nhds.sub h
  rw [sub_self] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with b hb
  rw [W.duhamelTail_split P A H one_pos hb]
  ring


/-- The weighted area coefficient `a(u) = (∫ Φ dµ_u)/π`. -/
def ComplexFibreSmoothWeight.areaCoeff (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ) : ℝ :=
  (complexFibreWeightedHeatAreaIntegral C σ hSmooth L P (W.conformalArea A u) (W.charts P)).re /
    Real.pi

/-- The weighted constant coefficient
`c(u) = (1/12π) ∫ Φ K_u dµ_u - W_{log H}(Φ)/(8π)`. -/
def ComplexFibreSmoothWeight.constCoeff (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ) : ℝ :=
  (complexFibreWeightedCurvatureIntegral C σ hSmooth L P (W.conformalArea A u) (W.charts P)).re /
      (12 * Real.pi) -
    (complexFibreWeightedHeatLineLogIntegral C σ hSmooth L P H (W.charts P)).re / (8 * Real.pi)

/-- **Weighted Seeley expansion at each conformal metric** (real form):
`|W_u(t) - a(u)/t - c(u)| ≤ B √t` for small `t`. -/
theorem ComplexFibreSmoothWeight.seeley_weightedHeat (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) : ∃ τ > 0, ∃ B ≥ 0, ∀ t > 0, t ≤ τ →
      |W.weightedHeat P A H t u - W.areaCoeff P A u / t - W.constCoeff P A H u| ≤
        B * Real.sqrt t := by
  obtain ⟨τ, hτ, -, B, hB, h⟩ := W.exists_spectral_seeley P (W.conformalArea A u) H
  refine ⟨τ, hτ, B, hB, fun t ht htτ => ?_⟩
  obtain ⟨hs, hb⟩ := h t ht htτ
  refine le_trans (le_of_eq ?_) ((Complex.abs_re_le_norm _).trans hb)
  rw [Complex.sub_re, Complex.re_tsum hs.of_norm, Complex.sub_re, Complex.add_re,
    Complex.div_ofReal_re, Complex.div_ofReal_re, Complex.div_ofReal_re]
  unfold ComplexFibreSmoothWeight.weightedHeat ComplexFibreSmoothWeight.areaCoeff
    ComplexFibreSmoothWeight.constCoeff ComplexFibreSmoothWeight.weightCoeff
  simp only [Complex.re_ofReal_mul]
  congr 1
  rw [div_div]
  ring

theorem ComplexFibreSmoothWeight.tendsto_weightedHeat (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) : Tendsto (fun t => W.weightedHeat P A H t u - W.areaCoeff P A u / t) (𝓝[>] 0)
      (𝓝 (W.constCoeff P A H u)) := by
  obtain ⟨τ, hτ, B, hB, h⟩ := W.seeley_weightedHeat P A H u
  have hs : Tendsto (fun t : ℝ => B * Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuous_sqrt.tendsto 0).const_mul B).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hs
  filter_upwards [Ioc_mem_nhdsGT hτ] with t ht
  rw [Real.norm_eq_abs]
  exact h t ht.1 ht.2

theorem ComplexFibreSmoothWeight.tendsto_mul_weightedHeat
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ) :
    Tendsto (fun t => t * W.weightedHeat P A H t u) (𝓝[>] 0) (𝓝 (W.areaCoeff P A u)) := by
  have h := W.tendsto_weightedHeat P A H u
  have ht0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto' 0 0 rfl)
  have h2 := (ht0.mul h).add (tendsto_const_nhds (x := W.areaCoeff P A u))
  rw [zero_mul, zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  have : t ≠ 0 := ne_of_gt ht
  field_simp
  ring

theorem ComplexFibreSmoothWeight.abs_weightedHeat_le (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {t : ℝ} (ht : 0 < t) (u : ℝ) :
    |W.weightedHeat P A H t u| ≤ W.bound * W.heatTrace P A H t u := by
  have hs := W.heat_summable P A H ht u
  rw [← Real.norm_eq_abs]
  have hh : HasSum (fun i => W.bound * Real.exp (-t * W.lam P A H u i))
      (W.bound * W.heatTrace P A H t u) := hs.hasSum.mul_left _
  refine tsum_of_norm_bounded hh fun i => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (W.abs_weightCoeff_le P A H u i) (Real.exp_pos _).le

theorem ComplexFibreSmoothWeight.abs_zeroModeTrace_le (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) : |W.zeroModeTrace P A H u| ≤ W.bound * W.heatTrace P A H 1 u := by
  have hs := W.heat_summable P A H one_pos u
  rw [← Real.norm_eq_abs]
  have hh : HasSum (fun i => W.bound * Real.exp (-1 * W.lam P A H u i))
      (W.bound * W.heatTrace P A H 1 u) := hs.hasSum.mul_left _
  refine tsum_of_norm_bounded hh fun i => ?_
  split_ifs with h
  · rw [h, mul_zero, Real.exp_zero, mul_one, Real.norm_eq_abs]
    exact W.abs_weightCoeff_le P A H u i
  · simpa using mul_nonneg W.bound_nonneg (Real.exp_pos (-1 * W.lam P A H u i)).le


theorem intervalIntegrable_zero_one_of_bound {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    (M : ℝ) (h : ∀ u ∈ Icc (0 : ℝ) 1, |f u| ≤ M) : IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine IntegrableOn.of_bound measure_Ioc_lt_top hf.restrict M ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun u hu => ?_)
  rw [Real.norm_eq_abs]; exact h u ⟨hu.1.le, hu.2⟩

/-- `R(t,u) = ∫_t^∞ heatVariation(s,u)/s ds`, in a jointly measurable presentation. -/
def ComplexFibreSmoothWeight.tailCoeff (W : ComplexFibreSmoothWeight C σ hSmooth L) (t u : ℝ) : ℝ :=
  ∫ s in Ioi t, W.hvT P A H t (s, u)

theorem ComplexFibreSmoothWeight.tailCoeff_eq (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {t : ℝ} (ht : 0 < t) (u : ℝ) :
    W.tailCoeff P A H t u = W.weightedHeat P A H t u - W.zeroModeTrace P A H u := by
  unfold ComplexFibreSmoothWeight.tailCoeff
  rw [setIntegral_congr_fun measurableSet_Ioi fun s hs => W.hvT_of_lt P A H hs u]
  exact (W.integral_heatVariation_div P A H ht u).2.1

theorem ComplexFibreSmoothWeight.stronglyMeasurable_tailCoeff
    (W : ComplexFibreSmoothWeight C σ hSmooth L) {t : ℝ} (ht : 0 < t) :
    StronglyMeasurable (W.tailCoeff P A H t) :=
  (W.measurable_hvT P A H ht).stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioi t))

theorem ComplexFibreSmoothWeight.duhamelTail_eq_integral (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {t : ℝ} (ht : 0 < t) :
    W.duhamelTail P A H t = ∫ u in (0 : ℝ)..1, W.tailCoeff P A H t u := by
  rw [ComplexFibreSmoothWeight.duhamelTail, (W.fubini_heatVariation P A H ht).2]
  refine intervalIntegral.integral_congr fun u _ => ?_
  unfold ComplexFibreSmoothWeight.tailCoeff
  exact (setIntegral_congr_fun measurableSet_Ioi fun s hs => W.hvT_of_lt P A H hs u).symm

theorem tendsto_inv_succ_nhdsGT : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall fun n => show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity⟩

include H in
theorem ComplexFibreSmoothWeight.measurable_areaCoeff (W : ComplexFibreSmoothWeight C σ hSmooth L) :
    Measurable (W.areaCoeff P A) := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) (u : ℝ) =>
    1 / ((n : ℝ) + 1) * W.tailCoeff P A H (1 / ((n : ℝ) + 1)) u)
    (fun n => ((W.stronglyMeasurable_tailCoeff P A H (hpos n)).measurable.const_mul _))
    (tendsto_pi_nhds.mpr fun u => ?_)
  have h1 := (W.tendsto_mul_weightedHeat P A H u).comp tendsto_inv_succ_nhdsGT
  have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) * W.zeroModeTrace P A H u) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (W.zeroModeTrace P A H u)
  have h3 := h1.sub h2
  rw [sub_zero] at h3
  refine h3.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [W.tailCoeff_eq P A H (hpos n)]
  ring

theorem ComplexFibreSmoothWeight.constCoeff_eq (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ) :
    W.constCoeff P A H u =
      (complexFibreWeightedCurvatureIntegral C σ hSmooth L P A (W.charts P)).re / (12 * Real.pi) -
        u * (W.weightedLaplacianIntegral P (W.charts P)).re / (24 * Real.pi) -
      (complexFibreWeightedHeatLineLogIntegral C σ hSmooth L P H (W.charts P)).re / (8 * Real.pi) := by
  unfold ComplexFibreSmoothWeight.constCoeff
  rw [W.weightedCurvatureIntegral_conformal P A u (W.charts P)
    (fun i => (W.charts_contDiffOn P i).continuousOn)]
  simp only [Complex.sub_re, Complex.mul_re, Complex.div_re]
  norm_num
  field_simp
  ring

theorem ComplexFibreSmoothWeight.continuous_constCoeff (W : ComplexFibreSmoothWeight C σ hSmooth L) :
    Continuous (W.constCoeff P A H) := by
  have : W.constCoeff P A H = fun u =>
      (complexFibreWeightedCurvatureIntegral C σ hSmooth L P A (W.charts P)).re / (12 * Real.pi) -
        u * (W.weightedLaplacianIntegral P (W.charts P)).re / (24 * Real.pi) -
      (complexFibreWeightedHeatLineLogIntegral C σ hSmooth L P H (W.charts P)).re / (8 * Real.pi) :=
    funext (W.constCoeff_eq P A H)
  rw [this]
  fun_prop

theorem ComplexFibreSmoothWeight.measurable_zeroModeTrace
    (W : ComplexFibreSmoothWeight C σ hSmooth L) : Measurable (W.zeroModeTrace P A H) := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) (u : ℝ) =>
    W.constCoeff P A H u - (W.tailCoeff P A H (1 / ((n : ℝ) + 1)) u -
      W.areaCoeff P A u / (1 / ((n : ℝ) + 1))))
    (fun n => (W.continuous_constCoeff P A H).measurable.sub
      ((W.stronglyMeasurable_tailCoeff P A H (hpos n)).measurable.sub
        ((W.measurable_areaCoeff P A H).div_const _)))
    (tendsto_pi_nhds.mpr fun u => ?_)
  have h1 := (W.tendsto_weightedHeat P A H u).comp tendsto_inv_succ_nhdsGT
  have h3 := (tendsto_const_nhds (x := W.constCoeff P A H u)).sub
    (h1.sub (tendsto_const_nhds (x := W.zeroModeTrace P A H u)))
  rw [show W.constCoeff P A H u - (W.constCoeff P A H u - W.zeroModeTrace P A H u) =
    W.zeroModeTrace P A H u by ring] at h3
  refine h3.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [W.tailCoeff_eq P A H (hpos n)]
  ring


/-- **u-uniform Seeley bound** for the conformal family (the one analytic input not proved here):
`|W_u(t) - a(u)/t| ≤ C` for all `u ∈ [0,1]` and `t ∈ (0, t₁]`. It holds as soon as the
remainder constants of the weighted Seeley expansion (`exists_spectral_seeley`) can be chosen
uniformly over the compact family `e^{uΦ}A`, `u ∈ [0,1]`. -/
def ComplexFibreSmoothWeight.UniformSeeley (W : ComplexFibreSmoothWeight C σ hSmooth L) : Prop :=
  ∃ Cu t₁ : ℝ, 0 < t₁ ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, 0 < t → t ≤ t₁ →
    |W.weightedHeat P A H t u - W.areaCoeff P A u / t| ≤ Cu

theorem ComplexFibreSmoothWeight.intervalIntegrable_zeroModeTrace
    (W : ComplexFibreSmoothWeight C σ hSmooth L) :
    IntervalIntegrable (W.zeroModeTrace P A H) volume 0 1 := by
  obtain ⟨Θ, hΘ⟩ := W.exists_heatTrace_bound P A H one_pos
  exact intervalIntegrable_zero_one_of_bound (W.measurable_zeroModeTrace P A H).aestronglyMeasurable
    (W.bound * Θ) fun u hu => (W.abs_zeroModeTrace_le P A H u).trans
      (mul_le_mul_of_nonneg_left (hΘ u hu) W.bound_nonneg)

/-- **Dominated convergence in `u`.** Under the uniform Seeley bound,
`X(t) - (∫₀¹ a)/t → ∫₀¹ (c(u) - Z(u)) du` as `t → 0⁺`. -/
theorem ComplexFibreSmoothWeight.tendsto_duhamelTail (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (hU : W.UniformSeeley P A H) :
    IntervalIntegrable (W.areaCoeff P A) volume 0 1 ∧
    Tendsto (fun t => W.duhamelTail P A H t - (∫ u in (0 : ℝ)..1, W.areaCoeff P A u) / t)
      (𝓝[>] 0) (𝓝 (∫ u in (0 : ℝ)..1, (W.constCoeff P A H u - W.zeroModeTrace P A H u))) := by
  obtain ⟨Cu, t₁, ht₁, hU⟩ := hU
  obtain ⟨Θ1, hΘ1⟩ := W.exists_heatTrace_bound P A H one_pos
  obtain ⟨Θt, hΘt⟩ := W.exists_heatTrace_bound P A H ht₁
  have hK := W.bound_nonneg
  have hZ : ∀ u ∈ Icc (0 : ℝ) 1, |W.zeroModeTrace P A H u| ≤ W.bound * Θ1 := fun u hu =>
    (W.abs_zeroModeTrace_le P A H u).trans (mul_le_mul_of_nonneg_left (hΘ1 u hu) hK)
  -- `a` is bounded on `[0,1]`
  have ha : ∀ u ∈ Icc (0 : ℝ) 1, |W.areaCoeff P A u| ≤ t₁ * (Cu + W.bound * Θt) := by
    intro u hu
    have h1 := hU u hu t₁ ht₁ le_rfl
    have h2 := (W.abs_weightedHeat_le P A H ht₁ u).trans
      (mul_le_mul_of_nonneg_left (hΘt u hu) hK)
    have h3 : |W.areaCoeff P A u / t₁| ≤ Cu + W.bound * Θt := by
      have := abs_sub (W.weightedHeat P A H t₁ u) (W.weightedHeat P A H t₁ u - W.areaCoeff P A u / t₁)
      rw [sub_sub_cancel] at this
      linarith
    rw [abs_div, abs_of_pos ht₁, div_le_iff₀ ht₁] at h3
    linarith
  have hai : IntervalIntegrable (W.areaCoeff P A) volume 0 1 :=
    intervalIntegrable_zero_one_of_bound (W.measurable_areaCoeff P A H).aestronglyMeasurable _ ha
  refine ⟨hai, ?_⟩
  have hdct : Tendsto (fun t => ∫ u in (0 : ℝ)..1,
      (W.tailCoeff P A H t u - W.areaCoeff P A u / t)) (𝓝[>] 0)
      (𝓝 (∫ u in (0 : ℝ)..1, (W.constCoeff P A H u - W.zeroModeTrace P A H u))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => Cu + W.bound * Θ1) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [eventually_mem_nhdsWithin] with t ht
      exact ((W.stronglyMeasurable_tailCoeff P A H ht).measurable.sub
        ((W.measurable_areaCoeff P A H).div_const t)).aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT ht₁] with t ht
      refine Eventually.of_forall fun u hu => ?_
      rw [uIoc_of_le zero_le_one] at hu
      have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      rw [W.tailCoeff_eq P A H ht.1, Real.norm_eq_abs,
        show W.weightedHeat P A H t u - W.zeroModeTrace P A H u - W.areaCoeff P A u / t =
          (W.weightedHeat P A H t u - W.areaCoeff P A u / t) - W.zeroModeTrace P A H u by ring]
      exact (abs_sub _ _).trans (add_le_add (hU u hu' t ht.1 ht.2) (hZ u hu'))
    · refine Eventually.of_forall fun u _ => ?_
      refine ((W.tendsto_weightedHeat P A H u).sub
        (tendsto_const_nhds (x := W.zeroModeTrace P A H u))).congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with t ht
      rw [W.tailCoeff_eq P A H ht]
      ring
  refine hdct.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  obtain ⟨Θ, hΘ⟩ := W.exists_heatTrace_bound P A H ht
  have hRi : IntervalIntegrable (W.tailCoeff P A H t) volume 0 1 := by
    refine intervalIntegrable_zero_one_of_bound
      (W.stronglyMeasurable_tailCoeff P A H ht).aestronglyMeasurable
      (W.bound * Θ + W.bound * Θ1) fun u hu => ?_
    rw [W.tailCoeff_eq P A H ht]
    exact (abs_sub _ _).trans (add_le_add ((W.abs_weightedHeat_le P A H ht u).trans
      (mul_le_mul_of_nonneg_left (hΘ u hu) hK)) (hZ u hu))
  rw [intervalIntegral.integral_sub hRi (hai.div_const t), intervalIntegral.integral_div,
    W.duhamelTail_eq_integral P A H ht]


local notation "TT" => complexFibreIntegratedHeatTwoTermExpansion C σ hSmooth L P

/-- The two-term expansion of the heat-trace difference `θ_1 - θ_0`. -/
theorem ComplexFibreSmoothWeight.heatDiff_twoTerm (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (t : ℝ) (ht : 0 < t)
    (htτ : t ≤ min (TT (W.conformalArea A 1) H).time (TT (W.conformalArea A 0) H).time) :
    |(W.heatTrace P A H t 1 - W.heatTrace P A H t 0) -
        ((TT (W.conformalArea A 1) H).leading - (TT (W.conformalArea A 0) H).leading) / t -
        ((TT (W.conformalArea A 1) H).constantTerm - (TT (W.conformalArea A 0) H).constantTerm)| ≤
      ((TT (W.conformalArea A 1) H).errorConstant + (TT (W.conformalArea A 0) H).errorConstant) *
        t ^ (1 / 2 : ℝ) := by
  have r₁ := (TT (W.conformalArea A 1) H).remainder t ht (htτ.trans (min_le_left _ _))
  have r₀ := (TT (W.conformalArea A 0) H).remainder t ht (htτ.trans (min_le_right _ _))
  change |W.heatTrace P A H t 1 - _ - _| ≤ _ * t ^ (1 / 2 : ℝ) at r₁
  change |W.heatTrace P A H t 0 - _ - _| ≤ _ * t ^ (1 / 2 : ℝ) at r₀
  generalize (TT (W.conformalArea A 1) H).errorConstant = B₁ at r₁ ⊢
  generalize (TT (W.conformalArea A 0) H).errorConstant = B₀ at r₀ ⊢
  generalize t ^ (1 / 2 : ℝ) = x at r₁ r₀ ⊢
  generalize W.heatTrace P A H t 1 = S₁ at r₁ ⊢
  generalize W.heatTrace P A H t 0 = S₀ at r₀ ⊢
  generalize (TT (W.conformalArea A 1) H).leading = l₁ at r₁ ⊢
  generalize (TT (W.conformalArea A 0) H).leading = l₀ at r₀ ⊢
  generalize (TT (W.conformalArea A 1) H).constantTerm = c₁ at r₁ ⊢
  generalize (TT (W.conformalArea A 0) H).constantTerm = c₀ at r₀ ⊢
  rw [_root_.abs_le] at r₁ r₀ ⊢
  rw [sub_div, add_mul]
  constructor
  · linarith [r₁.1, r₀.2]
  · linarith [r₁.2, r₀.1]

/-- **Polyakov on `X_σ`, with the Duhamel potential constructed.** Under the `u`-uniform Seeley
bound, for `A_u = e^{uΦ}A` (line metric `H` fixed):
`log det Δ_{A_1} - log det Δ_{A_0} = ∫₀¹ Z(u) du - ∫₀¹ c(u) du`, where `Z(u)` is the zero-mode
trace of `M_Φ` and `c(u) = (1/12π)∫ΦK_u dµ_u - W_{log H}(Φ)/(8π)` is the weighted Seeley constant.
Moreover `∫₀¹ (∫Φ dµ_u)/π du = b₁ - b₀` and the constant heat coefficients agree. -/
theorem ComplexFibreSmoothWeight.polyakov_surface_V (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (hU : W.UniformSeeley P A H) :
    Real.log (complexFibreIntegratedZetaDeterminant C σ hSmooth L P (W.conformalArea A 1) H) -
      Real.log (complexFibreIntegratedZetaDeterminant C σ hSmooth L P (W.conformalArea A 0) H) =
      (∫ u in (0 : ℝ)..1, W.zeroModeTrace P A H u) - ∫ u in (0 : ℝ)..1, W.constCoeff P A H u ∧
    (∫ u in (0 : ℝ)..1, W.areaCoeff P A u) =
      (TT (W.conformalArea A 1) H).leading - (TT (W.conformalArea A 0) H).leading ∧
    (TT (W.conformalArea A 1) H).constantTerm = (TT (W.conformalArea A 0) H).constantTerm := by
  obtain ⟨_, hlim⟩ := W.tendsto_duhamelTail P A H hU
  have hX : ∀ t, 0 < t → HasDerivAt (W.duhamelTail P A H)
      (-(W.heatTrace P A H t 1 - W.heatTrace P A H t 0) / t) t := fun t ht => by
    rw [neg_div]; exact W.duhamelTail_hasDerivAt P A H ht
  obtain ⟨hβ, hc⟩ := leading_eq_of_tendsto
    (θd := fun t => W.heatTrace P A H t 1 - W.heatTrace P A H t 0)
    (lt_min (TT (W.conformalArea A 1) H).time_pos (TT (W.conformalArea A 0) H).time_pos)
    (by norm_num : (0 : ℝ) < 1 / 2) (W.heatDiff_twoTerm P A H) hX hlim
  refine ⟨?_, hβ, by linarith⟩
  -- the potential `V = X + ∫ Z`
  have hZi := W.intervalIntegrable_zeroModeTrace P A H
  have hci : IntervalIntegrable (W.constCoeff P A H) volume 0 1 :=
    (W.continuous_constCoeff P A H).intervalIntegrable 0 1
  have hsplit : (∫ u in (0 : ℝ)..1, (W.constCoeff P A H u - W.zeroModeTrace P A H u)) =
      (∫ u in (0 : ℝ)..1, W.constCoeff P A H u) - ∫ u in (0 : ℝ)..1, W.zeroModeTrace P A H u :=
    intervalIntegral.integral_sub hci hZi
  have h := polyakov_surface P H A W
    (fun t => W.duhamelTail P A H t + ∫ u in (0 : ℝ)..1, W.zeroModeTrace P A H u)
    (fun t => -(1 / t) * ∫ u in (0 : ℝ)..1, W.heatVariation P A H t u)
    (v₀ := ∫ u in (0 : ℝ)..1, W.constCoeff P A H u)
    (Vinf := ∫ u in (0 : ℝ)..1, W.zeroModeTrace P A H u)
    (fun t _ => rfl) ?_ ?_ ?_
  · rw [h]
  · intro t ht
    have := (W.duhamelTail_hasDerivAt P A H ht).add_const (∫ u in (0 : ℝ)..1, W.zeroModeTrace P A H u)
    convert this using 1
    rw [W.heatTrace_sub_eq_integral P A H ht]
    ring
  · rw [← hβ]
    have := hlim.add_const (∫ u in (0 : ℝ)..1, W.zeroModeTrace P A H u)
    rw [hsplit, sub_add_cancel] at this
    refine this.congr fun t => ?_
    ring
  · have := (W.duhamelTail_tendsto P A H).add_const (∫ u in (0 : ℝ)..1, W.zeroModeTrace P A H u)
    rwa [zero_add] at this


theorem ComplexFibreSmoothWeight.integral_constCoeff (W : ComplexFibreSmoothWeight C σ hSmooth L) :
    ∫ u in (0 : ℝ)..1, W.constCoeff P A H u =
      (1 / (12 * Real.pi)) *
        ((complexFibreWeightedCurvatureIntegral C σ hSmooth L P A (W.charts P)).re -
          (W.weightedLaplacianIntegral P (W.charts P)).re / 4) -
      (complexFibreWeightedHeatLineLogIntegral C σ hSmooth L P H (W.charts P)).re / (8 * Real.pi) := by
  simp_rw [W.constCoeff_eq P A H]
  generalize (complexFibreWeightedCurvatureIntegral C σ hSmooth L P A (W.charts P)).re = α
  generalize (W.weightedLaplacianIntegral P (W.charts P)).re = β
  generalize (complexFibreWeightedHeatLineLogIntegral C σ hSmooth L P H (W.charts P)).re = γ
  have hF : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun u : ℝ => α / (12 * Real.pi) * u - u ^ 2 / 2 * β / (24 * Real.pi) - γ / (8 * Real.pi) * u)
      (α / (12 * Real.pi) - x * β / (24 * Real.pi) - γ / (8 * Real.pi)) x := by
    intro x _
    have h := ((((hasDerivAt_id x).const_mul (α / (12 * Real.pi))).sub
      ((((hasDerivAt_pow 2 x).div_const 2).mul_const β).div_const (24 * Real.pi))).sub
      ((hasDerivAt_id x).const_mul (γ / (8 * Real.pi))))
    convert h using 1
    simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF ((by fun_prop : Continuous fun x : ℝ =>
    α / (12 * Real.pi) - x * β / (24 * Real.pi) - γ / (8 * Real.pi)).intervalIntegrable 0 1)]
  ring

/-- **Polyakov on `X_σ`, curvature form.** Under the `u`-uniform Seeley bound,
`log det Δ_{e^Φ A} - log det Δ_A = ∫₀¹ Z(u) du - (1/12π)(∫ΦK₀dµ₀ - ¼∑_i∫Φ_iρ_iΔ_euclΦ_i)
  + W_{log H}(Φ)/(8π)`, i.e. `V_∞ - (1/12π)(∫ΦK₀dµ₀ + ¼∫ΦΔ₀Φ dµ₀) + W_{log H}(Φ)/(8π)`. -/
theorem ComplexFibreSmoothWeight.polyakov_surface_V_curvature
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (hU : W.UniformSeeley P A H) :
    Real.log (complexFibreIntegratedZetaDeterminant C σ hSmooth L P (W.conformalArea A 1) H) -
      Real.log (complexFibreIntegratedZetaDeterminant C σ hSmooth L P A H) =
      (∫ u in (0 : ℝ)..1, W.zeroModeTrace P A H u) -
        (1 / (12 * Real.pi)) *
          ((complexFibreWeightedCurvatureIntegral C σ hSmooth L P A (W.charts P)).re -
            (W.weightedLaplacianIntegral P (W.charts P)).re / 4) +
        (complexFibreWeightedHeatLineLogIntegral C σ hSmooth L P H (W.charts P)).re /
          (8 * Real.pi) := by
  have h := (W.polyakov_surface_V P A H hU).1
  rw [W.conformalArea_zero_eq A, W.integral_constCoeff P A H] at h
  rw [h]; ring

/-- The flat-line (e.g. scalar) case: the line-metric term vanishes. -/
theorem ComplexFibreSmoothWeight.polyakov_surface_V_flat
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (hU : W.UniformSeeley P A H)
    (hflat : ∀ i : P.frames, ∀ z ∈ (complexFibreLineFrameTarget C σ hSmooth L i.val : Set ℂ),
      chartHeatMetricJetLaplacian (fun w => Real.log (H.weight i.val w)) z = 0) :
    Real.log (complexFibreIntegratedZetaDeterminant C σ hSmooth L P (W.conformalArea A 1) H) -
      Real.log (complexFibreIntegratedZetaDeterminant C σ hSmooth L P A H) =
      (∫ u in (0 : ℝ)..1, W.zeroModeTrace P A H u) -
        (1 / (12 * Real.pi)) *
          ((complexFibreWeightedCurvatureIntegral C σ hSmooth L P A (W.charts P)).re -
            (W.weightedLaplacianIntegral P (W.charts P)).re / 4) := by
  rw [W.polyakov_surface_V_curvature P A H hU,
    complexFibreWeightedHeatLineLogIntegral_eq_zero_of_flat C σ hSmooth L P H _ hflat]
  simp

/-- **Gauss–Bonnet invariance** (given the uniform Seeley bound): `(∑_i ∫ ρ_i Δ_eucl Φ_i).re = 0`. -/
theorem ComplexFibreSmoothWeight.weightedLaplacianIntegral_one_re_eq_zero_of_uniform
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (hU : W.UniformSeeley P A H) :
    (W.weightedLaplacianIntegral P (fun _ _ => 1)).re = 0 := by
  have h := (W.polyakov_surface_V P A H hU).2.2
  rw [W.constantTerm_conformal P H A 1, W.constantTerm_conformal P H A 0] at h
  have hπ : (0 : ℝ) < 24 * Real.pi := by positivity
  field_simp at h
  linarith


/-! ### The zero-mode term `V_∞ = ∫₀¹ Z(u) du` -/

theorem lam_eq_zero_iff (A' : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (k : ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A' H) :
    complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A' H k = 0 ↔ k.1 = 1 := by
  constructor
  · intro h
    have hre : k.1.re = 1 := by
      unfold complexFibreIntegratedResolventBasisLaplacianEigenvalue at h
      have hpos := complexFibreIntegratedResolventHilbertBasis_eigenvalue_pos C σ hSmooth L P A' H k
      have : k.1.re⁻¹ = 1 := by linarith
      exact inv_eq_one.mp this
    have hne : complexFibreIntegratedResolventEigenspace C σ hSmooth L P A' H k.1 ≠ ⊥ := by
      intro hbot
      have h0 := Fin.pos k.2
      rw [hbot, finrank_bot] at h0
      exact lt_irrefl _ h0
    have hev : Module.End.HasEigenvalue
        (complexFibreIntegratedWeakResolvent C σ hSmooth L P A' H).toLinearMap k.1 :=
      Module.End.hasEigenvalue_iff.mpr hne
    have hreal := (complexFibreIntegratedWeakResolvent_isSelfAdjoint C σ hSmooth L P A' H).isSymmetric.conj_eigenvalue_eq_self hev
    have hk : k.1 = ((k.1.re : ℝ) : ℂ) := (Complex.conj_eq_iff_re.mp hreal).symm
    rw [hk, hre]; simp
  · intro h
    unfold complexFibreIntegratedResolventBasisLaplacianEigenvalue
    rw [h]; simp

/-- The zero-mode trace is the diagonal sum of `M_Φ` over the eigenbasis of `ker Δ_{A_u}`. -/
theorem ComplexFibreSmoothWeight.zeroModeTrace_eq_sum (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) :
    W.zeroModeTrace P A H u = ∑ k : Fin (Module.finrank ℂ
        (complexFibreIntegratedResolventEigenspace C σ hSmooth L P (W.conformalArea A u) H 1)),
      W.weightCoeff P A H u ⟨1, k⟩ := by
  unfold ComplexFibreSmoothWeight.zeroModeTrace
  have hc : ∀ i : ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P (W.conformalArea A u) H,
      (if W.lam P A H u i = 0 then W.weightCoeff P A H u i else 0) =
        (if i.1 = 1 then W.weightCoeff P A H u i else 0) := fun i => by
    by_cases h : i.1 = 1
    · rw [if_pos ((lam_eq_zero_iff P H _ i).mpr h), if_pos h]
    · rw [if_neg (fun h' => h ((lam_eq_zero_iff P H _ i).mp h')), if_neg h]
  simp_rw [hc]
  refine (tsum_eq_sum (s := (Finset.univ.map ⟨fun k => (⟨1, k⟩ :
      ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P (W.conformalArea A u) H),
      fun a b hab => eq_of_heq (Sigma.mk.inj hab).2⟩ : Finset (ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P
        (W.conformalArea A u) H))) ?_).trans ?_
  rotate_left
  · rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun k _ => if_pos rfl
  · rintro ⟨μ, k⟩ hk
    by_cases h : μ = 1
    · subst h
      exact absurd (Finset.mem_map_of_mem _ (Finset.mem_univ k)) hk
    · exact if_neg h

/-- The eigenspace `ker Δ_{A_u} = eigenspace(R_{A_u}, 1)` is the transport of the fixed zero-mode
space of `E_A`. -/
theorem ComplexFibreSmoothWeight.eigenspace_one_conformal (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) :
    complexFibreIntegratedResolventEigenspace C σ hSmooth L P (W.conformalArea A u) H 1 =
      (complexFibreZeroModeSpace P H A).map (W.conformalTransport P A H u).toLinearMap := by
  ext y
  simp only [complexFibreIntegratedResolventEigenspace, Module.End.mem_eigenspace_iff, one_smul,
    ContinuousLinearMap.coe_coe, Submodule.mem_map]
  constructor
  · intro hy
    refine ⟨W.conformalTransportInv P A H u y, ?_, W.conformalTransport_transportInv P A H u y⟩
    rw [← conformalResolvent_fixed_iff P H A W u, W.conformalResolvent_eq_conj,
      W.conformalTransport_transportInv, hy]
  · rintro ⟨x, hx, rfl⟩
    rw [W.weakResolvent_conformalTransport, (conformalResolvent_fixed_iff P H A W u x).mpr hx]

/-- The squared `A_u`-norm `N(u) = ‖ι_u z‖²_{A_u} = Re⟨z, M_u z⟩_A` of a fixed vector. -/
def ComplexFibreSmoothWeight.confNorm (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (z : ComplexFibreLineL2 C σ hSmooth L P A H) (u : ℝ) : ℝ :=
  (⟪z, (W.expWeight u).l2Mul P A H z⟫_ℂ).re

theorem ComplexFibreSmoothWeight.confNorm_eq (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (z : ComplexFibreLineL2 C σ hSmooth L P A H) (u : ℝ) :
    W.confNorm P A H z u = ‖W.conformalTransport P A H u z‖ ^ 2 := by
  rw [ComplexFibreSmoothWeight.confNorm, ← W.inner_conformalTransport]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem ComplexFibreSmoothWeight.confNorm_hasDerivAt (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (z : ComplexFibreLineL2 C σ hSmooth L P A H) (u : ℝ) :
    HasDerivAt (W.confNorm P A H z) ((⟪z, (W.derivWeight u).l2Mul P A H z⟫_ℂ).re) u := by
  have hO := W.l2Mul_exp_isBigO P A H u
  have hg : HasDerivAt (fun v => ⟪z, (W.expWeight v).l2Mul P A H z⟫_ℂ)
      (⟪z, (W.derivWeight u).l2Mul P A H z⟫_ℂ) u := by
    apply ConformalResolvent.hasDerivAt_of_isBigO_sq
    refine (Asymptotics.IsBigO.of_bound (‖z‖ * ‖z‖) (Eventually.of_forall fun h => ?_)).trans hO
    have heq : ⟪z, (W.expWeight (u + h)).l2Mul P A H z⟫_ℂ - ⟪z, (W.expWeight u).l2Mul P A H z⟫_ℂ -
        (h : ℂ) • ⟪z, (W.derivWeight u).l2Mul P A H z⟫_ℂ =
        ⟪z, ((W.expWeight (u + h)).l2Mul P A H - (W.expWeight u).l2Mul P A H -
          (h : ℂ) • (W.derivWeight u).l2Mul P A H) z⟫_ℂ := by
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, inner_sub_right,
        inner_smul_right, smul_eq_mul]
    rw [heq]
    refine (norm_inner_le_norm _ _).trans ?_
    calc ‖z‖ * ‖((W.expWeight (u + h)).l2Mul P A H - (W.expWeight u).l2Mul P A H -
          (h : ℂ) • (W.derivWeight u).l2Mul P A H) z‖
        ≤ ‖z‖ * (‖(W.expWeight (u + h)).l2Mul P A H - (W.expWeight u).l2Mul P A H -
          (h : ℂ) • (W.derivWeight u).l2Mul P A H‖ * ‖z‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = _ := by ring
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hg

/-- `Re⟨ι_u z, M_Φ ι_u z⟩_{A_u} = N'(u)`. -/
theorem ComplexFibreSmoothWeight.inner_transport_l2Mul (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (z : ComplexFibreLineL2 C σ hSmooth L P A H) (u : ℝ) :
    (⟪W.conformalTransport P A H u z, W.l2Mul P (W.conformalArea A u) H
        (W.conformalTransport P A H u z)⟫_ℂ).re =
      (⟪z, (W.derivWeight u).l2Mul P A H z⟫_ℂ).re := by
  rw [← W.conformalTransport_l2Mul P A H W u z, W.inner_conformalTransport,
    ← W.l2Mul_exp_comm P A H u z, W.derivWeight_l2Mul P A H u, ContinuousLinearMap.comp_apply]

/-- **The zero-mode term for a single zero mode** (e.g. the scalar case on a connected surface,
where `ker Δ` is spanned by the constant section `z = 1` and `‖ι_u 1‖²_{A_u} = vol(A_u)`):
`Z(u) = N'(u)/N(u)` and `∫₀¹ Z(u) du = log ‖ι_1 z‖²_{A_1} - log ‖z‖²_A`. -/
theorem ComplexFibreSmoothWeight.integral_zeroModeTrace_of_finrank_one
    (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (h1 : Module.finrank ℂ (complexFibreZeroModeSpace P H A) = 1)
    {z : ComplexFibreLineL2 C σ hSmooth L P A H} (hz : z ∈ complexFibreZeroModeSpace P H A)
    (hz0 : z ≠ 0) :
    ∫ u in (0 : ℝ)..1, W.zeroModeTrace P A H u =
      Real.log (‖W.conformalTransport P A H 1 z‖ ^ 2) - Real.log (‖z‖ ^ 2) := by
  have hinj : ∀ u, Function.Injective (W.conformalTransport P A H u) := fun u a b hab => by
    have := congrArg (W.conformalTransportInv P A H u) hab
    simpa [W.conformalTransportInv_transport] using this
  have hpos : ∀ u, 0 < W.confNorm P A H z u := fun u => by
    rw [W.confNorm_eq]
    exact pow_pos (norm_pos_iff.mpr fun h => hz0 (hinj u (by rw [h, map_zero]))) 2
  have hZ : ∀ u, W.zeroModeTrace P A H u =
      (⟪z, (W.derivWeight u).l2Mul P A H z⟫_ℂ).re / W.confNorm P A H z u := by
    intro u
    have hS := W.eigenspace_one_conformal P A H u
    have hfin : Module.finrank ℂ
        (complexFibreIntegratedResolventEigenspace C σ hSmooth L P (W.conformalArea A u) H 1) = 1 := by
      have h := complexFibreZeroModeCount_conformal P H A W u
      rw [complexFibreZeroModeCount_eq_finrank, h1] at h
      exact_mod_cast h
    have hs : W.conformalTransport P A H u z ∈
        complexFibreIntegratedResolventEigenspace C σ hSmooth L P (W.conformalArea A u) H 1 := by
      rw [hS]; exact Submodule.mem_map_of_mem hz
    have hs0 : W.conformalTransport P A H u z ≠ 0 := fun h => hz0 (hinj u (by rw [h, map_zero]))
    rw [W.zeroModeTrace_eq_sum P A H u]
    unfold ComplexFibreSmoothWeight.weightCoeff
    rw [sum_re_inner_of_finrank_one _ hfin (by simp [hfin]) _
      (fun k => complexFibreIntegratedResolventHilbertBasis_mem C σ hSmooth L P
        (W.conformalArea A u) H ⟨1, k⟩)
      (fun k => (complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P
        (W.conformalArea A u) H).orthonormal.norm_eq_one _) _ hs hs0,
      W.inner_transport_l2Mul P A H z u, W.confNorm_eq]
  have hd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun v => Real.log (W.confNorm P A H z v))
      (W.zeroModeTrace P A H u) u := fun u _ => by
    rw [hZ u]
    exact (W.confNorm_hasDerivAt P A H z u).log (hpos u).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (W.intervalIntegrable_zeroModeTrace P A H),
    W.confNorm_eq, W.confNorm_eq]
  congr 2
  rw [← W.confNorm_eq, ComplexFibreSmoothWeight.confNorm, W.expWeight_zero_l2Mul,
    ContinuousLinearMap.id_apply]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _


/-- **Polyakov's formula on `X_σ`, scalar form.** With a flat line metric, a single zero mode
`z` (in the scalar case `z = 1`, so `‖ι_u z‖² = vol(A_u)`) and the `u`-uniform Seeley bound:
`log det Δ_{e^Φ A} - log det Δ_A = log ‖ι_1 z‖²_{e^Φ A} - log ‖z‖²_A
  - (1/12π)(∫ΦK₀dµ₀ - ¼ ∑_i∫Φ_iρ_iΔ_euclΦ_i)`. -/
theorem ComplexFibreSmoothWeight.polyakov_surface_scalar
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (hU : W.UniformSeeley P A H)
    (hflat : ∀ i : P.frames, ∀ z ∈ (complexFibreLineFrameTarget C σ hSmooth L i.val : Set ℂ),
      chartHeatMetricJetLaplacian (fun w => Real.log (H.weight i.val w)) z = 0)
    (h1 : Module.finrank ℂ (complexFibreZeroModeSpace P H A) = 1)
    {z : ComplexFibreLineL2 C σ hSmooth L P A H} (hz : z ∈ complexFibreZeroModeSpace P H A)
    (hz0 : z ≠ 0) :
    Real.log (complexFibreIntegratedZetaDeterminant C σ hSmooth L P (W.conformalArea A 1) H) -
      Real.log (complexFibreIntegratedZetaDeterminant C σ hSmooth L P A H) =
      Real.log (‖W.conformalTransport P A H 1 z‖ ^ 2) - Real.log (‖z‖ ^ 2) -
        (1 / (12 * Real.pi)) *
          ((complexFibreWeightedCurvatureIntegral C σ hSmooth L P A (W.charts P)).re -
            (W.weightedLaplacianIntegral P (W.charts P)).re / 4) := by
  rw [W.polyakov_surface_V_flat P A H hU hflat,
    W.integral_zeroModeTrace_of_finrank_one P A H h1 hz hz0]

end ArithCoh.Archimedean
