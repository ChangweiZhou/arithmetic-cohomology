module

public import RequestProject.Jorgenson.ForwardJorgensonConformalHeatVariation
public import RequestProject.Jorgenson.ForwardJorgensonPolyakov
public import RequestProject.Archimedean.ComplexFibreIntegratedZetaDeterminant

/-!
# Polyakov's formula on the actual complex fibre

For a smooth weight `Φ` on `X_σ` and the conformal family `A_u = e^{uΦ}A` (line metric `H`
fixed), we package the proved Duhamel identity (`heatTrace_sub_eq_integral`) into a statement
about the actual zeta determinants `complexFibreIntegratedZetaDeterminant`.

* `twoTermZetaDerivativeValue_eq_derivValue`: the finite-part value
  `twoTermZetaDerivativeValue` at any cutoff `a ∈ (0, E.time]` equals the cutoff-free
  `derivValue` of the zero-mode-removed trace, hence
  `complexFibreIntegratedZetaDeterminant_log_eq_derivValue`.
* Zero modes: the fixed space of the transported resolvent `R̃_u` is
  `J(ker D)`, independent of `u` (`conformalResolvent_fixed_iff`), so
  `complexFibreZeroModeCount_conformal_eq`: `Nat.card ZeroIndex` is constant along the family.
* Curvature law in charts: `Δ_eucl log(e^{uΦ}A) = uΔ_euclΦ + Δ_eucl log A`
  (`conformalArea_laplacian_log`), hence `∫φK_u dµ_u = ∫φK₀dµ₀ - (u/2)∑∫φρΔ_euclΦ`
  (`weightedCurvatureIntegral_conformal`) and its `u`-average
  (`integral_weightedCurvatureIntegral_conformal`); the constant heat coefficient moves by
  `-u (∑∫ρΔ_euclΦ).re/(24π)` (`constantTerm_conformal`).
* `constantTerm_eq_of_variation`: a Duhamel family with convergent `V - b/t` cannot shift the
  constant coefficient (else `c log t` would be bounded); this gives
  `constantTerm_conformal_eq_of_variation` and the spectral Gauss–Bonnet
  `weightedLaplacianIntegral_one_re_eq_zero`.
* `polyakov_surface`: `log det Δ_1 - log det Δ_0 = V_∞ - v₀`, and
  `polyakov_surface_curvature`: with `v₀ = (1/12π)∫₀¹∫ΦK_u dµ_u du`,
  `log det Δ_{e^Φ A} - log det Δ_A = V_∞ - (1/12π)(∫ΦK₀dµ₀ - ¼∑_i∫Φ_iρ_iΔ_euclΦ_i)`.

The remaining hypotheses concern only the scalar function `V` (its derivative, its `0⁺` and
`∞` limits).
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped InnerProductSpace Topology ContDiff

namespace ArithCoh.Jorgenson.PolyakovSurface

open ArithCoh.Archimedean ArithCoh.Archimedean.HeatZetaBridge ArithCoh.Jorgenson.ZetaContinuity

variable {ι : Type*} {eigenvalue : ι → ℝ}

/-- The zero-mode-removed heat trace. -/
def positiveTrace (eigenvalue : ι → ℝ) (t : ℝ) : ℝ :=
  spectralTrace eigenvalue t - (Nat.card (ZeroIndex eigenvalue) : ℝ)

theorem indicator_sub_indicator_Ioc {a t : ℝ} (_ha : 0 < a) (ht : 0 < t) (g : ℝ → ℝ) :
    (Ioc 0 a).indicator g t - (Ioc 0 1).indicator g t =
      (Ioc 1 a).indicator g t - (Ioc a 1).indicator g t := by
  simp only [Set.indicator, Set.mem_Ioc]
  rcases le_or_gt t 1 with h1 | h1 <;> rcases le_or_gt t a with h2 | h2
  · rw [if_pos ⟨ht, h2⟩, if_pos ⟨ht, h1⟩, if_neg (fun h => by linarith [h.1]),
      if_neg (fun h => by linarith [h.1])]; try ring
  · rw [if_neg (fun h => by linarith [h.2]), if_pos ⟨ht, h1⟩, if_neg (fun h => by linarith [h.1]),
      if_pos ⟨h2, h1⟩]; try ring
  · rw [if_pos ⟨ht, h2⟩, if_neg (fun h => by linarith [h.2]), if_pos ⟨h1, h2⟩,
      if_neg (fun h => by linarith [h.2])]; try ring
  · rw [if_neg (fun h => by linarith [h.2]), if_neg (fun h => by linarith [h.2]),
      if_neg (fun h => by linarith [h.2]), if_neg (fun h => by linarith [h.2])]; try ring

theorem integral_inv_sq_add_inv {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    ∫ t in (1 : ℝ)..a, (b / t + c) / t = b - b / a + c * Real.log a := by
  have hsub : uIcc (1 : ℝ) a ⊆ Ioi 0 := by
    intro x hx
    rcases le_total 1 a with h | h
    · rw [uIcc_of_le h] at hx; exact lt_of_lt_of_le one_pos hx.1
    · rw [uIcc_of_ge h] at hx; exact lt_of_lt_of_le ha hx.1
  have hderiv : ∀ x ∈ uIcc (1 : ℝ) a, HasDerivAt (fun t => -b / t + c * Real.log t)
      ((b / x + c) / x) x := by
    intro x hx
    have hx0 : 0 < x := hsub hx
    have h1 : HasDerivAt (fun t : ℝ => -b / t) (b / x ^ 2) x := by
      have := (hasDerivAt_inv hx0.ne').const_mul (-b)
      convert this using 1
      · field_simp
    have h2 := (Real.hasDerivAt_log hx0.ne').const_mul c
    convert h1.add h2 using 1
    field_simp
  have hcont : ContinuousOn (fun t : ℝ => (b / t + c) / t) (uIcc 1 a) := by
    refine ContinuousOn.div ((continuousOn_const.div continuousOn_id
      (fun x hx => (hsub hx).ne')).add continuousOn_const) continuousOn_id
      (fun x hx => (hsub hx).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  simp only [div_one, Real.log_one, mul_zero, add_zero]
  ring

/-- **Cutoff matching.** The repo's two-term finite-part value at any admissible cutoff equals
the Polyakov-file `derivValue` (cutoff `1`) of the zero-mode-removed heat trace. -/
theorem twoTermZetaDerivativeValue_eq_derivValue (S : SpectralControl eigenvalue)
    (E : TwoTermExpansion eigenvalue) {a : ℝ} (ha : 0 < a) (haE : a ≤ E.time) :
    IntegrableOn (fun t => remainder (positiveTrace eigenvalue) E.leading
        (E.constantTerm - (Nat.card (ZeroIndex eigenvalue) : ℝ)) t / t) (Ioi 0) ∧
      twoTermZetaDerivativeValue eigenvalue E a =
        derivValue (positiveTrace eigenvalue) E.leading
          (E.constantTerm - (Nat.card (ZeroIndex eigenvalue) : ℝ)) := by
  set N := (Nat.card (ZeroIndex eigenvalue) : ℝ)
  set b := E.leading
  set c := E.constantTerm - N
  set g : ℝ → ℝ := fun t => (b / t + c) / t
  have hRa := S.twoTermHeatRemainderReal_integrable_div E ha haE
  have hsub : ∀ x ∈ Icc (min 1 a) (max 1 a), x ∈ Ioi (0 : ℝ) := by
    intro x hx
    exact lt_of_lt_of_le (lt_min one_pos ha) hx.1
  have hgc : ContinuousOn g (Icc (min 1 a) (max 1 a)) :=
    ContinuousOn.div ((continuousOn_const.div continuousOn_id
      (fun x hx => (hsub x hx).ne')).add continuousOn_const) continuousOn_id
      (fun x hx => (hsub x hx).ne')
  have hgI : IntegrableOn g (Icc (min 1 a) (max 1 a)) := hgc.integrableOn_Icc
  have hg1 : IntegrableOn g (Ioc 1 a) := hgI.mono_set (fun x hx =>
    ⟨(min_le_left _ _).trans hx.1.le, hx.2.trans (le_max_right _ _)⟩)
  have hg2 : IntegrableOn g (Ioc a 1) := hgI.mono_set (fun x hx =>
    ⟨(min_le_right _ _).trans hx.1.le, hx.2.trans (le_max_left _ _)⟩)
  have hD : IntegrableOn (fun t => (Ioc 1 a).indicator g t - (Ioc a 1).indicator g t) (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioc).2 hg1).integrableOn.sub
      ((integrable_indicator_iff measurableSet_Ioc).2 hg2).integrableOn
  have hpt : ∀ t ∈ Ioi (0 : ℝ), remainder (positiveTrace eigenvalue) b c t / t =
      twoTermHeatRemainderReal eigenvalue E a t / t +
        ((Ioc 1 a).indicator g t - (Ioc a 1).indicator g t) := by
    intro t ht
    have ht0 : 0 < t := ht
    rw [← indicator_sub_indicator_Ioc ha ht0 g]
    simp only [remainder, twoTermHeatRemainderReal, positiveTrace, g, Set.indicator]
    split_ifs <;> field_simp <;> ring
  have hint : IntegrableOn (fun t => remainder (positiveTrace eigenvalue) b c t / t) (Ioi 0) :=
    IntegrableOn.congr_fun (hRa.add hD) (fun t ht => (hpt t ht).symm) measurableSet_Ioi
  refine ⟨hint, ?_⟩
  have hInt : ∫ t in Ioi 0, remainder (positiveTrace eigenvalue) b c t / t =
      twoTermHeatFinitePartIntegral eigenvalue E a + (b - b / a + c * Real.log a) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_add hRa hD,
      integral_sub ((integrable_indicator_iff measurableSet_Ioc).2 hg1).integrableOn
        ((integrable_indicator_iff measurableSet_Ioc).2 hg2).integrableOn,
      setIntegral_indicator measurableSet_Ioc, setIntegral_indicator measurableSet_Ioc,
      ← integral_inv_sq_add_inv ha b c]
    have e1 : Ioi (0 : ℝ) ∩ Ioc 1 a = Ioc 1 a :=
      inter_eq_right.mpr (fun x hx => lt_trans one_pos hx.1)
    have e2 : Ioi (0 : ℝ) ∩ Ioc a 1 = Ioc a 1 :=
      inter_eq_right.mpr (fun x hx => lt_trans ha hx.1)
    rw [e1, e2, intervalIntegral]
    rfl
  unfold derivValue twoTermZetaDerivativeValue
  rw [hInt]
  ring

/-- logDet_variation with the Duhamel identity only required for positive times
(the finite part only sees the positive half-line). -/
theorem logDet_variation_pos {θ₁ θ₀ V V' : ℝ → ℝ} {b₁ c₁ b₀ c₀ v v₀ Vinf : ℝ}
    (h₁ : IntegrableOn (fun t => remainder θ₁ b₁ c₁ t / t) (Ioi 0))
    (h₀ : IntegrableOn (fun t => remainder θ₀ b₀ c₀ t / t) (Ioi 0))
    (duhamel : ∀ t, 0 < t → θ₁ t - θ₀ t = -t * V' t) (hb : b₁ - b₀ = v) (hc : c₁ - c₀ = 0)
    (hderiv : ∀ t, 0 < t → HasDerivAt V (V' t) t)
    (hzero : Tendsto (fun t => V t - v / t) (𝓝[>] 0) (𝓝 v₀))
    (hinf : Tendsto V atTop (𝓝 Vinf)) :
    -derivValue θ₁ b₁ c₁ - -derivValue θ₀ b₀ c₀ = Vinf - v₀ := by
  set θ₁' : ℝ → ℝ := fun t => if 0 < t then θ₁ t else θ₀ t
  set V'' : ℝ → ℝ := fun t => if 0 < t then V' t else 0
  have hrem (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      remainder θ₁' b₁ c₁ t / t = remainder θ₁ b₁ c₁ t / t := by
    have : (0 : ℝ) < t := ht
    simp only [remainder, θ₁', if_pos this]
  have h₁' : IntegrableOn (fun t => remainder θ₁' b₁ c₁ t / t) (Ioi 0) :=
    h₁.congr_fun (fun t ht => (hrem t ht).symm) measurableSet_Ioi
  have hdv : derivValue θ₁' b₁ c₁ = derivValue θ₁ b₁ c₁ := by
    unfold derivValue
    rw [setIntegral_congr_fun measurableSet_Ioi hrem]
  have hdu : ∀ t, θ₁' t - θ₀ t = -t * V'' t := by
    intro t
    by_cases ht : 0 < t
    · simp only [θ₁', V'', if_pos ht]; exact duhamel t ht
    · simp only [θ₁', V'', if_neg ht]; ring
  have hderiv' : ∀ t, 0 < t → HasDerivAt V (V'' t) t := by
    intro t ht; simp only [V'', if_pos ht]; exact hderiv t ht
  have := ArithCoh.Jorgenson.Polyakov.logDet_variation h₁' h₀ hdu hb hc hderiv' hzero hinf
  rwa [hdv] at this

/-- **The constant heat coefficients cannot jump along a Duhamel family.** If
`θ₁ - θ₀ = -t V'` has a two-term expansion `b/t + c + O(t^α)` and `V - b/t` converges at `0⁺`,
then `c = 0`: otherwise `V - b/t + c log t` would be bounded (its derivative is `O(t^{α-1})`)
while `c log t` is not. This is the spectral form of the Gauss–Bonnet invariance
`∑_i ∫ ρ_i Δ_eucl Φ_i = 0`. -/
theorem constantTerm_eq_of_variation {θ₁ θ₀ V V' : ℝ → ℝ} {b c v₀ τ B α : ℝ}
    (hτ : 0 < τ) (hα : 0 < α)
    (hexp : ∀ t, 0 < t → t ≤ τ → |(θ₁ t - θ₀ t) - b / t - c| ≤ B * t ^ α)
    (duhamel : ∀ t, 0 < t → θ₁ t - θ₀ t = -t * V' t)
    (hderiv : ∀ t, 0 < t → HasDerivAt V (V' t) t)
    (hzero : Tendsto (fun t => V t - b / t) (𝓝[>] 0) (𝓝 v₀)) : c = 0 := by
  set g : ℝ → ℝ := fun t => V t - b / t + c * Real.log t with hg
  set g' : ℝ → ℝ := fun t => V' t + b / t ^ 2 + c / t with hg'
  have hgd : ∀ t, 0 < t → HasDerivAt g (g' t) t := by
    intro t ht
    have h1 := ((hderiv t ht).sub ((hasDerivAt_inv ht.ne').const_mul b)).add
      ((Real.hasDerivAt_log ht.ne').const_mul c)
    convert h1 using 1
    · simp only [hg']; field_simp; ring
  have hg'b : ∀ t, 0 < t → t ≤ τ → |g' t| ≤ B * t ^ (α - 1) := by
    intro t ht htτ
    have hd := duhamel t ht
    have hV : V' t = -(θ₁ t - θ₀ t) / t := by field_simp; linarith
    have heq : g' t = -((θ₁ t - θ₀ t) - b / t - c) / t := by
      simp only [hg', hV]; field_simp; ring
    rw [heq, abs_div, abs_neg, abs_of_pos ht, div_le_iff₀ ht,
      Real.rpow_sub_one ht.ne', mul_div_assoc', div_mul_cancel₀ _ ht.ne']
    exact hexp t ht htτ
  -- monotonicity of `g ± (B/α) t^α` on `(0, τ]`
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
  have hgbound : ∀ t, 0 < t → t ≤ τ → |g t| ≤ |g τ| + 2 * |B| * (τ ^ α / α) := by
    intro t ht htτ
    have hτm : τ ∈ Ioc (0 : ℝ) τ := ⟨hτ, le_rfl⟩
    have htm : t ∈ Ioc (0 : ℝ) τ := ⟨ht, htτ⟩
    have h1 := hmono 1 (Or.inl rfl) htm hτm htτ
    have h2 := hmono (-1) (Or.inr rfl) htm hτm htτ
    have hp0 : 0 ≤ t ^ α / α := div_nonneg (Real.rpow_nonneg ht.le _) hα.le
    have hpτ : t ^ α / α ≤ τ ^ α / α :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow ht.le htτ hα.le) hα.le
    simp only at h1 h2
    rw [abs_le]
    constructor
    · nlinarith [abs_nonneg B, le_abs_self B, neg_abs_le B, neg_abs_le (g τ), le_abs_self (g τ),
        mul_le_mul_of_nonneg_left hpτ (abs_nonneg B), mul_nonneg (abs_nonneg B) hp0]
    · nlinarith [abs_nonneg B, le_abs_self B, neg_abs_le B, neg_abs_le (g τ), le_abs_self (g τ),
        mul_le_mul_of_nonneg_left hpτ (abs_nonneg B), mul_nonneg (abs_nonneg B) hp0]
  by_contra hc
  set M := |g τ| + 2 * |B| * (τ ^ α / α) + |v₀| + 1
  have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), |V t - b / t - v₀| < 1 := by
    have := (Metric.tendsto_nhds.mp hzero) 1 one_pos
    filter_upwards [this] with t ht
    rw [Real.dist_eq] at ht
    convert ht using 2
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 τ := Ioc_mem_nhdsGT hτ
  have hev3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), Real.log t < -((M + 1) / |c|) :=
    Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot _)
  obtain ⟨t, h1, h2, h3⟩ := (hev1.and (hev2.and hev3)).exists
  have hcpos : 0 < |c| := abs_pos.mpr hc
  have hgt := hgbound t h2.1 h2.2
  have hM : 0 ≤ M := by positivity
  have hq : 0 ≤ (M + 1) / |c| := div_nonneg (by linarith) hcpos.le
  have hlog : (M + 1) / |c| < |Real.log t| := by
    rw [abs_of_neg (a := Real.log t) (by linarith)]
    linarith
  have hbig : M + 1 < |c * Real.log t| := by
    rw [abs_mul]
    have := (div_lt_iff₀' hcpos).mp hlog
    linarith
  have hsmall : |c * Real.log t| ≤ M := by
    have hcl : c * Real.log t = g t - (V t - b / t - v₀) - v₀ := by simp only [hg]; ring
    rw [hcl]
    calc |g t - (V t - b / t - v₀) - v₀| ≤ |g t| + |V t - b / t - v₀| + |v₀| := by
          have := abs_sub (g t - (V t - b / t - v₀)) v₀
          have := abs_sub (g t) (V t - b / t - v₀)
          linarith
      _ ≤ M := by simp only [M]; linarith
  linarith

end ArithCoh.Jorgenson.PolyakovSurface


namespace ArithCoh.Archimedean.ConformalResolvent

variable {E G F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {J : G →L[ℂ] E} (D : G →L[ℂ] F)

/-- The fixed vectors of the generalized resolvent `J (aOp M)⁻¹ J† M` are exactly the inputs
of zero-energy graph points; in particular they do not depend on `M`. -/
theorem resolvent_fixed_iff (hG : ∀ w v : G, ⟪w, v⟫_ℂ = ⟪J w, J v⟫_ℂ + ⟪D w, D v⟫_ℂ)
    (M : E →L[ℂ] E) (hunit : IsUnit (aOp J M)) (x : E) :
    resolvent J M x = x ↔ ∃ w : G, D w = 0 ∧ J w = x := by
  constructor
  · intro hx
    set w := Ring.inverse (aOp J M) (J.adjoint (M x)) with hw
    have hJw : J w = x := hx
    have hD : ∀ v, ⟪D w, D v⟫_ℂ = 0 := by
      intro v
      have h := resolvent_weak D hG M hunit x v
      rw [hx] at h
      linear_combination h
    exact ⟨w, inner_self_eq_zero.mp (hD w), hJw⟩
  · rintro ⟨w, hDw, rfl⟩
    have haw : aOp J M w = J.adjoint (M (J w)) := by
      apply ext_inner_right ℂ
      intro v
      rw [inner_aOp D hG, hDw, inner_zero_left, add_zero, ContinuousLinearMap.adjoint_inner_left]
    have hw : Ring.inverse (aOp J M) (J.adjoint (M (J w))) = w := by
      rw [← haw]
      exact congrArg (fun T : G →L[ℂ] G => T w) (Ring.inverse_mul_cancel _ hunit)
    change J (Ring.inverse (aOp J M) (J.adjoint (M (J w)))) = J w
    rw [hw]

end ArithCoh.Archimedean.ConformalResolvent

namespace ArithCoh.Archimedean

open ArithCoh.Jorgenson.ZetaContinuity ArithCoh.Jorgenson.PolyakovSurface

set_option synthInstance.maxHeartbeats 400000

variable {K : Type} [Field K] [NumberField K]
  {C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (genericFibreMap C)} {L : C.X.Modules}

local instance polyakovSurfacePointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- The number of zero modes of the actual Laplacian of an area density. -/
def complexFibreZeroModeCount (A : ComplexFibreSmoothAreaDensity C σ hSmooth L) : ℝ :=
  (Nat.card (HeatZetaBridge.ZeroIndex
    (complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H)) : ℝ)

/-- **The actual log-determinant as a cutoff-one finite part.** -/
theorem complexFibreIntegratedZetaDeterminant_log_eq_derivValue
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L) :
    IntegrableOn (fun t => remainder (positiveTrace
        (complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H))
        (complexFibreIntegratedHeatTwoTermExpansion C σ hSmooth L P A H).leading
        ((complexFibreIntegratedHeatTwoTermExpansion C σ hSmooth L P A H).constantTerm -
          complexFibreZeroModeCount P H A) t / t) (Ioi 0) ∧
    Real.log (complexFibreIntegratedZetaDeterminant C σ hSmooth L P A H) =
      -derivValue (positiveTrace
        (complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H))
        (complexFibreIntegratedHeatTwoTermExpansion C σ hSmooth L P A H).leading
        ((complexFibreIntegratedHeatTwoTermExpansion C σ hSmooth L P A H).constantTerm -
          complexFibreZeroModeCount P H A) := by
  set E := complexFibreIntegratedHeatTwoTermExpansion C σ hSmooth L P A H
  have hm := twoTermZetaDerivativeValue_eq_derivValue
    (complexFibreIntegratedHeatSpectralControl C σ hSmooth L P A H) E E.time_pos le_rfl
  refine ⟨hm.1, ?_⟩
  rw [complexFibreIntegratedZetaDeterminant_log, complexFibreIntegratedSpectralZeta_deriv_zero,
    Complex.ofReal_re, hm.2]
  rfl


/-! ### Zero modes are independent of the conformal factor -/

theorem complexFibreZeroModeCount_eq_finrank (A' : ComplexFibreSmoothAreaDensity C σ hSmooth L) :
    complexFibreZeroModeCount P H A' =
      (Module.finrank ℂ (complexFibreIntegratedResolventEigenspace C σ hSmooth L P A' H 1) : ℝ) := by
  unfold complexFibreZeroModeCount
  congr 1
  have hiff : ∀ k : ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A' H,
      complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A' H k = 0 ↔
        k.1 = 1 := by
    intro k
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
  unfold HeatZetaBridge.ZeroIndex
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff)]
  refine (Nat.card_congr (Equiv.sigmaSubtype (β := fun μ : ℂ => Fin (Module.finrank ℂ
    (complexFibreIntegratedResolventEigenspace C σ hSmooth L P A' H μ))) (1 : ℂ))).trans ?_
  simp

variable (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)

local notation "Jg" => complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H
local notation "Dg" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H

/-- The (`u`-independent) space of zero modes in `E_A`: inputs of the graph points with zero
`∂̄`-component. -/
def complexFibreZeroModeSpace : Submodule ℂ (ComplexFibreLineL2 C σ hSmooth L P A H) :=
  (LinearMap.ker (Dg).toLinearMap).map (Jg).toLinearMap

theorem conformalResolvent_fixed_iff (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ)
    (x : ComplexFibreLineL2 C σ hSmooth L P A H) :
    W.conformalResolvent P A H u x = x ↔ x ∈ complexFibreZeroModeSpace P H A := by
  rw [ComplexFibreSmoothWeight.conformalResolvent,
    ConformalResolvent.resolvent_fixed_iff Dg (complexFibreGraph_inner P A H) _
      (W.isUnit_conformal_aOp P A H u)]
  rfl

/-- **Zero modes are conformally invariant**: the zero-mode count of `e^{uΦ}A` equals the
dimension of the fixed space `complexFibreZeroModeSpace`, for every `u`. -/
theorem complexFibreZeroModeCount_conformal (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ) :
    complexFibreZeroModeCount P H (W.conformalArea A u) =
      (Module.finrank ℂ (complexFibreZeroModeSpace P H A) : ℝ) := by
  rw [complexFibreZeroModeCount_eq_finrank]
  congr 1
  have hmap : complexFibreIntegratedResolventEigenspace C σ hSmooth L P (W.conformalArea A u) H 1 =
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
  rw [hmap]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _
    (fun a b hab => by
      have := congrArg (W.conformalTransportInv P A H u) hab
      simpa [W.conformalTransportInv_transport] using this) _)).symm

theorem complexFibreZeroModeCount_conformal_eq (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u v : ℝ) :
    complexFibreZeroModeCount P H (W.conformalArea A u) =
      complexFibreZeroModeCount P H (W.conformalArea A v) := by
  rw [complexFibreZeroModeCount_conformal, complexFibreZeroModeCount_conformal]


/-! ### The curvature law `K_u dµ_u = K₀ dµ₀ - (u/2) Δ_eucl Φ dz` in charts -/

theorem chartHeatMetricJetLaplacian_congr {f g : ℂ → ℝ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    chartHeatMetricJetLaplacian f z = chartHeatMetricJetLaplacian g z := by
  unfold chartHeatMetricJetLaplacian
  have h2 : fderiv ℝ f =ᶠ[𝓝 z] fderiv ℝ g := by
    filter_upwards [h.eventuallyEq_nhds] with w hw
    exact hw.fderiv_eq
  rw [h2.fderiv_eq]

theorem chartHeatMetricJetLaplacian_smul_add {f g : ℂ → ℝ} {z : ℂ} (c : ℝ)
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    chartHeatMetricJetLaplacian (fun w => c * f w + g w) z =
      c * chartHeatMetricJetLaplacian f z + chartHeatMetricJetLaplacian g z := by
  unfold chartHeatMetricJetLaplacian
  have h1 : fderiv ℝ (fun w => c * f w + g w) =ᶠ[𝓝 z]
      fun w => c • fderiv ℝ f w + fderiv ℝ g w := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with w hfw hgw
    rw [fderiv_fun_add ((hfw.differentiableAt (by simp)).const_mul c) (hgw.differentiableAt (by simp)),
      fderiv_const_mul (hfw.differentiableAt (by simp))]
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hg' : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [h1.fderiv_eq, fderiv_fun_add (f := fun w => c • fderiv ℝ f w) (hf'.fun_const_smul c) hg',
    fderiv_fun_const_smul hf']
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem chartHeatMetricJetLaplacian_continuousOn {f : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) : ContinuousOn (chartHeatMetricJetLaplacian f) U := by
  have h2 : ContDiffOn ℝ 0 (fun y => fderiv ℝ (fderiv ℝ f) y) U :=
    (hf.fderiv_of_isOpen hU (m := 1) (WithTop.coe_le_coe.mpr le_top)).fderiv_of_isOpen hU
      (by norm_num)
  have hc := h2.continuousOn
  unfold chartHeatMetricJetLaplacian
  exact ((hc.clm_apply continuousOn_const).clm_apply continuousOn_const).add
    ((hc.clm_apply continuousOn_const).clm_apply continuousOn_const)

/-- **Chart curvature law.** On a chart target,
`Δ_eucl log (e^{uΦ} A) = u Δ_eucl Φ + Δ_eucl log A`. -/
theorem ComplexFibreSmoothWeight.conformalArea_laplacian_log
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ)
    (i : ComplexFibreLineFrameChartIndex C σ L) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target) :
    chartHeatMetricJetLaplacian (fun w => Real.log ((W.conformalArea A u).weight i w)) z =
      u * chartHeatMetricJetLaplacian (W.chart i) z +
        chartHeatMetricJetLaplacian (fun w => Real.log (A.weight i w)) z := by
  have hU := (complexFibreLineFrameChart C σ hSmooth L i).open_target
  have hnh := hU.mem_nhds hz
  rw [← chartHeatMetricJetLaplacian_smul_add u
    (((W.chart_contDiffOn i).contDiffAt hnh).of_le (WithTop.coe_le_coe.mpr le_top))
    ((((A.smooth i).contDiffAt hnh).log (A.positive i z hz).ne').of_le
      (WithTop.coe_le_coe.mpr le_top))]
  apply chartHeatMetricJetLaplacian_congr
  filter_upwards [hnh] with w hw
  change Real.log (Real.exp (u * W.chart i w) * A.weight i w) = _
  rw [Real.log_mul (Real.exp_pos _).ne' (A.positive i w hw).ne', Real.log_exp]

local notation "ρ" => complexFibrePartitionComplexWeightTest C σ hSmooth L P

theorem integrable_partitionWeightTest_mul (i : P.frames) {g : ℂ → ℂ}
    (hg : ContinuousOn g (complexFibreLineFrameChart C σ hSmooth L i.val).target) :
    Integrable (fun z => ρ i z * g z) := by
  have hU := (complexFibreLineFrameChart C σ hSmooth L i.val).open_target
  refine Continuous.integrable_of_hasCompactSupport ?_ ((ρ i).hasCompactSupport.mul_right)
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target
  · exact (map_continuous (ρ i)).continuousAt.mul (hg.continuousAt (hU.mem_nhds hz))
  · have hzs : z ∉ tsupport (ρ i : ℂ → ℂ) := fun h => hz ((ρ i).tsupport_subset h)
    rw [notMem_tsupport_iff_eventuallyEq] at hzs
    refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [hzs] with w hw
    simp [hw]

/-- The weighted Euclidean-Laplacian integral `∑_i ∫ φ_i ρ_i Δ_eucl Φ_i dz`
(`= -∫ φ Δ₀Φ dµ₀` for the positive Laplace–Beltrami operator `Δ₀ = -A⁻¹Δ_eucl` of `A`). -/
def ComplexFibreSmoothWeight.weightedLaplacianIntegral (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (φ : P.frames → ℂ → ℝ) : ℂ :=
  ∑ i : P.frames, ∫ z : ℂ, ((φ i z : ℂ) * ρ i z) *
    (chartHeatMetricJetLaplacian (W.chart i.val) z : ℂ)

/-- Conformal law of the weighted area-log coefficient:
`W_{log A_u}(φ) = W_{log A}(φ) + u ∑_i ∫ φ_i ρ_i Δ_eucl Φ_i`. -/
theorem ComplexFibreSmoothWeight.weightedHeatAreaLogIntegral_conformal
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ) (φ : P.frames → ℂ → ℝ)
    (hφ : ∀ i : P.frames, ContinuousOn (φ i) (complexFibreLineFrameChart C σ hSmooth L i.val).target) :
    complexFibreWeightedHeatAreaLogIntegral C σ hSmooth L P (W.conformalArea A u) φ =
      complexFibreWeightedHeatAreaLogIntegral C σ hSmooth L P A φ +
        u * W.weightedLaplacianIntegral P φ := by
  unfold complexFibreWeightedHeatAreaLogIntegral ComplexFibreSmoothWeight.weightedLaplacianIntegral
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hU := (complexFibreLineFrameChart C σ hSmooth L i.val).open_target
  have hcont : ∀ f : ℂ → ℝ, ContDiffOn ℝ ∞ f (complexFibreLineFrameChart C σ hSmooth L i.val).target →
      Integrable (fun z => ((φ i z : ℂ) * ρ i z) * (chartHeatMetricJetLaplacian f z : ℂ)) := by
    intro f hf
    have := integrable_partitionWeightTest_mul P i (g := fun z =>
      (φ i z : ℂ) * (chartHeatMetricJetLaplacian f z : ℂ))
      ((Complex.continuous_ofReal.comp_continuousOn (hφ i)).mul
        (Complex.continuous_ofReal.comp_continuousOn
          (chartHeatMetricJetLaplacian_continuousOn hU hf)))
    refine this.congr (ae_of_all _ fun z => ?_)
    simp only
    ring
  rw [← integral_const_mul, ← integral_add
    (hcont _ ((A.smooth i.val).log fun z hz => (A.positive i.val z hz).ne'))
    ((hcont _ (W.chart_contDiffOn i.val)).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : ρ i z = 0
  · simp [hz]
  · have hzt : z ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target :=
      (ρ i).tsupport_subset (subset_tsupport _ hz)
    simp only
    rw [W.conformalArea_laplacian_log A u i.val hzt]
    push_cast
    ring

/-- **Weighted curvature law**: `∫ φ K_u dµ_u = ∫ φ K₀ dµ₀ - (u/2) ∑_i ∫ φ_i ρ_i Δ_eucl Φ_i`,
i.e. `K_u dµ_u = (K₀ + (u/2) Δ₀Φ) dµ₀` with `Δ₀ = -A⁻¹ Δ_eucl`. -/
theorem ComplexFibreSmoothWeight.weightedCurvatureIntegral_conformal
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ) (φ : P.frames → ℂ → ℝ)
    (hφ : ∀ i : P.frames, ContinuousOn (φ i) (complexFibreLineFrameChart C σ hSmooth L i.val).target) :
    complexFibreWeightedCurvatureIntegral C σ hSmooth L P (W.conformalArea A u) φ =
      complexFibreWeightedCurvatureIntegral C σ hSmooth L P A φ -
        (u / 2) * W.weightedLaplacianIntegral P φ := by
  have h := W.weightedHeatAreaLogIntegral_conformal P A u φ hφ
  rw [complexFibreWeightedHeatAreaLogIntegral_eq_curvature,
    complexFibreWeightedHeatAreaLogIntegral_eq_curvature] at h
  linear_combination (-1 / 2 : ℂ) * h

/-- The `u`-average of the weighted curvature along the conformal family:
`∫₀¹ ∫ φ K_u dµ_u du = ∫ φ K₀ dµ₀ - ¼ ∑_i ∫ φ_i ρ_i Δ_eucl Φ_i`. -/
theorem ComplexFibreSmoothWeight.integral_weightedCurvatureIntegral_conformal
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (φ : P.frames → ℂ → ℝ)
    (hφ : ∀ i : P.frames, ContinuousOn (φ i) (complexFibreLineFrameChart C σ hSmooth L i.val).target) :
    ∫ u in (0 : ℝ)..1, (complexFibreWeightedCurvatureIntegral C σ hSmooth L P
        (W.conformalArea A u) φ).re =
      (complexFibreWeightedCurvatureIntegral C σ hSmooth L P A φ).re -
        (W.weightedLaplacianIntegral P φ).re / 4 := by
  have h : ∀ u : ℝ, (complexFibreWeightedCurvatureIntegral C σ hSmooth L P
      (W.conformalArea A u) φ).re =
      (complexFibreWeightedCurvatureIntegral C σ hSmooth L P A φ).re -
        u * ((W.weightedLaplacianIntegral P φ).re / 2) := by
    intro u
    rw [W.weightedCurvatureIntegral_conformal P A u φ hφ]
    simp only [Complex.sub_re, Complex.mul_re, Complex.div_re]
    norm_num
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (intervalIntegral.intervalIntegrable_id.mul_const _), intervalIntegral.integral_const,
    intervalIntegral.integral_mul_const, integral_id]
  norm_num
  ring

/-- **Conformal law of the constant heat coefficient.** With the line metric `H` fixed,
`c(e^{uΦ}A) = c(A) - u (∑_i ∫ ρ_i Δ_eucl Φ_i).re / (24π)`. -/
theorem ComplexFibreSmoothWeight.constantTerm_conformal (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) :
    (complexFibreIntegratedHeatTwoTermExpansion C σ hSmooth L P (W.conformalArea A u) H).constantTerm =
      (complexFibreIntegratedHeatTwoTermExpansion C σ hSmooth L P A H).constantTerm -
        u * (W.weightedLaplacianIntegral P (fun _ _ => 1)).re / (24 * Real.pi) := by
  have h := W.weightedHeatAreaLogIntegral_conformal P A u (fun _ _ => 1)
    (fun _ => continuousOn_const)
  rw [complexFibreWeightedHeatAreaLogIntegral_one,
    complexFibreWeightedHeatAreaLogIntegral_one] at h
  simp only [complexFibreIntegratedHeatTwoTermExpansion_constantTerm, h, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

theorem ComplexFibreSmoothWeight.conformalArea_zero_eq (W : ComplexFibreSmoothWeight C σ hSmooth L) :
    W.conformalArea A 0 = A := by
  cases A
  simp only [ComplexFibreSmoothWeight.conformalArea, zero_mul, Real.exp_zero, one_mul]

local notation "TT" => complexFibreIntegratedHeatTwoTermExpansion C σ hSmooth L P

/-- The Duhamel identity for the zero-mode-removed traces along the conformal family. -/
theorem ComplexFibreSmoothWeight.positiveTrace_duhamel (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (V' : ℝ → ℝ) (hV' : ∀ t, 0 < t → V' t = -(1 / t) * ∫ u in (0 : ℝ)..1, W.heatVariation P A H t u)
    (t : ℝ) (ht : 0 < t) :
    positiveTrace (complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P
        (W.conformalArea A 1) H) t -
      positiveTrace (complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P
        (W.conformalArea A 0) H) t = -t * V' t := by
  have hN := complexFibreZeroModeCount_conformal_eq P H A W 1 0
  have hd := W.heatTrace_sub_eq_integral P A H ht
  simp only [positiveTrace, HeatZetaBridge.spectralTrace]
  change (W.heatTrace P A H t 1 - complexFibreZeroModeCount P H (W.conformalArea A 1)) -
    (W.heatTrace P A H t 0 - complexFibreZeroModeCount P H (W.conformalArea A 0)) = _
  rw [hV' t ht, hN, ← hd]
  field_simp
  ring

/-- **The constant heat coefficient is conformally invariant** (given the Duhamel potential
`V` with its small-time limit): `c(e^{Φ}A) = c(A)`. -/
theorem ComplexFibreSmoothWeight.constantTerm_conformal_eq_of_variation
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (V V' : ℝ → ℝ) {v₀ : ℝ}
    (hV' : ∀ t, 0 < t → V' t = -(1 / t) * ∫ u in (0 : ℝ)..1, W.heatVariation P A H t u)
    (hderiv : ∀ t, 0 < t → HasDerivAt V (V' t) t)
    (hzero : Tendsto (fun t => V t -
      ((TT (W.conformalArea A 1) H).leading - (TT (W.conformalArea A 0) H).leading) / t)
      (𝓝[>] 0) (𝓝 v₀)) :
    (TT (W.conformalArea A 1) H).constantTerm = (TT (W.conformalArea A 0) H).constantTerm := by
  have hN := complexFibreZeroModeCount_conformal_eq P H A W 1 0
  have h := constantTerm_eq_of_variation
    (c := (TT (W.conformalArea A 1) H).constantTerm - (TT (W.conformalArea A 0) H).constantTerm)
    (B := (TT (W.conformalArea A 1) H).errorConstant + (TT (W.conformalArea A 0) H).errorConstant)
    (lt_min (TT (W.conformalArea A 1) H).time_pos (TT (W.conformalArea A 0) H).time_pos)
    (by norm_num : (0 : ℝ) < 1 / 2) ?_ (W.positiveTrace_duhamel P H A V' hV') hderiv hzero
  · linarith
  · intro t ht htτ
    have r₁ := (TT (W.conformalArea A 1) H).remainder t ht (htτ.trans (min_le_left _ _))
    have r₀ := (TT (W.conformalArea A 0) H).remainder t ht (htτ.trans (min_le_right _ _))
    change _ ≤ _ * t ^ (1 / 2 : ℝ) at r₁ r₀
    unfold complexFibreZeroModeCount at hN
    simp only [positiveTrace]
    rw [hN]
    generalize (TT (W.conformalArea A 1) H).errorConstant = B₁ at r₁ ⊢
    generalize (TT (W.conformalArea A 0) H).errorConstant = B₀ at r₀ ⊢
    generalize t ^ (1 / 2 : ℝ) = x at r₁ r₀ ⊢
    generalize HeatZetaBridge.spectralTrace (complexFibreIntegratedResolventBasisLaplacianEigenvalue
      C σ hSmooth L P (W.conformalArea A 1) H) t = S₁ at r₁ ⊢
    generalize HeatZetaBridge.spectralTrace (complexFibreIntegratedResolventBasisLaplacianEigenvalue
      C σ hSmooth L P (W.conformalArea A 0) H) t = S₀ at r₀ ⊢
    generalize (TT (W.conformalArea A 1) H).leading = l₁ at r₁ ⊢
    generalize (TT (W.conformalArea A 0) H).leading = l₀ at r₀ ⊢
    generalize (TT (W.conformalArea A 1) H).constantTerm = c₁ at r₁ ⊢
    generalize (TT (W.conformalArea A 0) H).constantTerm = c₀ at r₀ ⊢
    generalize (Nat.card (HeatZetaBridge.ZeroIndex (complexFibreIntegratedResolventBasisLaplacianEigenvalue
      C σ hSmooth L P (W.conformalArea A 0) H)) : ℝ) = N
    rw [_root_.abs_le] at r₁ r₀ ⊢
    rw [sub_div, add_mul]
    constructor
    · linarith [r₁.1, r₀.2]
    · linarith [r₁.2, r₀.1]

/-- **Gauss–Bonnet invariance, spectrally.** Under the same hypotheses,
`(∑_i ∫ ρ_i Δ_eucl Φ_i).re = 0`, i.e. `∫ Δ₀Φ dµ₀ = 0`. -/
theorem ComplexFibreSmoothWeight.weightedLaplacianIntegral_one_re_eq_zero
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (V V' : ℝ → ℝ) {v₀ : ℝ}
    (hV' : ∀ t, 0 < t → V' t = -(1 / t) * ∫ u in (0 : ℝ)..1, W.heatVariation P A H t u)
    (hderiv : ∀ t, 0 < t → HasDerivAt V (V' t) t)
    (hzero : Tendsto (fun t => V t -
      ((TT (W.conformalArea A 1) H).leading - (TT (W.conformalArea A 0) H).leading) / t)
      (𝓝[>] 0) (𝓝 v₀)) :
    (W.weightedLaplacianIntegral P (fun _ _ => 1)).re = 0 := by
  have h := W.constantTerm_conformal_eq_of_variation P H A V V' hV' hderiv hzero
  rw [W.constantTerm_conformal P H A 1, W.constantTerm_conformal P H A 0] at h
  have hπ : (0 : ℝ) < 24 * Real.pi := by positivity
  field_simp at h
  linarith

/-- **Polyakov on `X_σ`.** For the conformal family `A_u = e^{uΦ}A` (line metric `H` fixed),
the determinants of the actual Laplacians at `u = 1` and `u = 0` satisfy
`log det Δ_1 - log det Δ_0 = V_∞ - v₀` for any `V` with
`V'(t) = -(1/t) ∫₀¹ ∑ tλe^{-tλ}⟨b, M_Φ b⟩_u du` (the Duhamel identity is proved,
`heatTrace_sub_eq_integral`), `V(t) - (b₁ - b₀)/t → v₀` at `0⁺` and `V → V_∞` at `∞`.
Zero modes are discharged (`complexFibreZeroModeCount_conformal_eq`) and the constant
heat coefficients are shown equal (`constantTerm_conformal_eq_of_variation`). -/
theorem polyakov_surface (W : ComplexFibreSmoothWeight C σ hSmooth L) (V V' : ℝ → ℝ)
    {v₀ Vinf : ℝ}
    (hV' : ∀ t, 0 < t → V' t = -(1 / t) * ∫ u in (0 : ℝ)..1, W.heatVariation P A H t u)
    (hderiv : ∀ t, 0 < t → HasDerivAt V (V' t) t)
    (hzero : Tendsto (fun t => V t -
      ((TT (W.conformalArea A 1) H).leading - (TT (W.conformalArea A 0) H).leading) / t)
      (𝓝[>] 0) (𝓝 v₀))
    (hinf : Tendsto V atTop (𝓝 Vinf)) :
    Real.log (complexFibreIntegratedZetaDeterminant C σ hSmooth L P (W.conformalArea A 1) H) -
      Real.log (complexFibreIntegratedZetaDeterminant C σ hSmooth L P (W.conformalArea A 0) H) =
      Vinf - v₀ := by
  have hN := complexFibreZeroModeCount_conformal_eq P H A W 1 0
  have hc := W.constantTerm_conformal_eq_of_variation P H A V V' hV' hderiv hzero
  obtain ⟨h₁, e₁⟩ := complexFibreIntegratedZetaDeterminant_log_eq_derivValue P H (W.conformalArea A 1)
  obtain ⟨h₀, e₀⟩ := complexFibreIntegratedZetaDeterminant_log_eq_derivValue P H (W.conformalArea A 0)
  rw [e₁, e₀]
  refine logDet_variation_pos h₁ h₀ (W.positiveTrace_duhamel P H A V' hV') rfl ?_ hderiv hzero hinf
  rw [hc, hN]; ring

/-- **Polyakov on `X_σ`, curvature form.** If the small-time limit of `V` is the expected
`v₀ = (1/12π) ∫₀¹ ∫ Φ K_u dµ_u du`, then
`log det Δ_{e^Φ A} - log det Δ_A = V_∞ - (1/12π)(∫ Φ K₀ dµ₀ - ¼ ∑_i ∫ Φ_i ρ_i Δ_eucl Φ_i)`
(`= V_∞ - (1/12π)(∫ΦK₀dµ₀ + ¼∫ΦΔ₀Φ dµ₀)` with `Δ₀ = -A⁻¹Δ_eucl ≥ 0`). -/
theorem polyakov_surface_curvature (W : ComplexFibreSmoothWeight C σ hSmooth L) (V V' : ℝ → ℝ)
    {Vinf : ℝ}
    (hV' : ∀ t, 0 < t → V' t = -(1 / t) * ∫ u in (0 : ℝ)..1, W.heatVariation P A H t u)
    (hderiv : ∀ t, 0 < t → HasDerivAt V (V' t) t)
    (hzero : Tendsto (fun t => V t -
      ((TT (W.conformalArea A 1) H).leading - (TT (W.conformalArea A 0) H).leading) / t)
      (𝓝[>] 0) (𝓝 ((1 / (12 * Real.pi)) * ∫ u in (0 : ℝ)..1,
        (complexFibreWeightedCurvatureIntegral C σ hSmooth L P (W.conformalArea A u)
          (W.charts P)).re)))
    (hinf : Tendsto V atTop (𝓝 Vinf)) :
    Real.log (complexFibreIntegratedZetaDeterminant C σ hSmooth L P (W.conformalArea A 1) H) -
      Real.log (complexFibreIntegratedZetaDeterminant C σ hSmooth L P A H) =
      Vinf - (1 / (12 * Real.pi)) *
        ((complexFibreWeightedCurvatureIntegral C σ hSmooth L P A (W.charts P)).re -
          (W.weightedLaplacianIntegral P (W.charts P)).re / 4) := by
  have h := polyakov_surface P H A W V V' hV' hderiv hzero hinf
  rw [W.conformalArea_zero_eq A,
    W.integral_weightedCurvatureIntegral_conformal P A (W.charts P)
      (fun i => (W.charts_contDiffOn P i).continuousOn)] at h
  exact h

end ArithCoh.Archimedean
