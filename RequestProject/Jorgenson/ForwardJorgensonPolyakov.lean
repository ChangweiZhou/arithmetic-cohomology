module

public import RequestProject.Jorgenson.ForwardJorgensonZetaContinuity
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Jorgenson Proposition 1.1 (Polyakov), j = 0, from Seeley's theorem

For µ_u = e^{uφ} µ₀ (u ∈ [0,1]) the scalar Laplacians are Δ_u = e^{-uφ} Δ₀.
Duhamel's formula d/du Tr e^{-tΔ_u} = t Tr(φ Δ_u e^{-tΔ_u}) = -t ∂_t Tr(φ e^{-tΔ_u}),
integrated over u, gives for the heat traces (zero mode removed)

  θ₁(t) - θ₀(t) = -t V'(t),   V(t) = ∫₀¹ Tr(φ e^{-tΔ_u}) du.

* `derivValue_neg_t_deriv` (the Mellin step): if V = v/t + v₀ + o(1) as t → 0
  and V → V_∞ as t → ∞, then the ζ'(0) finite-part value of -t V' is v₀ - V_∞.
* `logDet_variation`: log det Δ₁ - log det Δ₀ = V_∞ - v₀.
* `proposition_1_1`: with Seeley's coefficient v₀ = (1/12π) ∫₀¹ ∫ φ K_u dµ_u du,
  the curvature law K_u dµ_u = (K₀ + (u/2) Δ₀φ) dµ₀, and
  V_∞ = ∫₀¹ ⟨φ⟩_{µ_u} du = log vol₁ - log vol₀:

    c_{Δ,µ₁} - c_{Δ,µ₀} = -(1/12π) (∫ φ K₀ dµ₀ + ¼ ∫ φ Δ₀φ dµ₀)
                        = (1/6) ∫ φ ½ (c₁(µ₁) + c₁(µ₀)),  c₁(µ) = -(K/2π) µ.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set intervalIntegral

namespace ArithCoh.Jorgenson.Polyakov

open ArithCoh.Jorgenson.ZetaContinuity

/-- The Mellin step: the finite-part ζ'(0) value of -t V'(t) is v₀ - V_∞. -/
theorem derivValue_neg_t_deriv {V V' : ℝ → ℝ} {v v₀ Vinf : ℝ}
    (hderiv : ∀ t, 0 < t → HasDerivAt V (V' t) t)
    (hint : IntegrableOn (fun t => remainder (fun t => -t * V' t) v 0 t / t) (Ioi 0))
    (hzero : Tendsto (fun t => V t - v / t) (𝓝[>] 0) (𝓝 v₀))
    (hinf : Tendsto V atTop (𝓝 Vinf)) :
    derivValue (fun t => -t * V' t) v 0 = v₀ - Vinf := by
  -- on (0,1] the integrand is -(V - v/t)', on (1,∞) it is -V'
  have hIoc : ∀ t ∈ Ioc (0 : ℝ) 1,
      remainder (fun t => -t * V' t) v 0 t / t = -(V' t + v / t ^ 2) := by
    intro t ht
    simp only [remainder, indicator_of_mem ht, add_zero]
    have := ht.1.ne'
    field_simp
    ring
  have hIoi : ∀ t ∈ Ioi (1 : ℝ), remainder (fun t => -t * V' t) v 0 t / t = -V' t := by
    intro t ht
    have hn : t ∉ Ioc (0 : ℝ) 1 := fun h => absurd h.2 (not_le.mpr ht)
    simp only [remainder, indicator_of_notMem hn, sub_zero]
    have : t ≠ 0 := by linarith [mem_Ioi.mp ht]
    field_simp
  have hint1 : IntegrableOn (fun t => remainder (fun t => -t * V' t) v 0 t / t) (Ioc 0 1) :=
    hint.mono_set Ioc_subset_Ioi_self
  have hint2 : IntegrableOn (fun t => remainder (fun t => -t * V' t) v 0 t / t) (Ioi 1) :=
    hint.mono_set (Ioi_subset_Ioi zero_le_one)
  -- (1, ∞)
  have hpart2 : ∫ t in Ioi 1, remainder (fun t => -t * V' t) v 0 t / t = V 1 - Vinf := by
    rw [setIntegral_congr_fun measurableSet_Ioi hIoi]
    have hV'int : IntegrableOn V' (Ioi 1) := by
      have h := hint2.congr_fun hIoi measurableSet_Ioi
      have h2 : IntegrableOn (fun t => -(-V' t)) (Ioi 1) := h.neg
      simpa using h2
    rw [MeasureTheory.integral_neg, integral_Ioi_of_hasDerivAt_of_tendsto
      (hderiv 1 one_pos).continuousAt.continuousWithinAt
      (fun x hx => hderiv x (lt_trans one_pos hx)) hV'int hinf]
    ring
  -- (0, 1]: g = V - v/t extended by v₀ at 0
  let g : ℝ → ℝ := fun t => if t = 0 then v₀ else V t - v / t
  have hg_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt g (V' x + v / x ^ 2) x := by
    intro x hx
    have hx0 := hx.1
    have h1 : HasDerivAt (fun t => V t - v / t) (V' x + v / x ^ 2) x := by
      have hinv : HasDerivAt (fun t : ℝ => v / t) ((0 * id x - v * 1) / id x ^ 2) x :=
        (hasDerivAt_const x v).div (hasDerivAt_id x) hx0.ne'
      exact ((hderiv x hx0).sub hinv).congr_deriv (by simp only [id]; ring)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx0] with t ht
    simp [g, ht.ne']
  have hg_cont : ContinuousOn g (Icc 0 1) := by
    intro x hx
    rcases hx.1.eq_or_lt with h0 | hpos
    · subst h0
      have : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := by
        simp only [g, if_pos rfl]
        refine hzero.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp [(mem_Ioi.mp ht).ne']
      exact (continuousWithinAt_Ioi_iff_Ici.mp this).mono (fun y hy => hy.1)
    · have hd : HasDerivAt (fun t => V t - v / t) (V' x + v / x ^ 2) x := by
        have hinv : HasDerivAt (fun t : ℝ => v / t) ((0 * id x - v * 1) / id x ^ 2) x :=
          (hasDerivAt_const x v).div (hasDerivAt_id x) hpos.ne'
        exact ((hderiv x hpos).sub hinv).congr_deriv (by simp only [id]; ring)
      have hc : ContinuousAt g x := by
        refine hd.continuousAt.congr ?_
        filter_upwards [lt_mem_nhds hpos] with t ht
        simp [g, ht.ne']
      exact hc.continuousWithinAt
  have hg'int : IntervalIntegrable (fun t => V' t + v / t ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have h := hint1.congr_fun hIoc measurableSet_Ioc
    have h2 : IntegrableOn (fun t => -(-(V' t + v / t ^ 2))) (Ioc 0 1) := h.neg
    simpa using h2
  have hpart1 : ∫ t in Ioc 0 1, remainder (fun t => -t * V' t) v 0 t / t = -(V 1 - v - v₀) := by
    rw [setIntegral_congr_fun measurableSet_Ioc hIoc, MeasureTheory.integral_neg,
      ← intervalIntegral.integral_of_le zero_le_one,
      integral_eq_sub_of_hasDerivAt_of_le zero_le_one hg_cont hg_deriv hg'int]
    simp [g]
  unfold derivValue
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint1 hint2, hpart1, hpart2]
  simp
  ring

/-- **Variation of log det** along the conformal family:
log det Δ₁ - log det Δ₀ = V_∞ - v₀, where log det = -ζ'(0) and the small-time
data of θ₁ - θ₀ = -t V' are (v, 0) (the constant term χ/6 - h⁰ is metric
independent). -/
theorem logDet_variation {θ₁ θ₀ V V' : ℝ → ℝ} {b₁ c₁ b₀ c₀ v v₀ Vinf : ℝ}
    (h₁ : IntegrableOn (fun t => remainder θ₁ b₁ c₁ t / t) (Ioi 0))
    (h₀ : IntegrableOn (fun t => remainder θ₀ b₀ c₀ t / t) (Ioi 0))
    (duhamel : ∀ t, θ₁ t - θ₀ t = -t * V' t) (hb : b₁ - b₀ = v) (hc : c₁ - c₀ = 0)
    (hderiv : ∀ t, 0 < t → HasDerivAt V (V' t) t)
    (hzero : Tendsto (fun t => V t - v / t) (𝓝[>] 0) (𝓝 v₀))
    (hinf : Tendsto V atTop (𝓝 Vinf)) :
    -derivValue θ₁ b₁ c₁ - -derivValue θ₀ b₀ c₀ = Vinf - v₀ := by
  have hsub := derivValue_sub h₁ h₀
  have hfun : (fun t => θ₁ t - θ₀ t) = fun t => -t * V' t := funext duhamel
  rw [hfun, hb, hc] at hsub
  have hint : IntegrableOn (fun t => remainder (fun t => -t * V' t) v 0 t / t) (Ioi 0) := by
    have : IntegrableOn (fun t => remainder θ₁ b₁ c₁ t / t - remainder θ₀ b₀ c₀ t / t)
        (Ioi 0) := h₁.sub h₀
    refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [remainder]
    by_cases h : t ∈ Ioc (0 : ℝ) 1
    · simp only [indicator_of_mem h]
      rw [div_sub_div_same]
      congr 1
      rw [← duhamel t, ← hb, sub_div]
      linarith
    · simp only [indicator_of_notMem h]
      rw [div_sub_div_same]
      congr 1
      rw [← duhamel t]
      ring
  rw [derivValue_neg_t_deriv hderiv hint hzero hinf] at hsub
  linarith

/-- **Proposition 1.1** (j = 0). With Seeley's constant coefficient
v₀ = (1/12π) ∫₀¹ ∫ φ K_u dµ_u du, the curvature law ∫ φ K_u dµ_u =
∫ φ K₀ dµ₀ + (u/2) ∫ φ Δ₀φ dµ₀ (so v₀ = (1/12π)(IK + ¼ IΔ)), and
V_∞ = log vol₁ - log vol₀, the structure constants satisfy
c₁ - c₀ = -(1/12π)(∫ φ K₀ dµ₀ + ¼ ∫ φ Δ₀φ dµ₀). -/
theorem proposition_1_1 (logDet₁ logDet₀ logVol₁ logVol₀ IK IΔ v₀ Vinf : ℝ)
    (variation : logDet₁ - logDet₀ = Vinf - v₀)
    (seeley : v₀ = (IK + IΔ / 4) / (12 * Real.pi))
    (volume_term : Vinf = logVol₁ - logVol₀) :
    (logDet₁ - logVol₁) - (logDet₀ - logVol₀) = -(IK + IΔ / 4) / (12 * Real.pi) := by
  rw [neg_div]
  linarith

/-- The u-integral in Seeley's coefficient: ∫₀¹ (IK + (u/2) IΔ) du = IK + IΔ/4. -/
theorem seeley_u_integral (IK IΔ : ℝ) :
    ∫ u in (0 : ℝ)..1, (IK + u / 2 * IΔ) = IK + IΔ / 4 := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => IK * u + u ^ 2 / 4 * IΔ) (IK + x / 2 * IΔ) x := by
    intro x _
    have := ((hasDerivAt_id x).const_mul IK).add (((hasDerivAt_pow 2 x).div_const 4).mul_const IΔ)
    convert this using 1
    rw [show (2:ℕ) - 1 = 1 from rfl, pow_one]; push_cast; ring
  rw [integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.add ((continuous_id.div_const 2).mul continuous_const)).intervalIntegrable 0 1)]
  ring

end ArithCoh.Jorgenson.Polyakov
