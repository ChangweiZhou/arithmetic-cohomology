module

public import RequestProject.Jorgenson.Gluing.CapModeExistVolterra

/-!
# The Wronskian of two decaying tip solutions with affinely related potentials

Let `v'' = V v` and `w'' = (V + c E) w` on `ℝ`, with `V ≥ 0`, `V + c E ≥ 0`, `E` continuous,
`|E t| ≤ C e^{2t}`, and both solutions *decaying at the tip* in the sense of
`decaying_solution_exists` (`IsTipSol a`): `v v' → 0`, `e^{-as} v → 1` at `-∞`, `v ≠ 0`.

* `IsTipSol.sq_monotone`: `v²` is monotone (`(v v')' = v'² + V v² ≥ 0`, `v v' → 0`), so
  `|v t| ≤ |v s|` for `t ≤ s`; `IsTipSol.mul_pos`: `v t v s > 0`.
* **`wronskian_eq_integral`**: `v w' − v' w = c ∫_{-∞}^s E v w`. The Wronskian has derivative
  `c E v w`; the difference with the integral is a constant `L`; if `L ≠ 0`, the ratio
  `ρ = w/v` has `(Lρ)' = L W / v² ≥ L²/(2 v(0)²) > 0` near `-∞`, so `Lρ → -∞`, contradicting
  `ρ → 1`.
* **`abs_log_ratio_le`**: with `E ≥ 0`, for `t ≤ S`,
  `|log((w t / v t)/(w S / v S))| ≤ |c| (∫_{-∞}^S E) (S − t)` (the log-derivative of `ρ` is
  `W/(v w)`, bounded by `|c| ∫_{-∞}^s E`).
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory

namespace ArithCoh.Jorgenson.Gluing.CapRobinDeriv

open ArithCoh.Jorgenson.Gluing.CapModeExist

/-- A solution of `v'' = V v` on `ℝ`, decaying at the tip `-∞` like `e^{as}`, nonvanishing. -/
structure IsTipSol (a : ℝ) (V v v' : ℝ → ℝ) : Prop where
  hv : ∀ s, HasDerivAt v (v' s) s
  hv' : ∀ s, HasDerivAt v' (V s * v s) s
  htip : Tendsto (fun s => v s * v' s) atBot (𝓝 0)
  hnorm : Tendsto (fun s => Real.exp (-(a * s)) * v s) atBot (𝓝 1)
  hne : ∀ s, v s ≠ 0

namespace IsTipSol

variable {a : ℝ} {V v v' : ℝ → ℝ}

theorem continuous (h : IsTipSol a V v v') : Continuous v :=
  continuous_iff_continuousAt.2 fun s => (h.hv s).continuousAt

theorem sq_monotone (h : IsTipSol a V v v') (hV : ∀ s, 0 ≤ V s) :
    Monotone fun s => v s ^ 2 := by
  have hP : ∀ s, HasDerivAt (fun s => v s * v' s) (v' s ^ 2 + V s * v s ^ 2) s := fun s => by
    convert (h.hv s).mul (h.hv' s) using 1; ring
  have hPmono : Monotone (fun s => v s * v' s) :=
    monotone_of_deriv_nonneg (fun s => (hP s).differentiableAt) fun s => by
      rw [(hP s).deriv]; nlinarith [hV s, sq_nonneg (v' s), sq_nonneg (v s)]
  have hPnn : ∀ s, 0 ≤ v s * v' s := by
    intro s
    by_contra hneg
    push_neg at hneg
    obtain ⟨t, ht1, ht2⟩ :=
      ((h.htip.eventually (lt_mem_nhds hneg)).and (eventually_le_atBot s)).exists
    exact absurd (hPmono ht2) (not_le.mpr ht1)
  have hQ : ∀ s, HasDerivAt (fun s => v s ^ 2) (2 * (v s * v' s)) s := fun s => by
    convert (h.hv s).pow 2 using 1; simp; ring
  exact monotone_of_deriv_nonneg (fun s => (hQ s).differentiableAt) fun s => by
    rw [(hQ s).deriv]; linarith [hPnn s]

theorem abs_le_abs (h : IsTipSol a V v v') (hV : ∀ s, 0 ≤ V s) {t s : ℝ} (hts : t ≤ s) :
    |v t| ≤ |v s| :=
  sq_le_sq.mp (h.sq_monotone hV hts)

theorem mul_pos (h : IsTipSol a V v v') (t s : ℝ) : 0 < v t * v s := by
  by_contra hle
  push_neg at hle
  have h0 : (0 : ℝ) ∈ uIcc (v t) (v s) := by
    rw [mem_uIcc]
    rcases mul_nonpos_iff.mp hle with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h1, h2⟩
  obtain ⟨c, -, hc⟩ := intermediate_value_uIcc h.continuous.continuousOn h0
  exact h.hne c hc

theorem div_pos (h : IsTipSol a V v v') (t s : ℝ) : 0 < v t / v s := by
  have h1 := h.mul_pos t s
  have h2 : 0 < v s * v s := mul_self_pos.mpr (h.hne s)
  have e : v t / v s = (v t * v s) / (v s * v s) := by field_simp [h.hne s]
  rw [e]; exact _root_.div_pos h1 h2

theorem div_le_one (h : IsTipSol a V v v') (hV : ∀ s, 0 ≤ V s) {t s : ℝ} (hts : t ≤ s) :
    v t / v s ≤ 1 := by
  calc v t / v s ≤ |v t / v s| := le_abs_self _
    _ = |v t| / |v s| := abs_div _ _
    _ ≤ 1 := (_root_.div_le_one (abs_pos.mpr (h.hne s))).mpr (h.abs_le_abs hV hts)

end IsTipSol

section Wronskian

variable {a c C : ℝ} {V E v v' w w' : ℝ → ℝ}

theorem integrableOn_of_abs_le_exp (hf : Continuous E)
    (hE : ∀ t, |E t| ≤ C * Real.exp (2 * t)) (r : ℝ) : IntegrableOn E (Iic r) := by
  refine Integrable.mono' ((integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 2) r).const_mul C)
    hf.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs]; exact hE t

theorem integrableOn_E_mul (hEc : Continuous E) (hE : ∀ t, |E t| ≤ C * Real.exp (2 * t))
    (hV : ∀ s, 0 ≤ V s) (hV2 : ∀ s, 0 ≤ V s + c * E s)
    (hv : IsTipSol a V v v') (hw : IsTipSol a (fun s => V s + c * E s) w w') (r : ℝ) :
    IntegrableOn (fun t => E t * (v t * w t)) (Iic r) := by
  refine Integrable.mono' ((integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 2) r).const_mul
    (C * (|v r| * |w r|))) (hEc.mul (hv.continuous.mul hw.continuous)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun t ht => ?_)
  have ht' : t ≤ r := ht
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have h1 := hv.abs_le_abs hV ht'
  have h2 := hw.abs_le_abs hV2 ht'
  have h3 : |v t| * |w t| ≤ |v r| * |w r| :=
    mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)
  calc |E t| * (|v t| * |w t|) ≤ C * Real.exp (2 * t) * (|v r| * |w r|) :=
        mul_le_mul (hE t) h3 (by positivity) ((abs_nonneg _).trans (hE t))
    _ = _ := by ring

/-- **The Wronskian identity** `v w' − v' w = c ∫_{-∞}^s E v w`. -/
theorem wronskian_eq_integral (hEc : Continuous E) (hE : ∀ t, |E t| ≤ C * Real.exp (2 * t))
    (hV : ∀ s, 0 ≤ V s) (hV2 : ∀ s, 0 ≤ V s + c * E s)
    (hv : IsTipSol a V v v') (hw : IsTipSol a (fun s => V s + c * E s) w w') (s : ℝ) :
    v s * w' s - v' s * w s = c * ∫ t in Iic s, E t * (v t * w t) := by
  set g : ℝ → ℝ := fun t => E t * (v t * w t) with hgdef
  have hg : Continuous g := hEc.mul (hv.continuous.mul hw.continuous)
  have hgi := integrableOn_E_mul hEc hE hV hV2 hv hw
  set G : ℝ → ℝ := fun r => ∫ t in Iic r, g t with hGdef
  have hG : ∀ r, HasDerivAt G (g r) r := hasDerivAt_integral_Iic hg hgi
  set W : ℝ → ℝ := fun r => v r * w' r - v' r * w r with hWdef
  have hW : ∀ r, HasDerivAt W (c * g r) r := fun r => by
    have h := ((hv.hv r).mul (hw.hv' r)).sub ((hv.hv' r).mul (hw.hv r))
    convert h using 1
    simp only [hgdef]
    ring
  have hF : ∀ r, HasDerivAt (fun r => W r - c * G r) 0 r := fun r => by
    convert (hW r).sub ((hG r).const_mul c) using 1; ring
  have hconst := is_const_of_deriv_eq_zero (fun r => (hF r).differentiableAt)
    (fun r => (hF r).deriv)
  set L := W 0 - c * G 0 with hLdef
  have hWL : ∀ r, W r = L + c * G r := fun r => by
    have := hconst r 0
    simp only at this
    linarith
  -- `G → 0` at the tip
  have hGbd : ∀ r ≤ 0, |G r| ≤ C * (|v 0| * |w 0|) * (Real.exp (2 * r) / 2) := by
    intro r hr
    rw [← integral_exp_mul_Iic (by norm_num : (0 : ℝ) < 2), ← integral_const_mul,
      ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le
      ((integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 2) r).const_mul _) ?_
    refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun t ht => ?_)
    have ht' : t ≤ 0 := le_trans ht hr
    simp only [hgdef, Real.norm_eq_abs, abs_mul]
    have h3 : |v t| * |w t| ≤ |v 0| * |w 0| :=
      mul_le_mul (hv.abs_le_abs hV ht') (hw.abs_le_abs hV2 ht') (abs_nonneg _) (abs_nonneg _)
    calc |E t| * (|v t| * |w t|) ≤ C * Real.exp (2 * t) * (|v 0| * |w 0|) :=
          mul_le_mul (hE t) h3 (by positivity) ((abs_nonneg _).trans (hE t))
      _ = _ := by ring
  have hGt : Tendsto G atBot (𝓝 0) := by
    have hlim : Tendsto (fun r : ℝ => C * (|v 0| * |w 0|) * (Real.exp (2 * r) / 2)) atBot
        (𝓝 0) := by
      have h2 : Tendsto (fun r : ℝ => 2 * r) atBot atBot :=
        tendsto_id.const_mul_atBot (by norm_num)
      have := ((Real.tendsto_exp_atBot.comp h2).div_const 2).const_mul (C * (|v 0| * |w 0|))
      simpa using this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_le_atBot 0] with r hr
    rw [Real.norm_eq_abs]; exact hGbd r hr
  have hcG : Tendsto (fun r => c * G r) atBot (𝓝 0) := by simpa using hGt.const_mul c
  -- the ratio `ρ = w / v`
  set ρ : ℝ → ℝ := fun r => w r / v r with hρdef
  have hρ : ∀ r, HasDerivAt ρ (W r / v r ^ 2) r := fun r => by
    convert (hw.hv r).div (hv.hv r) (hv.hne r) using 1
    simp only [hWdef]; ring
  have hρt : Tendsto ρ atBot (𝓝 1) := by
    have h := hw.hnorm.div hv.hnorm one_ne_zero
    rw [div_one] at h
    refine h.congr fun r => ?_
    simp only [hρdef]
    exact mul_div_mul_left _ _ (Real.exp_pos _).ne'
  have hL0 : L = 0 := by
    by_contra hL
    have hLpos : 0 < |L| := abs_pos.mpr hL
    have hv0 : 0 < v 0 ^ 2 := by have := hv.hne 0; positivity
    set ε := L ^ 2 / 2 / v 0 ^ 2 with hεdef
    have hε : 0 < ε := by have := sq_pos_of_ne_zero hL; positivity
    obtain ⟨s₁, hs₁⟩ := Filter.eventually_atBot.1
      ((hcG.eventually (Metric.closedBall_mem_nhds 0 (half_pos hLpos))).and
        (eventually_le_atBot 0))
    have hder : ∀ r ≤ s₁, ε ≤ L * (W r / v r ^ 2) := by
      intro r hr
      obtain ⟨h1, h2⟩ := hs₁ r hr
      rw [Real.dist_eq, sub_zero] at h1
      have hvr : 0 < v r ^ 2 := by have := hv.hne r; positivity
      have hvr0 : v r ^ 2 ≤ v 0 ^ 2 := hv.sq_monotone hV h2
      have hLW : L ^ 2 / 2 ≤ L * W r := by
        rw [hWL r]
        have : -(|L| * (|L| / 2)) ≤ L * (c * G r) := by
          have := abs_mul L (c * G r)
          have h3 : |L * (c * G r)| ≤ |L| * (|L| / 2) :=
            this ▸ mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          linarith [neg_abs_le (L * (c * G r))]
        nlinarith [sq_abs L]
      rw [hεdef, ← mul_div_assoc]
      calc L ^ 2 / 2 / v 0 ^ 2 ≤ L ^ 2 / 2 / v r ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) hvr hvr0
        _ ≤ L * W r / v r ^ 2 := div_le_div_of_nonneg_right hLW hvr.le
    have hmono : MonotoneOn (fun r => L * ρ r - ε * r) (Iic s₁) := by
      have hd : ∀ r, HasDerivAt (fun r => L * ρ r - ε * r) (L * (W r / v r ^ 2) - ε) r :=
        fun r => by
          convert ((hρ r).const_mul L).sub ((hasDerivAt_id r).const_mul ε) using 1; simp
      refine monotoneOn_of_deriv_nonneg (convex_Iic s₁)
        (fun r _ => (hd r).continuousAt.continuousWithinAt)
        (fun r _ => (hd r).differentiableAt.differentiableWithinAt) fun r hr => ?_
      rw [interior_Iic] at hr
      rw [(hd r).deriv]
      linarith [hder r (le_of_lt hr)]
    have hle : ∀ r ≤ s₁, L * ρ r ≤ L * ρ s₁ - ε * (s₁ - r) := fun r hr => by
      have := hmono hr (le_refl s₁ : s₁ ∈ Iic s₁) hr
      simp only at this
      linarith
    have hbot : Tendsto (fun r => L * ρ s₁ - ε * (s₁ - r)) atBot atBot := by
      have h1 : Tendsto (fun r : ℝ => ε * r) atBot atBot :=
        tendsto_id.const_mul_atBot hε
      have := tendsto_atBot_add_const_left atBot (L * ρ s₁ - ε * s₁) h1
      refine this.congr fun r => ?_
      ring
    have hLρ : Tendsto (fun r => L * ρ r) atBot atBot :=
      tendsto_atBot_mono' atBot (Filter.eventually_atBot.2 ⟨s₁, hle⟩) hbot
    exact not_tendsto_nhds_of_tendsto_atBot hLρ (L * 1) (hρt.const_mul L)
  have := hWL s
  rw [hL0, zero_add] at this
  exact this

/-- **The log-ratio bound.** With `E ≥ 0`, for `t ≤ S`:
`|log((w t / v t)/(w S / v S))| ≤ |c| (∫_{-∞}^S E) (S − t)`. -/
theorem abs_log_ratio_le (hEc : Continuous E) (hE : ∀ t, |E t| ≤ C * Real.exp (2 * t))
    (hE0 : ∀ t, 0 ≤ E t) (hV : ∀ s, 0 ≤ V s) (hV2 : ∀ s, 0 ≤ V s + c * E s)
    (hv : IsTipSol a V v v') (hw : IsTipSol a (fun s => V s + c * E s) w w') {t S : ℝ}
    (htS : t ≤ S) :
    |Real.log ((w t / v t) / (w S / v S))| ≤ |c| * (∫ x in Iic S, E x) * (S - t) := by
  set ρ : ℝ → ℝ := fun r => w r / v r with hρdef
  have hρne : ∀ r, ρ r ≠ 0 := fun r => div_ne_zero (hw.hne r) (hv.hne r)
  set W : ℝ → ℝ := fun r => v r * w' r - v' r * w r with hWdef
  have hρ : ∀ r, HasDerivAt ρ (W r / v r ^ 2) r := fun r => by
    convert (hw.hv r).div (hv.hv r) (hv.hne r) using 1
    simp only [hWdef]; ring
  have hf : ∀ r, HasDerivAt (fun r => Real.log (ρ r)) (W r / (v r * w r)) r := fun r => by
    convert (hρ r).log (hρne r) using 1
    simp only [hρdef]
    field_simp [hv.hne r, hw.hne r]
  have hEi := integrableOn_of_abs_le_exp hEc hE
  set M := ∫ x in Iic S, E x
  have hbound : ∀ r ≤ S, |W r / (v r * w r)| ≤ |c| * M := by
    intro r hr
    have hvw : 0 < |v r * w r| := abs_pos.mpr (mul_ne_zero (hv.hne r) (hw.hne r))
    rw [abs_div, div_le_iff₀ hvw]
    have hWr : W r = c * ∫ t in Iic r, E t * (v t * w t) :=
      wronskian_eq_integral hEc hE hV hV2 hv hw r
    rw [hWr, abs_mul]
    have h1 : |∫ t in Iic r, E t * (v t * w t)| ≤ (∫ t in Iic r, E t) * |v r * w r| := by
      rw [← integral_mul_const, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le ((hEi r).mul_const _) ?_
      refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun t ht => ?_)
      have ht' : t ≤ r := ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hE0 t), abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hv.abs_le_abs hV ht')
        (hw.abs_le_abs hV2 ht') (abs_nonneg _) (abs_nonneg _)) (hE0 t)
    have h2 : (∫ t in Iic r, E t) ≤ M :=
      setIntegral_mono_set (hEi S) (Eventually.of_forall fun t => hE0 t)
        (Eventually.of_forall (Iic_subset_Iic.mpr hr))
    have h3 : 0 ≤ ∫ t in Iic r, E t := setIntegral_nonneg measurableSet_Iic fun t _ => hE0 t
    calc |c| * |∫ t in Iic r, E t * (v t * w t)| ≤ |c| * ((∫ t in Iic r, E t) * |v r * w r|) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ |c| * (M * |v r * w r|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)) (abs_nonneg _)
      _ = |c| * M * |v r * w r| := by ring
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun r => Real.log (ρ r))
    (fun r _ => (hf r).hasDerivWithinAt) (fun r hr => by
      rw [Real.norm_eq_abs]; exact hbound r hr.2.le) S ⟨htS, le_refl S⟩
  rw [Real.norm_eq_abs] at hmv
  rw [Real.log_div (hρne t) (hρne S), abs_sub_comm]
  exact hmv

end Wronskian

end ArithCoh.Jorgenson.Gluing.CapRobinDeriv
