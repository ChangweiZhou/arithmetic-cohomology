module

public import RequestProject.Lattice.Gaussian

/-!
# Termwise differentiation of theta (T.01) and the effective dimension profile (D.10–D.13, D.15)
-/

@[expose] public section

noncomputable section

open Module Submodule Real MeasureTheory Filter Topology Set

namespace ArithCoh

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The second moment `∑_{v∈Λ} ‖v‖² e^{-π t ‖v‖²}`. -/
def thetaMoment (Λ : Submodule ℤ V) (t : ℝ) : ℝ :=
  ∑' v : Λ, ‖(v : V)‖ ^ 2 * Real.exp (-π * t * ‖(v : V)‖ ^ 2)

/-- **D.10.** The effective dimension
`d_Λ(t) = 2πt (∑_{v∈Λ} ‖v‖² e^{-πt‖v‖²}) / Θ_Λ(t)`. -/
def effDim (Λ : Submodule ℤ V) (t : ℝ) : ℝ :=
  2 * π * t * thetaMoment Λ t / theta Λ t

variable (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

lemma summable_moment {a : ℝ} (ha : 0 < a) :
    Summable fun v : Λ => ‖(v : V)‖ ^ 2 * Real.exp (-π * a * ‖(v : V)‖ ^ 2) := by
  simpa using summable_gaussian_moment' Λ ha 1

lemma thetaMoment_nonneg (t : ℝ) : 0 ≤ thetaMoment Λ t :=
  tsum_nonneg fun _ => by positivity

/-- Nonzero lattice vectors have norm bounded below by a positive constant. -/
lemma exists_pos_le_norm : ∃ ℓ > 0, ∀ v : Λ, v ≠ 0 → ℓ ≤ ‖(v : V)‖ := by
  classical
  set S := (finite_norm_lt Λ 1).toFinset.filter (fun v => v ≠ 0)
  by_cases hS : S.Nonempty
  · obtain ⟨v₀, hv₀, hmin⟩ := S.exists_min_image (fun v : Λ => ‖(v : V)‖) hS
    have hv₀' := (Finset.mem_filter.mp hv₀).2
    refine ⟨min 1 ‖(v₀ : V)‖, lt_min one_pos (norm_pos_iff.mpr ?_), fun v hv => ?_⟩
    · exact fun h => hv₀' (Subtype.ext h)
    by_cases h1 : ‖(v : V)‖ < 1
    · exact (min_le_right _ _).trans (hmin v (Finset.mem_filter.mpr
        ⟨(finite_norm_lt Λ 1).mem_toFinset.mpr h1, hv⟩))
    · exact (min_le_left _ _).trans (not_lt.mp h1)
  · refine ⟨1, one_pos, fun v hv => ?_⟩
    by_contra h
    exact hS ⟨v, Finset.mem_filter.mpr ⟨(finite_norm_lt Λ 1).mem_toFinset.mpr (not_le.mp h), hv⟩⟩

/-- `Θ_Λ(t) - 1 ≤ e^{-π(t-1)ℓ²} (Θ_Λ(1) - 1)` for `t ≥ 1`. -/
lemma theta_sub_one_le {ℓ : ℝ} (hℓ : ∀ v : Λ, v ≠ 0 → ℓ ≤ ‖(v : V)‖) (hℓ0 : 0 ≤ ℓ)
    {t : ℝ} (ht : 1 ≤ t) :
    theta Λ t - 1 ≤ Real.exp (-π * (t - 1) * ℓ ^ 2) * (theta Λ 1 - 1) := by
  classical
  have hs1 := summable_gaussian Λ one_pos
  have hst := summable_gaussian Λ (lt_of_lt_of_le one_pos ht)
  unfold theta
  rw [hst.tsum_eq_add_tsum_ite 0, hs1.tsum_eq_add_tsum_ite 0]
  simp only [ZeroMemClass.coe_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, Real.exp_zero, add_sub_cancel_left]
  rw [← tsum_mul_left]
  have hs1' : Summable fun v : Λ => if v = 0 then (0 : ℝ) else Real.exp (-π * 1 * ‖(v : V)‖ ^ 2) :=
    hs1.of_nonneg_of_le (fun v => by split_ifs <;> positivity)
      (fun v => by split_ifs <;> simp [Real.exp_pos, le_of_lt])
  have hst' : Summable fun v : Λ => if v = 0 then (0 : ℝ) else Real.exp (-π * t * ‖(v : V)‖ ^ 2) :=
    hst.of_nonneg_of_le (fun v => by split_ifs <;> positivity)
      (fun v => by split_ifs <;> simp [Real.exp_pos, le_of_lt])
  refine hst'.tsum_le_tsum (fun v => ?_) (hs1'.mul_left _)
  split_ifs with hv
  · simp
  · rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have := hℓ v hv
    have h2 : ℓ ^ 2 ≤ ‖(v : V)‖ ^ 2 := pow_le_pow_left₀ hℓ0 this 2
    have : 0 ≤ t - 1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg Real.pi_pos.le this)]

/-- `Θ_Λ(t) → 1` as `t → ∞`. -/
theorem tendsto_theta_atTop : Tendsto (theta Λ) atTop (𝓝 1) := by
  obtain ⟨ℓ, hℓ0, hℓ⟩ := exists_pos_le_norm Λ
  have hlim : Tendsto (fun t => 1 + Real.exp (-π * (t - 1) * ℓ ^ 2) * (theta Λ 1 - 1)) atTop
      (𝓝 (1 + 0 * (theta Λ 1 - 1))) := by
    refine tendsto_const_nhds.add (Tendsto.mul_const _ ?_)
    apply Real.tendsto_exp_atBot.comp
    have hc : 0 < π * ℓ ^ 2 := by positivity
    have : (fun t : ℝ => -π * (t - 1) * ℓ ^ 2) = fun t => -(π * ℓ ^ 2) * t + π * ℓ ^ 2 := by
      ext t; ring
    rw [this]
    exact tendsto_atBot_add_const_right _ _
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
  rw [zero_mul, add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with t ht
    exact one_le_theta Λ (lt_of_lt_of_le one_pos ht)
  · filter_upwards [eventually_ge_atTop 1] with t ht
    linarith [theta_sub_one_le Λ hℓ hℓ0.le ht]

/-- **T.01 (termwise differentiation).** For `t > 0`,
`Θ_Λ'(t) = -π ∑_{v∈Λ} ‖v‖² e^{-πt‖v‖²}`. -/
theorem hasDerivAt_theta {t : ℝ} (ht : 0 < t) :
    HasDerivAt (theta Λ) (-π * thetaMoment Λ t) t := by
  have hu := (summable_moment Λ (half_pos ht)).mul_left π
  have key := hasDerivAt_tsum_of_isPreconnected (g := fun (v : Λ) (s : ℝ) =>
      Real.exp (-π * s * ‖(v : V)‖ ^ 2))
    (g' := fun (v : Λ) (s : ℝ) => -π * (‖(v : V)‖ ^ 2 * Real.exp (-π * s * ‖(v : V)‖ ^ 2)))
    (t := Ioi (t / 2)) (y₀ := t) (y := t) hu isOpen_Ioi isPreconnected_Ioi ?_ ?_
    (by simp; linarith) (summable_gaussian Λ ht) (by simp; linarith)
  · rw [thetaMoment, ← tsum_mul_left]
    exact key
  · intro v s _
    have := ((hasDerivAt_id s).const_mul (-π * ‖(v : V)‖ ^ 2)).exp
    convert this using 1
    · ext s; simp only [id]; ring_nf
    · simp only [id]; ring
  · intro v s hs
    simp only [mem_Ioi] at hs
    rw [norm_mul, norm_neg, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) Real.pi_pos.le
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hs.le (mul_nonneg Real.pi_pos.le (sq_nonneg ‖(v : V)‖))]

lemma continuousOn_thetaMoment : ContinuousOn (thetaMoment Λ) (Ioi 0) := by
  intro t ht
  have ht' : 0 < t := ht
  have hc : ContinuousOn (thetaMoment Λ) (Ioi (t / 2)) := by
    refine continuousOn_tsum (u := fun v : Λ => ‖(v : V)‖ ^ 2 *
      Real.exp (-π * (t / 2) * ‖(v : V)‖ ^ 2)) (fun v => by fun_prop)
      (summable_moment Λ (half_pos ht')) (fun v s hs => ?_)
    simp only [mem_Ioi] at hs
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hs.le (mul_nonneg Real.pi_pos.le (sq_nonneg ‖(v : V)‖))]
  exact (hc t (by simp; linarith)).mono_of_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith)))

/-- **D.10.** `d_Λ(t) = -2t (log Θ_Λ)'(t)`. -/
theorem hasDerivAt_log_theta {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => Real.log (theta Λ s)) (-effDim Λ t / (2 * t)) t := by
  have h := (hasDerivAt_theta Λ ht).log (theta_pos Λ ht).ne'
  convert h using 1
  unfold effDim
  field_simp

lemma effDim_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ effDim Λ t := by
  unfold effDim
  have := thetaMoment_nonneg Λ t
  have := theta_pos Λ ht
  positivity

lemma effDim_eq_log_deriv {t : ℝ} (ht : 0 < t) :
    effDim Λ t = -2 * t * deriv (fun s => Real.log (theta Λ s)) t := by
  rw [(hasDerivAt_log_theta Λ ht).deriv]
  field_simp

section Poisson

variable [MeasurableSpace V] [BorelSpace V]

lemma log_theta_eq {s : ℝ} (hs : 0 < s) :
    Real.log (theta Λ s) = -Real.log (ZLattice.covolume Λ) -
      (finrank ℝ V : ℝ) / 2 * Real.log s + Real.log (theta (dualLattice Λ) s⁻¹) := by
  rw [theta_poisson Λ hs, Real.log_mul (by have := covolume_pos' Λ; positivity)
    (theta_pos _ (inv_pos.mpr hs)).ne', Real.log_mul (by positivity)
    (inv_pos.mpr (covolume_pos' Λ)).ne', Real.log_rpow hs, Real.log_inv]
  ring

/-- **D.11 (Poisson for the profile).** `d_Λ(t) + d_{Λ^#}(t⁻¹) = r`. -/
theorem effDim_add_effDim_dual {t : ℝ} (ht : 0 < t) :
    effDim Λ t + effDim (dualLattice Λ) t⁻¹ = finrank ℝ V := by
  set r : ℝ := (finrank ℝ V : ℝ)
  have hF := hasDerivAt_log_theta Λ ht
  have hti : 0 < t⁻¹ := inv_pos.mpr ht
  have hD := (hasDerivAt_log_theta (dualLattice Λ) hti).comp t (hasDerivAt_inv ht.ne')
  have hG := ((hasDerivAt_const t (-Real.log (ZLattice.covolume Λ))).sub
    ((Real.hasDerivAt_log ht.ne').const_mul (r / 2))).add hD
  have heq : (fun s => Real.log (theta Λ s)) =ᶠ[𝓝 t] fun s => -Real.log (ZLattice.covolume Λ) -
      r / 2 * Real.log s + Real.log (theta (dualLattice Λ) s⁻¹) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact log_theta_eq Λ hs
  have huniq := hF.unique (hG.congr_of_eventuallyEq heq)
  simp only [Function.comp_def] at huniq
  field_simp at huniq
  rw [one_div] at huniq
  linarith

/-- **D.11 (bounds).** `0 ≤ d_Λ(t) ≤ r`. -/
theorem effDim_le_rank {t : ℝ} (ht : 0 < t) : effDim Λ t ≤ finrank ℝ V := by
  have := effDim_add_effDim_dual Λ ht
  have := effDim_nonneg (dualLattice Λ) (inv_pos.mpr ht)
  linarith

end Poisson

/-- `M_Λ(t) ≤ e^{-π(t-1)ℓ²} M_Λ(1)` for `t ≥ 1`. -/
lemma thetaMoment_le {ℓ : ℝ} (hℓ : ∀ v : Λ, v ≠ 0 → ℓ ≤ ‖(v : V)‖) (hℓ0 : 0 ≤ ℓ)
    {t : ℝ} (ht : 1 ≤ t) :
    thetaMoment Λ t ≤ Real.exp (-π * (t - 1) * ℓ ^ 2) * thetaMoment Λ 1 := by
  classical
  unfold thetaMoment
  rw [← tsum_mul_left]
  refine (summable_moment Λ (lt_of_lt_of_le one_pos ht)).tsum_le_tsum (fun v => ?_)
    ((summable_moment Λ one_pos).mul_left _)
  by_cases hv : v = 0
  · subst hv; simp
  · rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    have h2 : ℓ ^ 2 ≤ ‖(v : V)‖ ^ 2 := pow_le_pow_left₀ hℓ0 (hℓ v hv) 2
    have : 0 ≤ t - 1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg Real.pi_pos.le this)]

/-- **D.11 (limit at infinity).** `d_Λ(t) → 0` as `t → ∞`. -/
theorem tendsto_effDim_atTop : Tendsto (effDim Λ) atTop (𝓝 0) := by
  obtain ⟨ℓ, hℓ0, hℓ⟩ := exists_pos_le_norm Λ
  set c := π * ℓ ^ 2 with hc_def
  have hc : 0 < c := by positivity
  set M := thetaMoment Λ 1
  -- upper bound `2π e^{c} M c⁻¹ (c t) e^{-(c t)}`
  have hlim : Tendsto (fun t : ℝ => 2 * π * Real.exp c * M * c⁻¹ * ((c * t) * Real.exp (-(c * t))))
      atTop (𝓝 (2 * π * Real.exp c * M * c⁻¹ * 0)) := by
    refine Tendsto.const_mul _ ?_
    have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hc)
    simpa [Function.comp_def] using this
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact effDim_nonneg Λ ht
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
    have hθ := one_le_theta Λ ht0
    have hM := thetaMoment_le Λ hℓ hℓ0.le ht
    have hM0 := thetaMoment_nonneg Λ t
    unfold effDim
    rw [div_le_iff₀ (by linarith)]
    have hexp : Real.exp (-π * (t - 1) * ℓ ^ 2) = Real.exp c * Real.exp (-(c * t)) := by
      rw [← Real.exp_add]; congr 1; rw [hc_def]; ring
    rw [hexp] at hM
    have hMpos : 0 ≤ M := thetaMoment_nonneg Λ 1
    have key : 2 * π * t * thetaMoment Λ t ≤
        2 * π * Real.exp c * M * c⁻¹ * (c * t * Real.exp (-(c * t))) := by
      have e1 : 2 * π * Real.exp c * M * c⁻¹ * (c * t * Real.exp (-(c * t))) =
          2 * π * t * (Real.exp c * Real.exp (-(c * t)) * M) := by
        field_simp
      rw [e1]
      exact mul_le_mul_of_nonneg_left hM (by positivity)
    calc 2 * π * t * thetaMoment Λ t ≤ _ := key
      _ ≤ 2 * π * Real.exp c * M * c⁻¹ * (c * t * Real.exp (-(c * t))) * theta Λ t := by
        refine le_mul_of_one_le_right ?_ hθ
        positivity

/-- **D.11 (limit at zero).** `d_Λ(t) → r` as `t → 0⁺`. -/
theorem tendsto_effDim_nhdsGT [MeasurableSpace V] [BorelSpace V] :
    Tendsto (effDim Λ) (𝓝[>] 0) (𝓝 (finrank ℝ V : ℝ)) := by
  have h := (tendsto_effDim_atTop (dualLattice Λ)).comp tendsto_inv_nhdsGT_zero
  have h2 : Tendsto (fun t => (finrank ℝ V : ℝ) - effDim (dualLattice Λ) t⁻¹) (𝓝[>] 0)
      (𝓝 ((finrank ℝ V : ℝ) - 0)) := tendsto_const_nhds.sub h
  rw [sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have := effDim_add_effDim_dual Λ (t := t) ht
  linarith

lemma tendsto_log_theta_atTop : Tendsto (fun t => Real.log (theta Λ t)) atTop (𝓝 0) := by
  have := (Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_theta_atTop Λ)
  simpa [Function.comp_def] using this

/-- Integral representation of `h⁰_θ` (first part of D.12). -/
theorem integrableOn_effDim_div_and_h0_eq :
    IntegrableOn (fun t => effDim Λ t / t) (Ioi 1) ∧
      h0 Λ = (1 / 2) * ∫ t in Ioi 1, effDim Λ t / t := by
  set g : ℝ → ℝ := fun t => -Real.log (theta Λ t)
  have hderiv : ∀ x ∈ Ioi (1 : ℝ), HasDerivAt g (effDim Λ x / (2 * x)) x := by
    intro x hx
    have hx0 : (0 : ℝ) < x := lt_trans one_pos hx
    have := (hasDerivAt_log_theta Λ hx0).neg
    convert this using 1
    ring
  have hcont : ContinuousWithinAt g (Ici 1) 1 :=
    ((hasDerivAt_log_theta Λ one_pos).neg.continuousAt).continuousWithinAt
  have hnonneg : ∀ x ∈ Ioi (1 : ℝ), 0 ≤ effDim Λ x / (2 * x) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := lt_trans one_pos hx
    have := effDim_nonneg Λ hx0
    positivity
  have hlim : Tendsto g atTop (𝓝 0) := by
    simpa using (tendsto_log_theta_atTop Λ).neg
  have hint := integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnonneg hlim
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnonneg hlim
  have hint' : IntegrableOn (fun t => effDim Λ t / t) (Ioi 1) := by
    have : IntegrableOn (fun x => 2 * (effDim Λ x / (2 * x))) (Ioi 1) := hint.const_mul 2
    refine IntegrableOn.congr_fun this (fun x hx => ?_) measurableSet_Ioi
    have hx0 : (0 : ℝ) < x := lt_trans one_pos hx
    field_simp
  refine ⟨hint', ?_⟩
  have h2 : ∫ t in Ioi 1, effDim Λ t / t = 2 * ∫ t in Ioi 1, effDim Λ t / (2 * t) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx0 : (0 : ℝ) < x := lt_trans one_pos hx
    field_simp
  rw [h2, hval]
  simp [g, h0]

section Poisson

variable [MeasurableSpace V] [BorelSpace V]

/-- **D.12 (the integrated dimension identity).** The improper integrals converge and
`h⁰_θ(Λ) = ½ ∫_1^∞ d_Λ(t) dt/t`, `-log covol(Λ) = ½ ∫_1^∞ (d_Λ(t) - d_{Λ^#}(t)) dt/t`. -/
theorem integrated_dimension_identity :
    IntegrableOn (fun t => effDim Λ t / t) (Ioi 1) ∧
      IntegrableOn (fun t => effDim (dualLattice Λ) t / t) (Ioi 1) ∧
      h0 Λ = (1 / 2) * ∫ t in Ioi 1, effDim Λ t / t ∧
      -Real.log (ZLattice.covolume Λ) =
        (1 / 2) * ∫ t in Ioi 1, (effDim Λ t - effDim (dualLattice Λ) t) / t := by
  obtain ⟨hi1, he1⟩ := integrableOn_effDim_div_and_h0_eq Λ
  obtain ⟨hi2, he2⟩ := integrableOn_effDim_div_and_h0_eq (dualLattice Λ)
  refine ⟨hi1, hi2, he1, ?_⟩
  have hsub : ∫ t in Ioi 1, (effDim Λ t - effDim (dualLattice Λ) t) / t =
      (∫ t in Ioi 1, effDim Λ t / t) - ∫ t in Ioi 1, effDim (dualLattice Λ) t / t := by
    rw [← integral_sub hi1 hi2]
    congr 1; ext t; ring
  rw [hsub, ← (lattice_riemann_roch Λ).1, h1, he1, he2]
  ring

end Poisson

/-- **D.13 (a sufficient profile-comparison theorem).** If `d_{Λ₁}(t) ≤ d_{Λ₂}(t) + b(t)` for
`t ≥ 1`, with `b(t)/t` integrable on `(1, ∞)`, then
`h⁰_θ(Λ₁) ≤ h⁰_θ(Λ₂) + ½ ∫_1^∞ b(t) dt/t`. -/
theorem h0_le_of_effDim_le {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (Λ₂ : Submodule ℤ W) [DiscreteTopology Λ₂] [IsZLattice ℝ Λ₂]
    (b : ℝ → ℝ) (hb : IntegrableOn (fun t => b t / t) (Ioi 1))
    (hle : ∀ t, 1 ≤ t → effDim Λ t ≤ effDim Λ₂ t + b t) :
    h0 Λ ≤ h0 Λ₂ + (1 / 2) * ∫ t in Ioi 1, b t / t := by
  obtain ⟨hi1, he1⟩ := integrableOn_effDim_div_and_h0_eq Λ
  obtain ⟨hi2, he2⟩ := integrableOn_effDim_div_and_h0_eq Λ₂
  have hmono : ∫ t in Ioi 1, effDim Λ t / t ≤ ∫ t in Ioi 1, (effDim Λ₂ t / t + b t / t) := by
    refine setIntegral_mono_on hi1 (hi2.add hb) measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    rw [← add_div]
    exact div_le_div_of_nonneg_right (hle t (le_of_lt ht)) ht0.le
  rw [integral_add hi2 hb] at hmono
  rw [he1, he2]
  linarith

/-- **D.14 (renormalized positivity obstruction), first part.** When `a₁ < a₂`, the model
functions `fⱼ(t) = aⱼ log(1/t) + bⱼ` satisfy `f₁ ≤ f₂` eventually as `t → 0⁺`, whatever the
constants `b₁, b₂` are; so an eventual inequality does not constrain `b₁ - b₂`. -/
theorem renormalized_no_constraint {a₁ a₂ : ℝ} (ha : a₁ < a₂) (b₁ b₂ : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), a₁ * Real.log (1 / t) + b₁ ≤ a₂ * Real.log (1 / t) + b₂ := by
  have hlog : Tendsto (fun t : ℝ => Real.log (1 / t)) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  filter_upwards [hlog.eventually_ge_atTop ((b₁ - b₂) / (a₂ - a₁))] with t ht
  have hpos : 0 < a₂ - a₁ := by linarith
  rw [div_le_iff₀ hpos] at ht
  nlinarith

/-- **D.14, second part.** With equal leading coefficients, `f₁ ≤ f₂ + C + o(1)` and
`fⱼ(t) = a log(1/t) + bⱼ + o(1)` imply `b₁ ≤ b₂ + C`. -/
theorem renormalized_matched {f₁ f₂ g : ℝ → ℝ} {a b₁ b₂ C : ℝ}
    (h₁ : Tendsto (fun t => f₁ t - a * Real.log (1 / t) - b₁) (𝓝[>] 0) (𝓝 0))
    (h₂ : Tendsto (fun t => f₂ t - a * Real.log (1 / t) - b₂) (𝓝[>] 0) (𝓝 0))
    (hg : Tendsto g (𝓝[>] 0) (𝓝 0))
    (hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), f₁ t ≤ f₂ t + C + g t) : b₁ ≤ b₂ + C := by
  have hlim : Tendsto (fun t => (f₂ t - a * Real.log (1 / t) - b₂) + g t -
      (f₁ t - a * Real.log (1 / t) - b₁)) (𝓝[>] 0) (𝓝 (0 + 0 - 0)) :=
    (h₂.add hg).sub h₁
  simp only [add_zero, sub_zero] at hlim
  have : ∀ᶠ t in 𝓝[>] (0 : ℝ), b₁ - b₂ - C ≤ (f₂ t - a * Real.log (1 / t) - b₂) + g t -
      (f₁ t - a * Real.log (1 / t) - b₁) := by
    filter_upwards [hle] with t ht
    linarith
  have := ge_of_tendsto hlim this
  linarith

section Poisson

variable [MeasurableSpace V] [BorelSpace V]

omit [MeasurableSpace V] [BorelSpace V] in
lemma tendsto_log_theta_dual_inv :
    Tendsto (fun t => Real.log (theta (dualLattice Λ) t⁻¹)) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_log_theta_atTop (dualLattice Λ)).comp tendsto_inv_nhdsGT_zero

/-- **D.15 (matched-rank theta comparison).** If two lattices have the same rank and
`log Θ_{Λ₁}(t) ≤ log Θ_{Λ₂}(t) + C + o(1)` as `t → 0⁺`, then
`-log covol(Λ₁) ≤ -log covol(Λ₂) + C`. -/
theorem matched_rank_comparison {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (Λ₂ : Submodule ℤ W) [DiscreteTopology Λ₂] [IsZLattice ℝ Λ₂]
    (hrank : finrank ℝ V = finrank ℝ W) {C : ℝ} {g : ℝ → ℝ} (hg : Tendsto g (𝓝[>] 0) (𝓝 0))
    (hle : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Real.log (theta Λ t) ≤ Real.log (theta Λ₂ t) + C + g t) :
    -Real.log (ZLattice.covolume Λ) ≤ -Real.log (ZLattice.covolume Λ₂) + C := by
  refine renormalized_matched (a := (finrank ℝ V : ℝ) / 2) (h₁ := ?_) (h₂ := ?_) hg hle
  · refine (tendsto_log_theta_dual_inv Λ).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [log_theta_eq Λ ht, one_div, Real.log_inv]
    ring
  · refine (tendsto_log_theta_dual_inv Λ₂).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [log_theta_eq Λ₂ ht, one_div, Real.log_inv, hrank]
    ring

end Poisson

section Structure

/-- The lattice `aΛ` obtained by scaling all lengths by `a`. -/
def scaleLattice (a : ℝ) (Λ : Submodule ℤ V) : Submodule ℤ V :=
  Λ.map ((a • LinearMap.id : V →ₗ[ℝ] V).restrictScalars ℤ)

omit [FiniteDimensional ℝ V] in
lemma tsum_scaleLattice {a : ℝ} (ha : a ≠ 0) (Λ : Submodule ℤ V) (F : ℝ → ℝ) :
    ∑' w : scaleLattice a Λ, F ‖(w : V)‖ = ∑' v : Λ, F (|a| * ‖(v : V)‖) := by
  have hinj : Function.Injective ((a • LinearMap.id : V →ₗ[ℝ] V).restrictScalars ℤ) := by
    intro x y h
    simpa [ha] using h
  let e := Submodule.equivMapOfInjective _ hinj Λ
  unfold scaleLattice
  rw [← e.toEquiv.tsum_eq]
  refine tsum_congr fun v => ?_
  simp [e, scaleLattice, norm_smul, Real.norm_eq_abs]

omit [FiniteDimensional ℝ V] in
lemma theta_scaleLattice {a : ℝ} (ha : a ≠ 0) (Λ : Submodule ℤ V) (t : ℝ) :
    theta (scaleLattice a Λ) t = theta Λ (a ^ 2 * t) := by
  unfold theta
  rw [tsum_scaleLattice ha Λ (fun r => Real.exp (-π * t * r ^ 2))]
  refine tsum_congr fun v => ?_
  rw [mul_pow, sq_abs]; ring_nf

omit [FiniteDimensional ℝ V] in
lemma thetaMoment_scaleLattice {a : ℝ} (ha : a ≠ 0) (Λ : Submodule ℤ V) (t : ℝ) :
    thetaMoment (scaleLattice a Λ) t = a ^ 2 * thetaMoment Λ (a ^ 2 * t) := by
  unfold thetaMoment
  rw [tsum_scaleLattice ha Λ (fun r => r ^ 2 * Real.exp (-π * t * r ^ 2)), ← tsum_mul_left]
  refine tsum_congr fun v => ?_
  rw [mul_pow, sq_abs]; ring_nf

omit [FiniteDimensional ℝ V] in
/-- **D.11 (scaling).** `d_{aΛ}(t) = d_Λ(a²t)`. -/
theorem effDim_scaleLattice {a : ℝ} (ha : a ≠ 0) (Λ : Submodule ℤ V) (t : ℝ) :
    effDim (scaleLattice a Λ) t = effDim Λ (a ^ 2 * t) := by
  unfold effDim
  rw [theta_scaleLattice ha, thetaMoment_scaleLattice ha]
  ring

/-- **D.11 (additivity for orthogonal direct sums).** If `Λ = Λ₁ ⊕ Λ₂` with `Λ₁ ⊥ Λ₂`, then
`Θ_Λ = Θ_{Λ₁} Θ_{Λ₂}` and `d_Λ = d_{Λ₁} + d_{Λ₂}`. -/
theorem effDim_orthogonal_sum (Λ₁ Λ₂ : Submodule ℤ V) (hΛ : Λ₁ ⊔ Λ₂ = Λ)
    (horth : ∀ x ∈ Λ₁, ∀ y ∈ Λ₂, inner ℝ x y = (0 : ℝ)) {t : ℝ} (ht : 0 < t) :
    theta Λ t = theta Λ₁ t * theta Λ₂ t ∧ effDim Λ t = effDim Λ₁ t + effDim Λ₂ t := by
  -- the bijection `Λ₁ × Λ₂ ≃ Λ`
  have hmem : ∀ p : Λ₁ × Λ₂, (p.1 : V) + p.2 ∈ Λ := fun p =>
    hΛ ▸ Submodule.add_mem_sup p.1.2 p.2.2
  let φ : Λ₁ × Λ₂ → Λ := fun p => ⟨(p.1 : V) + p.2, hmem p⟩
  have hφ : Function.Bijective φ := by
    constructor
    · rintro ⟨x, y⟩ ⟨x', y'⟩ h
      have h' : (x : V) + y = x' + y' := congrArg Subtype.val h
      have hd : (x : V) - x' = y' - y := by rw [sub_eq_sub_iff_add_eq_add, h', add_comm]
      have h1 : (x : V) - x' ∈ Λ₁ := Λ₁.sub_mem x.2 x'.2
      have h2 : (y' : V) - y ∈ Λ₂ := Λ₂.sub_mem y'.2 y.2
      have hz : (x : V) - x' = 0 := by
        have := horth _ h1 _ (hd ▸ h2)
        rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at this
      have hz' : (y' : V) - y = 0 := hd ▸ hz
      simp only [Prod.mk.injEq]
      exact ⟨Subtype.ext (sub_eq_zero.mp hz), Subtype.ext (sub_eq_zero.mp hz').symm⟩
    · rintro ⟨v, hv⟩
      rw [← hΛ, Submodule.mem_sup] at hv
      obtain ⟨x, hx, y, hy, rfl⟩ := hv
      exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
  let e := Equiv.ofBijective φ hφ
  have hnorm : ∀ p : Λ₁ × Λ₂, ‖((e p : Λ) : V)‖ ^ 2 = ‖(p.1 : V)‖ ^ 2 + ‖(p.2 : V)‖ ^ 2 := by
    intro p
    show ‖(p.1 : V) + p.2‖ ^ 2 = _
    rw [norm_add_sq_real, horth _ p.1.2 _ p.2.2]; ring
  -- summability on the pieces
  have hi₁ : Function.Injective (fun x : Λ₁ => (⟨x, hΛ ▸ Submodule.mem_sup_left x.2⟩ : Λ)) :=
    fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h)
  have hi₂ : Function.Injective (fun x : Λ₂ => (⟨x, hΛ ▸ Submodule.mem_sup_right x.2⟩ : Λ)) :=
    fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h)
  have sG₁ := (summable_gaussian Λ ht).comp_injective hi₁
  have sG₂ := (summable_gaussian Λ ht).comp_injective hi₂
  have sM₁ := (summable_moment Λ ht).comp_injective hi₁
  have sM₂ := (summable_moment Λ ht).comp_injective hi₂
  simp only [Function.comp_def] at sG₁ sG₂ sM₁ sM₂
  have nG₁ : Summable fun x : Λ₁ => ‖Real.exp (-π * t * ‖(x : V)‖ ^ 2)‖ := by
    simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using sG₁
  have nG₂ : Summable fun x : Λ₂ => ‖Real.exp (-π * t * ‖(x : V)‖ ^ 2)‖ := by
    simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using sG₂
  have nM₁ : Summable fun x : Λ₁ => ‖‖(x : V)‖ ^ 2 * Real.exp (-π * t * ‖(x : V)‖ ^ 2)‖ := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ _)] using sM₁
  have nM₂ : Summable fun x : Λ₂ => ‖‖(x : V)‖ ^ 2 * Real.exp (-π * t * ‖(x : V)‖ ^ 2)‖ := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ _)] using sM₂
  have hθ₁ : 1 ≤ theta Λ₁ t := by
    have := sG₁.le_tsum 0 (fun _ _ => (Real.exp_pos _).le); simpa [theta] using this
  have hθ₂ : 1 ≤ theta Λ₂ t := by
    have := sG₂.le_tsum 0 (fun _ _ => (Real.exp_pos _).le); simpa [theta] using this
  have hTheta : theta Λ t = theta Λ₁ t * theta Λ₂ t := by
    unfold theta
    rw [tsum_mul_tsum_of_summable_norm nG₁ nG₂, ← e.tsum_eq]
    refine tsum_congr fun p => ?_
    rw [hnorm, ← Real.exp_add]; ring_nf
  have hMom : thetaMoment Λ t = thetaMoment Λ₁ t * theta Λ₂ t + theta Λ₁ t * thetaMoment Λ₂ t := by
    unfold thetaMoment theta
    rw [tsum_mul_tsum_of_summable_norm nM₁ nG₂, tsum_mul_tsum_of_summable_norm nG₁ nM₂,
      ← (summable_mul_of_summable_norm nM₁ nG₂).tsum_add (summable_mul_of_summable_norm nG₁ nM₂),
      ← e.tsum_eq]
    refine tsum_congr fun p => ?_
    rw [hnorm]
    have : -π * t * (‖(p.1 : V)‖ ^ 2 + ‖(p.2 : V)‖ ^ 2) =
      -π * t * ‖(p.1 : V)‖ ^ 2 + -π * t * ‖(p.2 : V)‖ ^ 2 := by ring
    rw [this, Real.exp_add]; ring
  refine ⟨hTheta, ?_⟩
  unfold effDim
  rw [hTheta, hMom]
  field_simp

end Structure

end ArithCoh
