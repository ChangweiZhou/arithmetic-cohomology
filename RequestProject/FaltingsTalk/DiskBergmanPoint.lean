import RequestProject.FaltingsTalk.DiskJacobian

/-! # Faltings talk §3, M4b: the pointwise Bergman inequality on the unit disk

For `F` holomorphic on `𝔻 = {|u| < 1}` and `a ∈ 𝔻`:
  `π (1 − |a|²)² |F(a)|² ≤ ∫_𝔻 |F|² dx dy`       (`bergman_pointwise`).
At `a = 0` this is the sub-mean-value property of `|F|²` (`pi_normSq_le_lintegral_ball`): on each
circle `|u| = s < 1`, the mean of `F²` is `F(0)²`; integrate in polar coordinates. For general
`a`, apply it to `(F ∘ m_a) · m_a'` with the disk automorphism `m_a` (`DiskJacobian`).
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Real
open scoped ENNReal ComplexConjugate

namespace ArithCoh.FaltingsTalk

theorem polarCoord_symm_eq_circleMap (s θ : ℝ) :
    Complex.polarCoord.symm (s, θ) = circleMap 0 s θ := by
  rw [Complex.polarCoord_symm_apply, circleMap, zero_add, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem measurable_polarCoord_symm : Measurable (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
  have : (fun p : ℝ × ℝ => Complex.polarCoord.symm p) =
      fun p => (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) := by
    funext p; exact Complex.polarCoord_symm_apply p
  rw [this]
  fun_prop

/-- Mean value of `F²` on the circle of radius `s`, in the polar parametrization. -/
theorem integral_circle_sq {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1)) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    ∫ θ in Ioo (-π) π, F (Complex.polarCoord.symm (s, θ)) ^ 2 = (2 * π : ℝ) • F 0 ^ 2 := by
  have hcl : DiffContOnCl ℂ (fun u => F u ^ 2) (ball 0 |s|) := by
    apply DifferentiableOn.diffContOnCl
    rw [abs_of_pos hs0, closure_ball 0 hs0.ne']
    exact (hF.pow 2).mono (closedBall_subset_ball hs1)
  have hmean := hcl.circleAverage
  rw [circleAverage_def] at hmean
  have hper := ((periodic_circleMap (0 : ℂ) s).comp (fun u => F u ^ 2))
  have h2 := hper.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at h2
  simp_rw [polarCoord_symm_eq_circleMap]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
  change ∫ θ in -π..π, ((fun u => F u ^ 2) ∘ circleMap 0 s) θ = _
  rw [h2]
  have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
  rw [← hmean, smul_smul, mul_inv_cancel₀ h2pi, one_smul]
  rfl

theorem lintegral_Ioo_ofReal_id : ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal s = ENNReal.ofReal (1 / 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
    norm_num
  · exact (continuous_id.integrableOn_Icc (a := (0 : ℝ)) (b := 1)).mono_set Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hs.1.le

/-- **Sub-mean value at the centre**: `π |F(0)|² ≤ ∫_𝔻 |F|²`. -/
theorem pi_normSq_le_lintegral_ball {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1)) :
    ENNReal.ofReal (π * ‖F 0‖ ^ 2) ≤ ∫⁻ u in ball (0 : ℂ) 1, ENNReal.ofReal (‖F u‖ ^ 2) := by
  classical
  set G : ℂ → ℝ≥0∞ := (ball (0 : ℂ) 1).indicator (fun u => ENNReal.ofReal (‖F u‖ ^ 2))
  have hGm : Measurable G := by
    simp only [G]
    rw [← Set.piecewise_eq_indicator]
    exact ContinuousOn.measurable_piecewise
      (ENNReal.continuous_ofReal.comp_continuousOn (hF.continuousOn.norm.pow 2))
      continuousOn_const measurableSet_ball
  have hmeas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 • G (Complex.polarCoord.symm p)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).smul (hGm.comp measurable_polarCoord_symm)
  rw [← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm,
    polarCoord_target, Measure.volume_eq_prod,
    setLIntegral_prod _ hmeas.aemeasurable]
  have hinner : ∀ s ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal s * ENNReal.ofReal (2 * π * ‖F 0‖ ^ 2) ≤
      ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal s • G (Complex.polarCoord.symm (s, θ)) := by
    intro s hs
    have hG : ∀ θ, G (Complex.polarCoord.symm (s, θ)) =
        ‖F (Complex.polarCoord.symm (s, θ)) ^ 2‖ₑ := by
      intro θ
      have hm : Complex.polarCoord.symm (s, θ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hs.1]; exact hs.2
      simp only [G]
      rw [Set.indicator_of_mem hm, ← ofReal_norm_eq_enorm, norm_pow]
    simp_rw [smul_eq_mul, hG]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    calc ENNReal.ofReal (2 * π * ‖F 0‖ ^ 2)
        = ‖∫ θ in Ioo (-π) π, F (Complex.polarCoord.symm (s, θ)) ^ 2‖ₑ := by
          rw [integral_circle_sq hF hs.1 hs.2, ← ofReal_norm_eq_enorm, norm_smul, norm_pow,
            Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      _ ≤ _ := enorm_integral_le_lintegral_enorm _
  calc ENNReal.ofReal (π * ‖F 0‖ ^ 2)
      = ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal s * ENNReal.ofReal (2 * π * ‖F 0‖ ^ 2) := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_Ioo_ofReal_id,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring
    _ ≤ ∫⁻ s in Ioo (0 : ℝ) 1, ∫⁻ θ in Ioo (-π) π,
          ENNReal.ofReal s • G (Complex.polarCoord.symm (s, θ)) :=
        setLIntegral_mono' measurableSet_Ioo hinner
    _ ≤ _ := lintegral_mono' (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl) le_rfl

/-- **The pointwise Bergman inequality** on the unit disk. -/
theorem bergman_pointwise {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1)) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) :
    ENNReal.ofReal (π * (1 - ‖a‖ ^ 2) ^ 2 * ‖F a‖ ^ 2) ≤
      ∫⁻ u in ball (0 : ℂ) 1, ENNReal.ofReal (‖F u‖ ^ 2) := by
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  set G : ℂ → ℂ := fun v => F (diskMobius a v) * diskMobiusDeriv a v
  have hG : DifferentiableOn ℂ G (ball 0 1) := by
    intro v hv
    have hv' : ‖v‖ < 1 := mem_ball_zero_iff.mp hv
    have hm := diskMobius_hasDerivAt ha' hv'
    have hF' : DifferentiableAt ℂ F (diskMobius a v) :=
      hF.differentiableAt (isOpen_ball.mem_nhds (diskMobius_mem ha hv))
    have hd : DifferentiableAt ℂ (diskMobiusDeriv a) v := by
      have := diskMobius_den_ne_zero ha' hv'
      unfold diskMobiusDeriv
      fun_prop (disch := exact pow_ne_zero 2 this)
    exact ((hF'.comp v hm.differentiableAt).mul hd).differentiableWithinAt
  have h0 := pi_normSq_le_lintegral_ball hG
  have hG0 : ‖G 0‖ ^ 2 = (1 - ‖a‖ ^ 2) ^ 2 * ‖F a‖ ^ 2 := by
    simp only [G, diskMobius_zero, norm_mul, norm_diskMobiusDeriv_zero, mul_pow, sq_abs]
    ring
  rw [hG0, ← mul_assoc] at h0
  refine h0.trans ?_
  have hpt : ∀ v, ENNReal.ofReal (‖G v‖ ^ 2) = ENNReal.ofReal (Complex.normSq (diskMobiusDeriv a v)) *
      ENNReal.ofReal (‖F (diskMobius a v)‖ ^ 2) := by
    intro v
    rw [← ENNReal.ofReal_mul (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq]
    simp only [G, norm_mul, mul_pow]
    ring_nf
  simp_rw [hpt]
  rw [← lintegral_image_holomorphic measurableSet_ball
    (fun v hv => diskMobius_hasDerivAt ha' (mem_ball_zero_iff.mp hv)) (diskMobius_injOn ha') (fun w => ENNReal.ofReal (‖F w‖ ^ 2))]
  refine lintegral_mono' (Measure.restrict_mono ?_ le_rfl) le_rfl
  rintro w ⟨v, hv, rfl⟩
  exact diskMobius_mem ha hv

end ArithCoh.FaltingsTalk
