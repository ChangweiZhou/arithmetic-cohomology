module
public import RequestProject.Jorgenson.Degeneration.PlumbingCuspPolarArea

/-! # Exact native cusp-neighborhood area for the actual varying cutoff radius -/
@[expose] public noncomputable section
open Set Topology Filter MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Plumbing

/-- The actual native cusp measure has the ordinary radial density after polar substitution. -/
theorem cuspRadiusArea_polar (r : ℝ) :
    (∫⁻ z in {z : ℂ | z ≠ 0 ∧ ‖z‖ < r}, ENNReal.ofReal (cuspDensity z)) =
      ∫⁻ p : ℝ × ℝ in polarCoord.target,
        if p.1 < r then ENNReal.ofReal (cuspRadialAreaDensity p.1) else 0 := by
  have hm : MeasurableSet {z : ℂ | z ≠ 0 ∧ ‖z‖ < r} :=
    isClosed_singleton.measurableSet.compl.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  rw [← lintegral_indicator hm]
  rw [← Complex.lintegral_comp_polarCoord_symm]
  apply setLIntegral_congr_fun polarCoord.open_target.measurableSet
  intro p hp
  have hr : 0 < p.1 := hp.1
  have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
    rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
  have hz : Complex.polarCoord.symm p ≠ 0 := norm_pos_iff.mp (hn ▸ hr)
  by_cases hb : p.1 < r
  · have hmz : Complex.polarCoord.symm p ∈ {z : ℂ | z ≠ 0 ∧ ‖z‖ < r} := ⟨hz, hn ▸ hb⟩
    simp only [indicator_of_mem hmz, if_pos hb, smul_eq_mul]
    rw [← ENNReal.ofReal_mul hr.le]
    congr 1
    unfold cuspDensity cuspRadialAreaDensity
    rw [hn]
    field_simp
  · have hmz : Complex.polarCoord.symm p ∉ {z : ℂ | z ≠ 0 ∧ ‖z‖ < r} := by
      intro h
      exact hb (hn ▸ h.2)
    simp only [indicator_of_notMem hmz, if_neg hb, smul_zero]

/-- Tonelli identifies the native cusp mass with the exact radial integral and angular period. -/
theorem cuspRadiusArea_radial (r : ℝ) :
    (∫⁻ z in {z : ℂ | z ≠ 0 ∧ ‖z‖ < r}, ENNReal.ofReal (cuspDensity z)) =
      (∫⁻ r in Ioo (0 : ℝ) r, ENNReal.ofReal (cuspRadialAreaDensity r)) *
        ENNReal.ofReal (2 * Real.pi) := by
  have hm : Measurable (fun p : ℝ × ℝ =>
      if p.1 < r then ENNReal.ofReal (cuspRadialAreaDensity p.1) else 0) := by
    apply Measurable.ite (isOpen_lt continuous_fst continuous_const).measurableSet
    · unfold cuspRadialAreaDensity
      fun_prop
    · exact measurable_const
  rw [cuspRadiusArea_polar, polarCoord_target, Measure.volume_eq_prod,
    setLIntegral_prod _ hm.aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  rw [Real.volume_Ioo]
  have he : Real.pi - -Real.pi = 2 * Real.pi := by ring
  rw [he, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  congr 1
  change (∫⁻ u, (Iio r).indicator
    (fun v => ENNReal.ofReal (cuspRadialAreaDensity v)) u ∂volume.restrict (Ioi 0)) = _
  rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have hs : Iio r ∩ Ioi 0 = Ioo 0 r := by
    ext r
    simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_Ioo]
    tauto
  rw [hs]

theorem cuspRadiusArea_exp {T : ℝ} (hT : 0 < T) :
    (∫⁻ z in {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-T)},
      ENNReal.ofReal (cuspDensity z)) = ENNReal.ofReal (2 * Real.pi / T) := by
  rw [cuspRadiusArea_radial, cuspRadialArea_lintegral hT,
    ← ENNReal.ofReal_mul (one_div_nonneg.mpr hT.le)]
  congr 1
  ring

end ArithCoh.Jorgenson.Degeneration.Plumbing
