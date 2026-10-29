module

public import RequestProject.Jorgenson.Degeneration.PlumbingCuspRadialArea
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! # Native cusp area in genuine complex polar coordinates -/

@[expose] public noncomputable section
open Set Topology Filter MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Plumbing

/-- The actual native cusp measure has the ordinary radial density after polar substitution. -/
theorem cuspChartArea_mass_polar :
    cuspChartArea cuspDensity univ =
      ∫⁻ p : ℝ × ℝ in polarCoord.target,
        if p.1 ≤ (1 / 2 : ℝ) then ENNReal.ofReal (cuspRadialAreaDensity p.1) else 0 := by
  have hm : MeasurableSet cuspHalfDisk :=
    isClosed_singleton.measurableSet.compl.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  rw [cuspChartArea, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← lintegral_indicator hm]
  rw [← Complex.lintegral_comp_polarCoord_symm]
  apply setLIntegral_congr_fun polarCoord.open_target.measurableSet
  intro p hp
  have hr : 0 < p.1 := hp.1
  have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
    rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
  have hz : Complex.polarCoord.symm p ≠ 0 := norm_pos_iff.mp (hn ▸ hr)
  by_cases hb : p.1 ≤ (1 / 2 : ℝ)
  · have hmz : Complex.polarCoord.symm p ∈ cuspHalfDisk := ⟨hz, hn ▸ hb⟩
    simp only [indicator_of_mem hmz, if_pos hb, smul_eq_mul]
    rw [← ENNReal.ofReal_mul hr.le]
    congr 1
    unfold cuspDensity cuspRadialAreaDensity
    rw [hn]
    field_simp
  · have hmz : Complex.polarCoord.symm p ∉ cuspHalfDisk := by
      intro h
      exact hb (hn ▸ h.2)
    simp only [indicator_of_notMem hmz, if_neg hb, smul_zero]

/-- Tonelli identifies the native cusp mass with the exact radial integral and angular period. -/
theorem cuspChartArea_mass_radial :
    cuspChartArea cuspDensity univ =
      (∫⁻ r in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (cuspRadialAreaDensity r)) *
        ENNReal.ofReal (2 * Real.pi) := by
  have hm : Measurable (fun p : ℝ × ℝ =>
      if p.1 ≤ (1 / 2 : ℝ) then ENNReal.ofReal (cuspRadialAreaDensity p.1) else 0) := by
    apply Measurable.ite (isClosed_le continuous_fst continuous_const).measurableSet
    · unfold cuspRadialAreaDensity
      fun_prop
    · exact measurable_const
  rw [cuspChartArea_mass_polar, polarCoord_target, Measure.volume_eq_prod,
    setLIntegral_prod _ hm.aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  rw [Real.volume_Ioo]
  have he : Real.pi - -Real.pi = 2 * Real.pi := by ring
  rw [he, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  congr 1
  rw [restrict_Ioo_eq_restrict_Ioc]
  change (∫⁻ r, (Iic (1 / 2 : ℝ)).indicator
    (fun r => ENNReal.ofReal (cuspRadialAreaDensity r)) r ∂volume.restrict (Ioi 0)) = _
  rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  have hs : Iic (1 / 2 : ℝ) ∩ Ioi 0 = Ioc 0 (1 / 2) := by
    ext r
    simp only [mem_inter_iff, mem_Iic, mem_Ioi, mem_Ioc]
    tauto
  rw [hs]

/-- Exact finite native complex-coordinate area of the hyperbolic cusp half-disk. -/
theorem cuspChartArea_mass :
    cuspChartArea cuspDensity univ = ENNReal.ofReal (2 * Real.pi / Real.log 2) := by
  have hh : Real.exp (-Real.log 2) = (1 / 2 : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [cuspChartArea_mass_radial, ← hh, cuspRadialArea_lintegral log_two_pos,
    ← ENNReal.ofReal_mul (one_div_nonneg.mpr log_two_pos.le)]
  congr 1
  ring

/-- The original grafted limiting chart has the explicit finite native cusp area bound. -/
theorem graftedCuspChartArea_mass_le (A : ℂ → ℝ)
    (hA : ∀ z ∈ graftTransitionAnnulus, A z ≤ cuspDensity z) :
    cuspChartArea (graftedCuspDensity A) univ ≤
      ENNReal.ofReal (2 * Real.pi / Real.log 2) := by
  rw [← cuspChartArea_mass]
  exact (graftedCuspChartArea_le A hA) univ

open scoped ContDiff
open ArithCoh.Jorgenson.Degeneration.Conformal

/-- Both native limiting branch areas of the SAME constructed original metric are explicitly finite. -/
theorem cuspAdaptedBackground_native_area_bounds
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold complexModel ∞ X] (B : BaseCharts X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) :
    cuspChartArea (graftedCuspDensity
      ((cuspAdaptedBackground B hfirst hsecond A).weight ⟨B.first, hfirst⟩)) univ ≤
        ENNReal.ofReal (2 * Real.pi / Real.log 2) ∧
    cuspChartArea (graftedCuspDensity
      ((cuspAdaptedBackground B hfirst hsecond A).weight ⟨B.second, hsecond⟩)) univ ≤
        ENNReal.ofReal (2 * Real.pi / Real.log 2) := by
  exact ⟨graftedCuspChartArea_mass_le _ (cuspAdaptedBackground_first_bound B hfirst hsecond A),
    graftedCuspChartArea_mass_le _ (cuspAdaptedBackground_second_bound B hfirst hsecond A)⟩

end ArithCoh.Jorgenson.Degeneration.Plumbing
