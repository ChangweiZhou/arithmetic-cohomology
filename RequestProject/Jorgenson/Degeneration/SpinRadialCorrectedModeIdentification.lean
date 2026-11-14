module
public import RequestProject.Jorgenson.Degeneration.SpinRadialCorrectedMildEquation
public import RequestProject.Jorgenson.Degeneration.SpinRadialModeDuhamel
public import RequestProject.Jorgenson.Degeneration.SpinRadialVolterraUniqueness

/-! # The constructed literal Volterra kernel is the original radial spin heat -/
@[expose] public noncomputable section
open MeasureTheory Filter Set
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

theorem radialModeHeat_forcing_integrable (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ) (t : ℝ) (u : RadialL2) :
    IntegrableOn (fun s => radialGaussianEvolution (t - s)
      (radialPotentialMultiplier ℓ (frequency n (1 / 2)) hℓ (radialModeHeat ℓ hℓ n s u))) (Ioo 0 t) := by
  let V := radialPotentialMultiplier ℓ (frequency n (1 / 2)) hℓ
  let M := radialPotentialBound ℓ (frequency n (1 / 2))
  have hc : ContinuousOn (fun s => V (radialModeHeat ℓ hℓ n s u)) (Ioo 0 t) := by
    intro s hs
    exact (V.continuous.continuousAt.comp
      (radialModeHeat_original_heatEquation ℓ hℓ n hs.1 u).continuousAt).continuousWithinAt
  have hm := ArithCoh.Archimedean.positiveStrongAction_shift_aestronglyMeasurable
    radialGaussianEvolution (fun v s hs => radialGaussianEvolution_continuousAt hs v)
    (fun s => V (radialModeHeat ℓ hℓ n s u)) t (hc.aestronglyMeasurable measurableSet_Ioo)
  apply (integrable_const (M * ‖u‖)).mono' hm
  apply ae_restrict_of_forall_mem measurableSet_Ioo
  intro s hs
  calc
    _ ≤ ‖V (radialModeHeat ℓ hℓ n s u)‖ := radialGaussianEvolution_contracts _ _
    _ ≤ M * ‖radialModeHeat ℓ hℓ n s u‖ := (V.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (radialPotentialMultiplier_opNorm_le ℓ (frequency n (1 / 2)) hℓ) (norm_nonneg _))
    _ ≤ _ := mul_le_mul_of_nonneg_left (radialModeHeat_contracts ℓ hℓ n hs.1 u)
      (radialPotentialBound_nonneg _ _)

theorem spinRadialCorrectedEvolution_mode_test (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (hT : t ≤ spinRadialResidualTime ℓ (frequency n (1 / 2))) (f : RadialTest) :
    spinRadialCorrectedEvolution ℓ (frequency n (1 / 2)) hℓ t (testL2 f) = radialModeHeat ℓ hℓ n t (testL2 f) := by
  let k := frequency n (1 / 2)
  let T := spinRadialResidualTime ℓ k
  let C := spinRadialResidualConstant ℓ k
  let u := testL2 f
  let d : ℝ → RadialL2 := fun s => spinRadialCorrectedEvolution ℓ k hℓ s u - radialModeHeat ℓ hℓ n s u
  have hb : ∃ B : ℝ, ∀ s : ℝ, 0 < s → s ≤ T → ‖d s‖ ≤ B := by
    refine ⟨(2 + 4 * C * Real.sqrt T) * ‖u‖, ?_⟩
    intro s hs hsT
    have hQ := spinRadialCorrectedEvolution_norm_bound ℓ k hℓ hs hsT u
    have hH := radialModeHeat_contracts ℓ hℓ n hs u
    have hh := norm_sub_le (spinRadialCorrectedEvolution ℓ k hℓ s u) (radialModeHeat ℓ hℓ n s u)
    change ‖spinRadialCorrectedEvolution ℓ k hℓ s u - radialModeHeat ℓ hℓ n s u‖ ≤ _
    change ‖spinRadialCorrectedEvolution ℓ k hℓ s u‖ ≤ (1 + 4 * C * Real.sqrt T) * ‖u‖ at hQ
    nlinarith
  have heq (r : ℝ) (hr : 0 < r) (hrT : r ≤ T) :
      d r = -(∫ s in (0 : ℝ)..r, radialGaussianEvolution (r - s) (radialPotentialMultiplier ℓ k hℓ (d s))) := by
    have hQ := spinRadialCorrectedEvolution_mild_test ℓ k hℓ hr hrT f
    have hH := radialModeHeat_duhamel ℓ hℓ n hr u
    have hQI := (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.le).mpr
      (spinRadialCorrected_forcing_integrable ℓ k hℓ (t := r) u)
    have hHI := (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.le).mpr
      (radialModeHeat_forcing_integrable ℓ hℓ n r u)
    have hdiff : (∫ s in (0 : ℝ)..r, radialGaussianEvolution (r - s) (radialPotentialMultiplier ℓ k hℓ (d s))) =
        (∫ s in (0 : ℝ)..r, radialGaussianEvolution (r - s)
          (radialPotentialMultiplier ℓ k hℓ (spinRadialCorrectedEvolution ℓ k hℓ s u))) -
        ∫ s in (0 : ℝ)..r, radialGaussianEvolution (r - s)
          (radialPotentialMultiplier ℓ k hℓ (radialModeHeat ℓ hℓ n s u)) := by
      have hh (s : ℝ) : radialGaussianEvolution (r - s) (radialPotentialMultiplier ℓ k hℓ (d s)) =
          radialGaussianEvolution (r - s) (radialPotentialMultiplier ℓ k hℓ (spinRadialCorrectedEvolution ℓ k hℓ s u)) -
          radialGaussianEvolution (r - s) (radialPotentialMultiplier ℓ k hℓ (radialModeHeat ℓ hℓ n s u)) := by
        dsimp only [d]
        rw [map_sub, map_sub]
      simp_rw [hh]
      exact intervalIntegral.integral_sub hQI hHI
    rw [hdiff]
    change spinRadialCorrectedEvolution ℓ k hℓ r u - radialModeHeat ℓ hℓ n r u = _
    rw [hQ, hH]
    abel
  exact sub_eq_zero.mp (spinRadialVolterra_zero ℓ k hℓ d hb heq t ht hT)

/-- No heat-equation or kernel identification premise: the literal corrected
operator is identified with the SAME original spin heat on every L² input. -/
theorem spinRadialCorrectedOperator_eq_modeHeat (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (hT : t ≤ spinRadialResidualTime ℓ (frequency n (1 / 2))) :
    spinRadialCorrectedOperator ℓ (frequency n (1 / 2)) hℓ t ht hT = radialModeHeat ℓ hℓ n t := by
  have he := denseRange_testL2.equalizer
    (spinRadialCorrectedEvolution ℓ (frequency n (1 / 2)) hℓ t).continuous
    (radialModeHeat ℓ hℓ n t).continuous
    (funext (spinRadialCorrectedEvolution_mode_test ℓ hℓ n ht hT))
  apply ContinuousLinearMap.ext
  intro u
  have hh := congrFun he u
  rw [spinRadialCorrectedEvolution,
    dif_pos (show 0 < t ∧ t ≤ spinRadialResidualTime ℓ (frequency n (1 / 2)) from ⟨ht, hT⟩)] at hh
  exact hh

/-- Actual local spin radial heat kernel representation, on the original native
half-mode operator and every L² input, from the constructed Volterra integrals. -/
theorem radialModeHeat_literal_kernel (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (hT : t ≤ spinRadialResidualTime ℓ (frequency n (1 / 2))) (u : RadialL2) :
    (radialModeHeat ℓ hℓ n t u : ℝ → ℂ) =ᵐ[volume]
      fun x => ∫ y, spinRadialCorrectedKernel ℓ (frequency n (1 / 2)) t x y * u y := by
  rw [← spinRadialCorrectedOperator_eq_modeHeat ℓ hℓ n ht hT]
  exact spinRadialCorrectedOperator_ae ℓ (frequency n (1 / 2)) hℓ t ht hT u

end ArithCoh.Jorgenson.Degeneration.Spin
