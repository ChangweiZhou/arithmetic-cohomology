module
public import RequestProject.Jorgenson.Degeneration.SpinRadialCorrectionMeasurable
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianJointAction
public import RequestProject.Archimedean.HeatPositiveStrongAction

/-! # Actual corrected trajectories and their mild forcing are Bochner measurable -/
@[expose] public noncomputable section
open MeasureTheory Filter Topology Set
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem radialGaussianEvolution_continuous (u : RadialL2) :
    Continuous (fun t => radialGaussianEvolution t u) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : 0 ≤ t
  · exact radialGaussianEvolution_continuousAt_nonneg ht u
  · have htn : t < 0 := lt_of_not_ge ht
    have hc : ContinuousAt (fun _ : ℝ => u) t := continuousAt_const
    apply hc.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds htn] with s hs
    simp only [radialGaussianEvolution, dif_neg (not_lt_of_ge hs.le), ContinuousLinearMap.one_apply]

theorem spinRadialCorrectedEvolution_eq (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (t : ℝ) :
    spinRadialCorrectedEvolution ℓ k hℓ t =
      radialGaussianEvolution t - spinRadialCorrectionEvolution ℓ k hℓ t := by
  by_cases h : t ∈ Ioc 0 (spinRadialResidualTime ℓ k)
  · have hh : 0 < t ∧ t ≤ spinRadialResidualTime ℓ k := h
    rw [spinRadialCorrectedEvolution, dif_pos hh, spinRadialCorrectionEvolution, dif_pos h,
      radialGaussianEvolution_positive h.1]
    rfl
  · have hh : ¬(0 < t ∧ t ≤ spinRadialResidualTime ℓ k) := h
    rw [spinRadialCorrectedEvolution, dif_neg hh, spinRadialCorrectionEvolution, dif_neg h, sub_zero]

theorem spinRadialCorrectedEvolution_stronglyMeasurable (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (u : RadialL2) :
    StronglyMeasurable (fun t => spinRadialCorrectedEvolution ℓ k hℓ t u) := by
  simpa only [spinRadialCorrectedEvolution_eq, ContinuousLinearMap.sub_apply] using
    (radialGaussianEvolution_continuous u).stronglyMeasurable.sub
      (spinRadialCorrectionEvolution_stronglyMeasurable ℓ k hℓ u)

theorem spinRadialCorrectedEvolution_norm_bound (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (u : RadialL2) :
    ‖spinRadialCorrectedEvolution ℓ k hℓ s u‖ ≤
      (1 + 4 * spinRadialResidualConstant ℓ k * Real.sqrt t) * ‖u‖ := by
  have he : ‖spinRadialCorrectedEvolution ℓ k hℓ s u - radialGaussianEvolution s u‖ ≤
      4 * spinRadialResidualConstant ℓ k * Real.sqrt s * ‖u‖ := by
    rw [← ContinuousLinearMap.sub_apply]
    exact ((spinRadialCorrectedEvolution ℓ k hℓ s - radialGaussianEvolution s).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (spinRadialCorrectedEvolution_error ℓ k hℓ hs) (norm_nonneg u))
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hst)
      (show 0 ≤ 4 * spinRadialResidualConstant ℓ k by have hh := spinRadialResidualConstant_pos ℓ k; positivity))
    (norm_nonneg u)
  have ht : ‖spinRadialCorrectedEvolution ℓ k hℓ s u‖ ≤
      ‖spinRadialCorrectedEvolution ℓ k hℓ s u - radialGaussianEvolution s u‖ + ‖radialGaussianEvolution s u‖ := by
    simpa only [sub_add_cancel] using norm_add_le
      (spinRadialCorrectedEvolution ℓ k hℓ s u - radialGaussianEvolution s u) (radialGaussianEvolution s u)
  have hc := radialGaussianEvolution_contracts s u
  nlinarith

theorem spinRadialCorrected_forcing_integrable (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (u : RadialL2) :
    IntegrableOn (fun s => radialGaussianEvolution (t - s)
      (radialPotentialMultiplier ℓ k hℓ (spinRadialCorrectedEvolution ℓ k hℓ s u))) (Ioo 0 t) := by
  let V := radialPotentialMultiplier ℓ k hℓ
  let B := radialPotentialBound ℓ k * (1 + 4 * spinRadialResidualConstant ℓ k * Real.sqrt t) * ‖u‖
  have hm := ArithCoh.Archimedean.positiveStrongAction_shift_aestronglyMeasurable
    radialGaussianEvolution (fun v s hs => radialGaussianEvolution_continuousAt hs v)
    (fun s => V (spinRadialCorrectedEvolution ℓ k hℓ s u)) t
    ((V.continuous.comp_stronglyMeasurable (spinRadialCorrectedEvolution_stronglyMeasurable ℓ k hℓ u)).aestronglyMeasurable)
  apply (integrable_const B).mono' hm
  apply ae_restrict_of_forall_mem measurableSet_Ioo
  intro s hs
  calc
    _ ≤ ‖V (spinRadialCorrectedEvolution ℓ k hℓ s u)‖ := radialGaussianEvolution_contracts _ _
    _ ≤ radialPotentialBound ℓ k * ‖spinRadialCorrectedEvolution ℓ k hℓ s u‖ :=
      (V.le_opNorm _).trans (mul_le_mul_of_nonneg_right (radialPotentialMultiplier_opNorm_le ℓ k hℓ) (norm_nonneg _))
    _ ≤ B := by
      have hh := mul_le_mul_of_nonneg_left
        (spinRadialCorrectedEvolution_norm_bound ℓ k hℓ hs.1 hs.2.le u)
        (radialPotentialBound_nonneg ℓ k)
      dsimp [B]
      nlinarith

end ArithCoh.Jorgenson.Degeneration.Spin
