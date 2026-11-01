module
public import RequestProject.Jorgenson.Degeneration.SpinRadialPositiveDysonEvolution
public import RequestProject.Jorgenson.Degeneration.SpinRadialShiftedDuhamel
public import RequestProject.Jorgenson.Degeneration.SpinRadialCorrectedForcing

/-! Actual shifted forcing trajectories are Bochner integrable. -/
@[expose] public noncomputable section
open MeasureTheory Set
namespace ArithCoh.Jorgenson.Degeneration.Spin
open ArithCoh.Archimedean

theorem radialShiftedGaussianEvolution_continuous (M : ℝ) (u : RadialL2) :
    Continuous (fun t => radialShiftedGaussianEvolution M t u) := by
  have he : Continuous (fun t : ℝ => Real.exp (-M * t)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  exact he.smul (radialGaussianEvolution_continuous u)

theorem radialPositiveDyson_shifted_forcing_integrable (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (t : ℝ) (u : RadialL2) :
    IntegrableOn (fun s => radialShiftedGaussianEvolution (radialPotentialBound ℓ k) (t - s)
      (radialPositiveWeightMultiplier ℓ k hℓ (radialPositiveDysonEvolution ℓ k hℓ s u))) (Ioo 0 t) := by
  let W := radialPositiveWeightMultiplier ℓ k hℓ
  let B := radialPositiveWeightBound ℓ k
  have hB : 0 ≤ B := radialPositiveWeightBound_nonneg ℓ k
  have hM : 0 ≤ radialPotentialBound ℓ k := by dsimp [radialPotentialBound]; positivity
  have hm := positiveStrongAction_shift_aestronglyMeasurable
    (radialShiftedGaussianEvolution (radialPotentialBound ℓ k))
    (fun v _ _ => (radialShiftedGaussianEvolution_continuous _ v).continuousAt)
    (fun s => W (radialPositiveDysonEvolution ℓ k hℓ s u)) t
    (W.continuous.comp_stronglyMeasurable (radialPositiveDysonEvolution_stronglyMeasurable ℓ k hℓ u)).aestronglyMeasurable
  apply (integrable_const (B * Real.exp (t / 2) * ‖u‖)).mono' hm
  apply ae_restrict_of_forall_mem measurableSet_Ioo
  intro s hs
  calc
    _ ≤ ‖W (radialPositiveDysonEvolution ℓ k hℓ s u)‖ :=
      radialShiftedGaussianEvolution_contracts hM (sub_nonneg.mpr hs.2.le) _
    _ ≤ B * ‖radialPositiveDysonEvolution ℓ k hℓ s u‖ := radialPositiveWeightMultiplier_norm ℓ k hℓ _
    _ ≤ B * (Real.exp (s / 2) * ‖u‖) :=
      mul_le_mul_of_nonneg_left (radialPositiveDysonEvolution_norm ℓ k hℓ hs.1 u) hB
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hs.2] : s / 2 ≤ t / 2)) (norm_nonneg u)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh hB


theorem radialModeHeat_shifted_forcing_integrable (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ) (t : ℝ) (u : RadialL2) :
    IntegrableOn (fun s => radialShiftedGaussianEvolution (radialPotentialBound ℓ (Cylinder.frequency n (1 / 2))) (t - s)
      (radialPositiveWeightMultiplier ℓ (Cylinder.frequency n (1 / 2)) hℓ (radialModeHeat ℓ hℓ n s u))) (Ioo 0 t) := by
  let k := Cylinder.frequency n (1 / 2)
  let W := radialPositiveWeightMultiplier ℓ k hℓ
  let B := radialPositiveWeightBound ℓ k
  have hB : 0 ≤ B := radialPositiveWeightBound_nonneg ℓ k
  have hM : 0 ≤ radialPotentialBound ℓ k := by dsimp [radialPotentialBound]; positivity
  have hc : ContinuousOn (fun s => W (radialModeHeat ℓ hℓ n s u)) (Ioo 0 t) := by
    intro s hs
    exact (W.continuous.continuousAt.comp
      (radialModeHeat_original_heatEquation ℓ hℓ n hs.1 u).continuousAt).continuousWithinAt
  have hm := positiveStrongAction_shift_aestronglyMeasurable
    (radialShiftedGaussianEvolution (radialPotentialBound ℓ k))
    (fun v _ _ => (radialShiftedGaussianEvolution_continuous _ v).continuousAt)
    (fun s => W (radialModeHeat ℓ hℓ n s u)) t (hc.aestronglyMeasurable measurableSet_Ioo)
  apply (integrable_const (B * ‖u‖)).mono' hm
  apply ae_restrict_of_forall_mem measurableSet_Ioo
  intro s hs
  calc
    _ ≤ ‖W (radialModeHeat ℓ hℓ n s u)‖ :=
      radialShiftedGaussianEvolution_contracts hM (sub_nonneg.mpr hs.2.le) _
    _ ≤ B * ‖radialModeHeat ℓ hℓ n s u‖ := radialPositiveWeightMultiplier_norm ℓ k hℓ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (radialModeHeat_contracts ℓ hℓ n hs.1 u) hB

end ArithCoh.Jorgenson.Degeneration.Spin
