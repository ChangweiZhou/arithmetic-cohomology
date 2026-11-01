module
public import RequestProject.Jorgenson.Degeneration.SpinRadialPositiveDysonMildTest
public import RequestProject.Jorgenson.Degeneration.SpinRadialShiftedVolterraUniqueness

/-! The actual positive Gaussian series is the SAME original radial spin heat.
Both mild equations and all forcing integrability have been produced. -/
@[expose] public noncomputable section
open MeasureTheory Set
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

theorem radialPositiveDysonEvolution_mode_test (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (f : RadialTest) :
    radialPositiveDysonEvolution ℓ (frequency n (1 / 2)) hℓ t (testL2 f) =
      radialModeHeat ℓ hℓ n t (testL2 f) := by
  let k := frequency n (1 / 2)
  let u := testL2 f
  let d : ℝ → RadialL2 := fun s => radialPositiveDysonEvolution ℓ k hℓ s u - radialModeHeat ℓ hℓ n s u
  have hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ‖d s‖ ≤ C := by
    refine ⟨(Real.exp (1 / 2) + 1) * ‖u‖,by positivity,?_⟩
    intro s hs hs1
    have hQ := radialPositiveDysonEvolution_norm ℓ k hℓ hs u
    have hH := radialModeHeat_contracts ℓ hℓ n hs u
    have hh := norm_sub_le (radialPositiveDysonEvolution ℓ k hℓ s u) (radialModeHeat ℓ hℓ n s u)
    have he : Real.exp (s / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith)
    have hm := mul_le_mul_of_nonneg_right he (norm_nonneg u)
    change ‖radialPositiveDysonEvolution ℓ k hℓ s u - radialModeHeat ℓ hℓ n s u‖ ≤ _
    nlinarith
  have heq (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
      d r = ∫ s in (0 : ℝ)..r, radialShiftedGaussianEvolution (radialPotentialBound ℓ k) (r - s)
        (radialPositiveWeightMultiplier ℓ k hℓ (d s)) := by
    have hQ := radialPositiveDysonEvolution_mild_test ℓ k hℓ hr hr1 f
    have hH := radialModeHeat_shifted_duhamel ℓ hℓ n hr u
    have hQI := (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.le).mpr
      (radialPositiveDyson_shifted_forcing_integrable ℓ k hℓ r u)
    have hHI := (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.le).mpr
      (radialModeHeat_shifted_forcing_integrable ℓ hℓ n r u)
    have hdiff : (∫ s in (0 : ℝ)..r, radialShiftedGaussianEvolution (radialPotentialBound ℓ k) (r - s)
          (radialPositiveWeightMultiplier ℓ k hℓ (d s))) =
        (∫ s in (0 : ℝ)..r, radialShiftedGaussianEvolution (radialPotentialBound ℓ k) (r - s)
          (radialPositiveWeightMultiplier ℓ k hℓ (radialPositiveDysonEvolution ℓ k hℓ s u))) -
        ∫ s in (0 : ℝ)..r, radialShiftedGaussianEvolution (radialPotentialBound ℓ k) (r - s)
          (radialPositiveWeightMultiplier ℓ k hℓ (radialModeHeat ℓ hℓ n s u)) := by
      have hh (s : ℝ) : radialShiftedGaussianEvolution (radialPotentialBound ℓ k) (r - s)
          (radialPositiveWeightMultiplier ℓ k hℓ (d s)) =
        radialShiftedGaussianEvolution (radialPotentialBound ℓ k) (r - s)
          (radialPositiveWeightMultiplier ℓ k hℓ (radialPositiveDysonEvolution ℓ k hℓ s u)) -
        radialShiftedGaussianEvolution (radialPotentialBound ℓ k) (r - s)
          (radialPositiveWeightMultiplier ℓ k hℓ (radialModeHeat ℓ hℓ n s u)) := by
        dsimp only [d]
        rw [map_sub,map_sub]
      simp_rw [hh]
      exact intervalIntegral.integral_sub hQI hHI
    rw [hdiff]
    change radialPositiveDysonEvolution ℓ k hℓ r u - radialModeHeat ℓ hℓ n r u = _
    rw [hQ,hH]
    abel
  exact sub_eq_zero.mp (radialShiftedVolterra_zero ℓ k hℓ (by norm_num : (0 : ℝ) < 1) d hb heq t ht ht1)

theorem radialPositiveDysonOperator_eq_modeHeat (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    radialPositiveDysonOperator ℓ (frequency n (1 / 2)) hℓ t ht = radialModeHeat ℓ hℓ n t := by
  have he := denseRange_testL2.equalizer
    (radialPositiveDysonEvolution ℓ (frequency n (1 / 2)) hℓ t).continuous
    (radialModeHeat ℓ hℓ n t).continuous
    (funext (radialPositiveDysonEvolution_mode_test ℓ hℓ n ht ht1))
  apply ContinuousLinearMap.ext
  intro u
  have hh := congrFun he u
  rw [radialPositiveDysonEvolution_positive ℓ _ hℓ ht] at hh
  exact hh

theorem radialModeHeat_positive_dyson_kernel (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (u : RadialL2) :
    (radialModeHeat ℓ hℓ n t u : ℝ → ℂ) =ᵐ[volume]
      fun x => ∫ y, (radialPositiveDysonKernel ℓ (frequency n (1 / 2)) t x y : ℂ) * u y := by
  rw [← radialPositiveDysonOperator_eq_modeHeat ℓ hℓ n ht ht1]
  exact radialPositiveDysonOperator_ae ℓ _ hℓ t ht u

end ArithCoh.Jorgenson.Degeneration.Spin
