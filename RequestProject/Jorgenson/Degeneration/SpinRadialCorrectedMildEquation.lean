module
public import RequestProject.Jorgenson.Degeneration.SpinRadialVolterraOperatorIdentities
public import RequestProject.Jorgenson.Degeneration.SpinRadialCorrectedForcing
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The literal corrected kernel satisfies the actual mild spin equation -/
@[expose] public noncomputable section
open MeasureTheory Set
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem spinRadialResolventAction_potential_corrected_test (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (hT : t ≤ spinRadialResidualTime ℓ k) (f : RadialTest) :
    spinRadialResolventAction ℓ k hℓ t (testL2 f) =
      radialPotentialMultiplier ℓ k hℓ (spinRadialCorrectedEvolution ℓ k hℓ t (testL2 f)) := by
  calc
    _ = radialPotentialMultiplier ℓ k hℓ (radialGaussianEvolution t (testL2 f)) -
        ∫ s in Ioo 0 t, radialPotentialMultiplier ℓ k hℓ
          (radialGaussianEvolution (t - s) (spinRadialResolventAction ℓ k hℓ s (testL2 f))) :=
      spinRadialResolventAction_integral_test ℓ k hℓ ht hT f
    _ = radialPotentialMultiplier ℓ k hℓ (radialGaussianEvolution t (testL2 f) -
        ∫ s in Ioo 0 t, radialGaussianEvolution (t - s) (spinRadialResolventAction ℓ k hℓ s (testL2 f))) := by
      rw [map_sub, ← (radialPotentialMultiplier ℓ k hℓ).integral_comp_comm
        (spinRadialResolvent_heat_integrable ℓ k hℓ ht (testL2 f))]
    _ = _ := by
      rw [spinRadialCorrectedEvolution_eq, ContinuousLinearMap.sub_apply,
        spinRadialCorrectionEvolution_integral_test ℓ k hℓ ht hT f]

/-- This equation is proved for the actual constructed corrected kernel operator,
not postulated as an interface input. -/
theorem spinRadialCorrectedEvolution_mild_test (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (hT : t ≤ spinRadialResidualTime ℓ k) (f : RadialTest) :
    spinRadialCorrectedEvolution ℓ k hℓ t (testL2 f) = radialGaussianEvolution t (testL2 f) -
      ∫ s in (0 : ℝ)..t, radialGaussianEvolution (t - s)
        (radialPotentialMultiplier ℓ k hℓ (spinRadialCorrectedEvolution ℓ k hℓ s (testL2 f))) := by
  rw [spinRadialCorrectedEvolution_eq, ContinuousLinearMap.sub_apply,
    spinRadialCorrectionEvolution_integral_test ℓ k hℓ ht hT f]
  congr 1
  rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  dsimp only
  rw [spinRadialResolventAction_potential_corrected_test ℓ k hℓ hs.1 (hs.2.le.trans hT) f]

end ArithCoh.Jorgenson.Degeneration.Spin
