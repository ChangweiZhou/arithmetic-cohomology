module

public import RequestProject.Jorgenson.ForwardOriginalAllScaleHalfRowsCore
public import RequestProject.Jorgenson.ForwardKroneckerGeneralContinuumScaling
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Tactic.Ring

/-! Actual continuum half-integral Gamma identity for every positive transverse scale. Uses the original kernel, proved all-scale integrability and actual Gamma/Gaussian full integral; no eta value or supplied convergence. -/

@[expose] public noncomputable section
open Set MeasureTheory
namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardKronecker

theorem originalAllScaleHalfIntegral_gammaFactor
    (r s : ℝ) (hr : 0 < r) (hs : 1 / 2 < s) :
    2 * (∫ x : ℝ in Ioi 0,
      actualRealRowKernel r s x) =
      r ^ (1 - 2*s) * (rowGammaFactor s / 2) := by
  let f : ℝ → ℝ := actualRealRowKernel r s
  have hi : Integrable f :=
    actualRealRowKernel_integrable_pos r s hr hs
  have hneg :
      (∫ x : ℝ in Iic 0, f x) =
      ∫ x : ℝ in Ioi 0, f x := by
    calc
      _ = ∫ x : ℝ in Ioi 0, f (-x) := by
        simpa only [neg_zero] using (integral_comp_neg_Ioi 0 f).symm
      _ = _ := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        exact actualRealRowKernel_even r s x
  have hfull := actualRealRowKernel_integral_gammaFactor
    r s hr hs
  change (∫ x : ℝ, f x) =
    r ^ (1 - 2*s) * (rowGammaFactor s / 2) at hfull
  rw [← integral_add_compl (s := Ioi 0) (by simp) hi,
    compl_Ioi, hneg] at hfull
  simpa only [two_mul] using hfull


end ArithCoh.Jorgenson.ForwardElliptic
end
