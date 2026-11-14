module
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianSchur

/-! # Actual radial convolution operators from continuous integrable profiles -/
@[expose] public noncomputable section
open MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Spin
open ArithCoh.Archimedean

def radialProfileSchur (p : ℝ → ℂ) (hc : Continuous p) (hi : Integrable p) :
    L2SchurKernel (volume : Measure ℝ) (volume : Measure ℝ) where
  kernel x y := p (x - y)
  measurable := (hc.comp (continuous_fst.sub continuous_snd)).measurable
  rowConstant := ∫ r, ‖p r‖
  columnConstant := ∫ r, ‖p r‖
  rowConstant_nonneg := integral_nonneg (fun _ => norm_nonneg _)
  columnConstant_nonneg := integral_nonneg (fun _ => norm_nonneg _)
  row_integrable x := hi.norm.comp_sub_left x
  column_integrable y := hi.norm.comp_sub_right y
  row_bound x := (integral_sub_left_eq_self (fun r : ℝ => ‖p r‖) volume x).le
  column_bound y := (integral_sub_right_eq_self (fun r : ℝ => ‖p r‖) y).le

def radialProfileOperator (p : ℝ → ℂ) (hc : Continuous p) (hi : Integrable p) :
    RadialL2 →L[ℂ] RadialL2 := (radialProfileSchur p hc hi).operator

theorem radialProfileOperator_ae (p : ℝ → ℂ) (hc : Continuous p) (hi : Integrable p) (u : RadialL2) :
    (radialProfileOperator p hc hi u : ℝ → ℂ) =ᵐ[volume] fun x => ∫ y, p (x - y) * u y :=
  (radialProfileSchur p hc hi).coeFn_toL2 u

theorem radialProfileOperator_norm_le (p : ℝ → ℂ) (hc : Continuous p) (hi : Integrable p) :
    ‖radialProfileOperator p hc hi‖ ≤ ∫ r, ‖p r‖ := by
  have hh := (radialProfileSchur p hc hi).operator_norm_le
  simpa only [radialProfileSchur, Real.sqrt_mul_self (integral_nonneg (fun r => norm_nonneg (p r)))] using hh

end ArithCoh.Jorgenson.Degeneration.Spin
