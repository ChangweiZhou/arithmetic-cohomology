module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Fresh literal logarithmic metric derivative. The Wirtinger numerator is
written directly using the actual real Fréchet derivative. -/

@[expose] public noncomputable section

open scoped ContDiff

namespace ArithCoh.Archimedean

def chartHeatLogMetricDerivative (H : ℂ → ℝ) (z : ℂ) : ℂ :=
  (H z : ℂ)⁻¹ * ((2 : ℂ)⁻¹ *
    (fderiv ℝ (fun w => (H w : ℂ)) z 1 -
      Complex.I * fderiv ℝ (fun w => (H w : ℂ)) z Complex.I))

theorem contDiffAt_chartHeatLogMetricDerivative {H : ℂ → ℝ} {z : ℂ}
    (hH : ContDiffAt ℝ ∞ H z) (hHz : H z ≠ 0) :
    ContDiffAt ℝ ∞ (chartHeatLogMetricDerivative H) z := by
  have hc : ContDiffAt ℝ ∞ (fun w => (H w : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hH
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (fun w => (H w : ℂ))) z :=
    hc.fderiv_right (m := ∞) (by simp)
  unfold chartHeatLogMetricDerivative
  exact (hc.inv (Complex.ofReal_ne_zero.mpr hHz)).mul
    (contDiffAt_const.mul ((hd.clm_apply contDiffAt_const).sub
      (contDiffAt_const.mul (hd.clm_apply contDiffAt_const))))

end ArithCoh.Archimedean
