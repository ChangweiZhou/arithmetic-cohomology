module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The actual second derivative of a positive metric's logarithm.
This converts the checked local metric-jet coefficients to their
logarithmic curvature expression without a supplied Hessian identity. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace ArithCoh.Archimedean

theorem chartHeat_fderiv_fderiv_log_apply {A : ℂ → ℝ} {x : ℂ}
    (hA : ContDiffAt ℝ 2 A x) (ha : A x ≠ 0) (v w : ℂ) :
    fderiv ℝ (fderiv ℝ (fun y => Real.log (A y))) x v w =
      fderiv ℝ (fderiv ℝ A) x v w / A x -
        (fderiv ℝ A x v * fderiv ℝ A x w) / (A x) ^ 2 := by
  have hdA : DifferentiableAt ℝ A x := hA.differentiableAt (by norm_num)
  have hdDA : DifferentiableAt ℝ (fderiv ℝ A) x :=
    (hA.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hinv : HasFDerivAt (fun y => (A y)⁻¹)
      (-(A x ^ 2)⁻¹ • fderiv ℝ A x) x :=
    (hasDerivAt_inv ha).comp_hasFDerivAt x hdA.hasFDerivAt
  have heq : (fderiv ℝ (fun y => Real.log (A y))) =ᶠ[𝓝 x]
      (fun y => (A y)⁻¹ • fderiv ℝ A y) := by
    filter_upwards [hA.eventually (by norm_num), hdA.continuousAt.eventually_ne ha]
      with y hy hny
    exact fderiv.log (hy.differentiableAt (by norm_num)) hny
  have hp := hinv.fun_smul hdDA.hasFDerivAt
  have h := (hp.congr_of_eventuallyEq heq).fderiv
  have hvw := congrArg (fun T : ℂ →L[ℝ] ℂ →L[ℝ] ℝ => T v w) h
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul] at hvw
  rw [hvw]
  ring

theorem chartHeat_logMetricJet_trace {A : ℂ → ℝ} {x : ℂ}
    (hA : ContDiffAt ℝ 2 A x) (ha : 0 < A x) :
    fderiv ℝ (fderiv ℝ (fun y => Real.log (A y))) x 1 1 +
      fderiv ℝ (fderiv ℝ (fun y => Real.log (A y))) x Complex.I Complex.I =
      (fderiv ℝ (fderiv ℝ A) x 1 1 +
        fderiv ℝ (fderiv ℝ A) x Complex.I Complex.I) / A x -
      ((fderiv ℝ A x 1) ^ 2 + (fderiv ℝ A x Complex.I) ^ 2) / (A x) ^ 2 := by
  rw [chartHeat_fderiv_fderiv_log_apply hA ha.ne',
    chartHeat_fderiv_fderiv_log_apply hA ha.ne']
  ring

end ArithCoh.Archimedean
