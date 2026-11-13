import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! An elementary punctured-limit consequence of a unit logarithmic pole.
This module intentionally does not import geometric Faltings infrastructure. -/

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped Topology

namespace ArithCoh.Faltings.Calculus

/-- Exponentiating a unit logarithmic pole produces a FIRST-ORDER zero.
The input is continuity of the *regular part* of g+log|w-z|, not the
leading-coefficient limit itself. -/
theorem greenExpLeading_of_logRegularPart
    (g : ℂ → ℝ) (z : ℂ) (r : ℝ)
    (hRegular : Tendsto (fun w => g w + Real.log ‖w - z‖)
      (𝓝[≠] z) (nhds r)) :
    Tendsto (fun w => Real.exp (-g w) / ‖w - z‖)
      (𝓝[≠] z) (nhds (Real.exp (-r))) := by
  have hCont : Continuous (fun t : ℝ => Real.exp (-t)) :=
    Real.continuous_exp.comp continuous_neg
  have hExp :
      Tendsto (fun w => Real.exp (-(g w + Real.log ‖w - z‖)))
        (𝓝[≠] z) (nhds (Real.exp (-r))) :=
    (hCont.tendsto r).comp hRegular
  have hEq :
      (fun w => Real.exp (-(g w + Real.log ‖w - z‖))) =ᶠ[𝓝[≠] z]
        (fun w => Real.exp (-g w) / ‖w - z‖) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hne : w ≠ z := by simpa using hw
    have hp : (0 : ℝ) < ‖w - z‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    calc
      Real.exp (-(g w + Real.log ‖w - z‖)) =
          Real.exp (-g w - Real.log ‖w - z‖) := by congr 1; ring
      _ = Real.exp (-g w) / Real.exp (Real.log ‖w - z‖) := by
        rw [Real.exp_sub]
      _ = Real.exp (-g w) / ‖w - z‖ := by rw [Real.exp_log hp]
  exact hExp.congr' hEq

end ArithCoh.Faltings.Calculus
