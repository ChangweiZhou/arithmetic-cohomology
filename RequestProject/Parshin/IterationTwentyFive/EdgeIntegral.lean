import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Exact edge integral used in the finite graph tau formula. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationTwentyFive
open MeasureTheory

def edgeSlope (l d q x : ℝ) : ℝ := d/l+(1-2*x/l)*q

theorem edgeSlope_integral {l : ℝ} (hl : l≠0) (d q : ℝ) :
    (∫ x in (0:ℝ)..l, (edgeSlope l d q x)^2) = d^2/l+l*q^2/3 := by
  have hform : (fun x => (edgeSlope l d q x)^2) =
      (fun x => (d/l+q)^2+(-4*q*(d/l+q)/l)*x+(4*q^2/l^2)*x^2) := by
    funext x
    unfold edgeSlope
    ring
  rw [hform,intervalIntegral.integral_add,intervalIntegral.integral_add]
  · rw [intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id,
      integral_pow]
    simp only [sub_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      smul_eq_mul]
    field_simp
    <;> ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

end ArithCoh.Parshin.IterationTwentyFive
