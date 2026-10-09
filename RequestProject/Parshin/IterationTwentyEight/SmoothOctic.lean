import Mathlib.FieldTheory.Separable
import Mathlib.Tactic

/-! Concrete branch polynomial and chart Jacobian tests for the supplied
weighted model. Scheme gluing, proper smoothness and adjunction are separate. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationTwentyEight
open Polynomial
variable {k : Type*} [Field k]

/-- The same polynomial governs both reciprocal branch charts. -/
def branchOctic : k[X] := X^8+1

theorem branch_octic_separable (h8 : (8:k)≠0) : (branchOctic (k:=k)).Separable := by
  simpa [branchOctic] using
    (Polynomial.separable_X_pow_sub_C (-1:k) h8 (neg_ne_zero.mpr one_ne_zero))

/-- Direct chart test for W²=Y⁸+1. In odd characteristic the two
partial derivatives cannot both vanish at a point of the curve. -/
theorem octic_chart_jacobian {y w : k} (h2 : (2:k)≠0) (h8 : (8:k)≠0)
    (h : w^2=y^8+1) : 2*w≠0 ∨ 8*y^7≠0 := by
  by_contra hn
  push_neg at hn
  have hw : w=0 := (mul_eq_zero.mp hn.1).resolve_left h2
  have hy : y=0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hn.2).resolve_left h8)
  simp [hw,hy] at h

theorem conic_branch_substitution (u v : k) :
    (u^2)*(v^2)-(u*v)^2=0 ∧ (u^2)^4+(v^2)^4=u^8+v^8 := by
  constructor <;> ring

/-- Elimination is valid over the ring, without division by s. -/
theorem weighted_plane_equation {R : Type*} [CommRing R] {x y z w s : R}
    (hq : x*z-y^2=s*w) (hf : w^2=x^4+z^4) :
    (x*z-y^2)^2-s^2*(x^4+z^4)=0 := by
  rw [hq,← hf]
  ring

end ArithCoh.Parshin.IterationTwentyEight
