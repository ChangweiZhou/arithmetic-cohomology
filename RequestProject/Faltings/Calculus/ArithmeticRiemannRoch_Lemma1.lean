module

public import RequestProject.Faltings.Calculus.ArithmeticRiemannRoch_Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Arithmetic Riemann–Roch, Lemma 1: bilinearity consequences

Formal consequences of the symmetric bilinear intersection product:
vanishing at `0`, subtraction rules, and the base case `defect 0 = 0`
(the paper: "the assertion is true for the zero divisor").
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus

universe u

variable {D : Type u} [AddCommGroup D]

/-- `(0, d) = 0` from bilinearity. -/
public theorem ipair_zero_left (A : ArakelovData D) (d : D) :
    A.ipair 0 d = 0 := by
  have h := A.ipair_add_left 0 0 d
  rw [zero_add] at h
  linarith

/-- `(d, 0) = 0`. -/
public theorem ipair_zero_right (A : ArakelovData D) (d : D) :
    A.ipair d 0 = 0 := by
  rw [A.ipair_symm]
  exact ipair_zero_left A d

/-- `(d − e, f) = (d, f) − (e, f)`. -/
public theorem ipair_sub_left (A : ArakelovData D) (d e f : D) :
    A.ipair (d - e) f = A.ipair d f - A.ipair e f := by
  have h : A.ipair d f = A.ipair (d - e) f + A.ipair e f := by
    have h2 := A.ipair_add_left (d - e) e f
    rw [show (d - e) + e = d from sub_add_cancel d e] at h2
    exact h2
  calc A.ipair (d - e) f
      = A.ipair (d - e) f + A.ipair e f - A.ipair e f := by ring
    _ = A.ipair d f - A.ipair e f := by rw [← h]

/-- `(d, e − f) = (d, e) − (d, f)`. -/
public theorem ipair_sub_right (A : ArakelovData D) (d e f : D) :
    A.ipair d (e - f) = A.ipair d e - A.ipair d f := by
  have h : A.ipair d e = A.ipair d (e - f) + A.ipair d f := by
    have h2 := A.ipair_add_right d (e - f) f
    rw [show (e - f) + f = e from sub_add_cancel e f] at h2
    exact h2
  calc A.ipair d (e - f)
      = A.ipair d (e - f) + A.ipair d f - A.ipair d f := by ring
    _ = A.ipair d e - A.ipair d f := by rw [← h]

/-- `(−d, e) = −(d, e)`. -/
public theorem ipair_neg_left (A : ArakelovData D) (d e : D) :
    A.ipair (-d) e = -A.ipair d e := by
  have h : A.ipair d e + A.ipair (-d) e = 0 := by
    have h2 := A.ipair_add_left d (-d) e
    rw [add_neg_cancel] at h2
    have h3 : A.ipair (0 : D) e = 0 := ipair_zero_left A e
    rw [h3] at h2
    exact h2.symm
  calc A.ipair (-d) e
      = A.ipair d e + A.ipair (-d) e - A.ipair d e := by ring
    _ = 0 - A.ipair d e := by rw [h]
    _ = -A.ipair d e := by ring

/-- The defect vanishes at the zero divisor. -/
public theorem defect_zero (R : RRData D) : defect R 0 = 0 := by
  simp only [defect]
  rw [R.chiO_eq, ipair_zero_left R.toArakelovData (0 - R.omega)]
  ring

end ArithCoh.Faltings.Calculus
