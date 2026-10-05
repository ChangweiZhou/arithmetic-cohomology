module
public import RequestProject.Parshin.K4Pencil.AlgebraicTests
set_option autoImplicit false
@[expose] public section
noncomputable section
open Polynomial
namespace ArithCoh.Parshin.K4Pencil
variable {K : Type*} [Field K]
def firstEliminant (y : K) : K[X] := X^5+C (y+2)*X^4-6*X-C (3*(y+1))
def secondEliminant (y : K) : K[X] := C (a y)*X+C (b y)

theorem firstEliminant_degree (y : K) : (firstEliminant y).natDegree ≤ 5 := by
  unfold firstEliminant
  compute_degree!

theorem firstEliminant_eval (y x : K) : (firstEliminant y).eval x = g₁ x y := by
  simp [firstEliminant,g₁]
  <;> ring

theorem elimination_resultant (y : K) :
    (firstEliminant y).resultant (secondEliminant y) 5 1 = -6*q y := by
  by_cases ha : a y = 0
  · have hs : secondEliminant y = C (b y) := by simp [secondEliminant,ha]
    rw [hs,Polynomial.resultant_C_right]
    have hcoeff : (firstEliminant y).coeff 5 = 1 := by
      unfold firstEliminant
      compute_degree!
    rw [hcoeff]
    have he := elimination_numerator y
    rw [ha] at he
    norm_num at he ⊢
    linear_combination -he
  · have hax : a y*Xcoord y = -b y := by unfold Xcoord; field_simp
    have hs : secondEliminant y = C (a y)*(X-C (Xcoord y)) := by
      rw [mul_sub,← C_mul,hax]
      simp [secondEliminant]
    rw [hs,Polynomial.resultant_C_mul_right,Polynomial.resultant_X_sub_C_right _ _ _ (firstEliminant_degree y),firstEliminant_eval]
    have he := elimination_rational ha
    norm_num
    linear_combination he
end ArithCoh.Parshin.K4Pencil
