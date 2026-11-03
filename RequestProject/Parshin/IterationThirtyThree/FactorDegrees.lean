import RequestProject.Parshin.IterationThirtyThree.FamilyAlgebra
import Mathlib.Tactic.ComputeDegree
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirtyThree
open Polynomial

def thicknessPolynomial : ℚ[X] :=
  (X*(X^2-2))^2*((X+2)*(X^2-2*X+2))^2*(X*(X-1)*(X+1))*
    (X^2-X-1)^8*(X^2+X-1)^8
/-- Square contacts removed, but not asserted to be a stable boundary divisor. -/
def reducedSupportPolynomial : ℚ[X] :=
  (X*(X^2-2))^2*((X+2)*(X^2-2*X+2))^2*(X*(X-1)*(X+1))*
    (X^2-X-1)^4*(X^2+X-1)^4

theorem actual_thickness_degree : thicknessPolynomial.natDegree=47 := by
  unfold thicknessPolynomial
  compute_degree <;> norm_num

theorem actual_reduced_degree : reducedSupportPolynomial.natDegree=31 := by
  unfold reducedSupportPolynomial
  compute_degree <;> norm_num

theorem discriminant_specialization :
    discriminantCandidate (parameterN (X:ℚ[X])) (parameterB X)=
      C (2^28)*thicknessPolynomial := by
  simp only [discriminantCandidate,(specialization (X:ℚ[X])).1,
    (specialization (X:ℚ[X])).2.1,(specialization (X:ℚ[X])).2.2.1,
    (specialization (X:ℚ[X])).2.2.2.1,(specialization (X:ℚ[X])).2.2.2.2]
  unfold thicknessPolynomial squareU squareV
  norm_num only [Polynomial.C_ofNat,Polynomial.C_eq_natCast]
  ring
end ArithCoh.Parshin.IterationThirtyThree
