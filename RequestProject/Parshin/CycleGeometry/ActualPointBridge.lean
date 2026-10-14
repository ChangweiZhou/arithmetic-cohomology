import RequestProject.Parshin.CycleGeometry.AffineQuotient
import RequestProject.Parshin.CycleGeometry.ActualSourceDivisor
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ArithCoh.Parshin.CycleGeometry.PointBridge
open SourceChannelSeventeen

theorem actual_source_equation (p : ℕ × ℕ) (hp : p ∈ Shadow.displayedAffinePoints) :
    (21*(p.1:ZMod 43)-(p.2:ZMod 43)^2)^2=
      (p.1:ZMod 43)^4-8*(p.1:ZMod 43)^3-16*(p.1:ZMod 43)-4 := by
  simp only [Shadow.displayedAffinePoints,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

def sourceEvaluation (p : ℕ × ℕ) (hp : p ∈ Shadow.displayedAffinePoints) :
    Affine.Chart →+* ZMod 43 := Affine.sourceEval p.1 p.2 (actual_source_equation p hp)

theorem morphism_evaluation_equals_image (p : ℕ × ℕ) (hp : p ∈ Shadow.displayedAffinePoints) :
    some (sourceEvaluation p hp Affine.quotientX,sourceEvaluation p hp Affine.quotientY)=Shadow.image p := by
  have h := Affine.evaluated_quotient (p.1:ZMod 43) (p.2:ZMod 43) (actual_source_equation p hp)
  simp only [sourceEvaluation,Shadow.image,h.1,h.2]

/-- Actual point obtained by evaluating the actual affine quotient morphism.
This connects the enumerated finite points to the scheme map, without asserting
any Jacobian/Poincare specialization statement. -/
def evaluatedPoint (p : ℕ × ℕ) (hp : p ∈ Shadow.displayedAffinePoints) : Divisors.EPoint :=
  Divisors.liftPoint (some (sourceEvaluation p hp Affine.quotientX,
    sourceEvaluation p hp Affine.quotientY)) (by
      rw [morphism_evaluation_equals_image]
      exact Divisors.affine_images_on_curve p hp)

theorem actual_evaluated_point_coordinates (p : ℕ × ℕ) (hp : p ∈ Shadow.displayedAffinePoints) :
    Bridge.coords (evaluatedPoint p hp)=Shadow.image p := by
  rw [evaluatedPoint,Divisors.coords_lift,morphism_evaluation_equals_image]
end ArithCoh.Parshin.CycleGeometry.PointBridge
