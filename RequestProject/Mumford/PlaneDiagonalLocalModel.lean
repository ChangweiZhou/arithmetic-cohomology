module

public import RequestProject.Mumford.PlaneDiagonalCoordinates

/-!
# The actual plane diagonal on a derivative neighborhood

Difference coordinates identify the tensor-product multiplication with the
actual origin restriction. The divided difference restricts to the second
partial derivative of the original equation. These identities connect the
proved local Cartier equation to the actual affine curve self-product.
-/

@[expose] public section
noncomputable section

open Polynomial
open scoped TensorProduct

namespace ArithCoh.Mumford.PlaneDiagonalLocalModel

open PlaneSmoothResidue PlaneDiagonalCartier PlaneDiagonalCoordinates

variable (R : Type*) [CommRing R] (F : Ambient R)

local instance : Module (PlaneRing R F) (PlaneRing R F) := Semiring.toModule
local instance : DistribMulAction (PlaneRing R F) (PlaneRing R F) :=
  (Semiring.toModule : Module (PlaneRing R F) (PlaneRing R F)).toDistribMulAction
local instance : MulAction (PlaneRing R F) (PlaneRing R F) := Monoid.toMulAction _

abbrev restriction := diagonalRestriction (PlaneRing R F) (translatedEquation R F)
  (translatedEquation_origin R F)

@[simp] theorem restriction_algebraMap (a : PlaneRing R F) :
    restriction R F (algebraMap (PlaneRing R F) (DifferenceRing R F) a) = a := by
  change origin (PlaneRing R F) (C (C a)) = a
  simp only [origin, RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_C]

@[simp] theorem restriction_rightPlane (b : PlaneRing R F) :
    restriction R F (rightPlane R F b) = b := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  change origin (PlaneRing R F) (translation R F p) = Ideal.Quotient.mk _ p
  exact origin_translation R F p

/-- The coordinate identification respects actual diagonal multiplication. -/
theorem restriction_productCoordinates (t : ProductRing R F) :
    restriction R F (productCoordinates R F t) = Algebra.TensorProduct.lmul' R t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul a b =>
    change restriction R F (productToDifference R F (a ⊗ₜ[R] b)) = _
    rw [productToDifference, Algebra.TensorProduct.lift_tmul, map_mul]
    change restriction R F (algebraMap (PlaneRing R F) (DifferenceRing R F) a) *
      restriction R F (rightPlane R F b) = _
    rw [restriction_algebraMap, restriction_rightPlane, Algebra.TensorProduct.lmul'_apply_tmul]

@[simp] theorem translation_X0 :
    translation R F (MvPolynomial.X 0) = C (X + C (coordinate R F 0)) := by
  simp only [translation, MvPolynomial.aeval_X, Matrix.cons_val_zero]

@[simp] theorem translation_X1 :
    translation R F (MvPolynomial.X 1) = X + C (C (coordinate R F 1)) := by
  simp only [translation, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]

/-- Differentiating the actual translated equation in the second difference variable. -/
theorem derivative_translation (p : Ambient R) :
    Polynomial.derivative (translation R F p) = translation R F (MvPolynomial.pderiv 1 p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [translation, Polynomial.algebraMap_apply]
  | add p q hp hq =>
    rw [map_add, Polynomial.derivative_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, MvPolynomial.pderiv_mul,
      map_add, map_mul, map_mul]
    fin_cases i <;> simp [MvPolynomial.pderiv_X]

theorem origin_dividedDifference (p : DifferencePolynomial (PlaneRing R F)) :
    origin (PlaneRing R F) (dividedDifference (PlaneRing R F) p) =
      origin (PlaneRing R F) (Polynomial.derivative p) := by
  simp only [origin, dividedDifference, RingHom.comp_apply, Polynomial.coe_evalRingHom,
    ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX, Polynomial.coeff_derivative,
    Nat.cast_zero, zero_add, mul_one]

/-- The actual neighborhood denominator restricts to the original partial derivative. -/
theorem restriction_dividedDifference :
    restriction R F (quotientDividedDifference (PlaneRing R F) (translatedEquation R F)) =
      partialCoordinate R F 1 := by
  change origin (PlaneRing R F) (dividedDifference (PlaneRing R F) (translation R F F)) = _
  rw [origin_dividedDifference, derivative_translation, origin_translation]
  rfl

end ArithCoh.Mumford.PlaneDiagonalLocalModel
