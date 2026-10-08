import RequestProject.Parshin.PrymCanonicalCover.Quadratic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Unit frame changes for the local quadratic cover

A change of local square-root frame by a unit `u` replaces the coefficient
`w` by `u²*w`. The two actual coefficient algebras are isomorphic, with
coordinates `(a,b) ↦ (a,u*b)` and generator `z' ↦ u*z`. The isomorphisms
satisfy the unit cocycle law and commute with both local involutions.

The coefficient matrix in the proved bases `1,z` is `diag(1,u)`, with
determinant `u`. This is an actual algebra-basis transition. It does not
identify a dualizing-sheaf frame, assign Hodge weights, or assert existence
of a globally glued cover.
-/

set_option autoImplicit false
noncomputable section
open scoped Matrix

namespace ArithCoh.Parshin.PrymCanonicalCover

variable {R : Type*} [CommRing R]

def rescaledCoefficient (u : Rˣ) (w : R) : R := (u : R) ^ 2 * w

theorem rescaledCoefficient_one (w : R) : rescaledCoefficient 1 w = w := by
  simp [rescaledCoefficient]

theorem rescaledCoefficient_mul (u v : Rˣ) (w : R) :
    rescaledCoefficient u (rescaledCoefficient v w) = rescaledCoefficient (u * v) w := by
  simp only [rescaledCoefficient, Units.val_mul]
  ring

/-- Identity on coefficients when the parameter coefficients are equal. -/
def coefficientTransport {a b : R} (h : a = b) :
    DoubleCover R a ≃ₐ[R] DoubleCover R b := by
  subst b
  exact AlgEquiv.refl

@[simp] theorem coefficientTransport_re {a b : R} (h : a = b) (x : DoubleCover R a) :
    (coefficientTransport h x).re = x.re := by
  subst b
  rfl

@[simp] theorem coefficientTransport_im {a b : R} (h : a = b) (x : DoubleCover R a) :
    (coefficientTransport h x).im = x.im := by
  subst b
  rfl

/-- The actual unit change of the quadratic generator. -/
def unitFrameChange (u : Rˣ) (w : R) :
    DoubleCover R (rescaledCoefficient u w) ≃ₐ[R] DoubleCover R w where
  toFun x := ⟨x.re, (u : R) * x.im⟩
  invFun x := ⟨x.re, (↑(u⁻¹) : R) * x.im⟩
  left_inv x := by ext <;> simp [← mul_assoc]
  right_inv x := by ext <;> simp [← mul_assoc]
  map_add' x y := by ext <;> simp [mul_add]
  map_mul' x y := by ext <;> simp [rescaledCoefficient] <;> ring
  commutes' r := by ext <;> simp

@[simp] theorem unitFrameChange_re (u : Rˣ) (w : R)
    (x : DoubleCover R (rescaledCoefficient u w)) :
    (unitFrameChange u w x).re = x.re := rfl

@[simp] theorem unitFrameChange_im (u : Rˣ) (w : R)
    (x : DoubleCover R (rescaledCoefficient u w)) :
    (unitFrameChange u w x).im = (u : R) * x.im := rfl

@[simp] theorem unitFrameChange_symm_re (u : Rˣ) (w : R) (x : DoubleCover R w) :
    ((unitFrameChange u w).symm x).re = x.re := rfl

@[simp] theorem unitFrameChange_symm_im (u : Rˣ) (w : R) (x : DoubleCover R w) :
    ((unitFrameChange u w).symm x).im = (↑(u⁻¹) : R) * x.im := rfl

@[simp] theorem unitFrameChange_constant (u : Rˣ) (w r : R) :
    unitFrameChange u w (coverConstant (rescaledCoefficient u w) r) = coverConstant w r := by
  ext <;> simp

@[simp] theorem unitFrameChange_generator (u : Rˣ) (w : R) :
    unitFrameChange u w (coverGenerator (rescaledCoefficient u w)) =
      (u : R) • coverGenerator w := by
  ext <;> simp

theorem rescaled_generator_sq (u : Rˣ) (w : R) :
    ((u : R) • coverGenerator w) ^ 2 = coverConstant w (rescaledCoefficient u w) := by
  ext <;> simp [rescaledCoefficient, coverGenerator, coverConstant, pow_two] <;> ring

theorem unitFrameChange_identity (w : R) :
    unitFrameChange 1 w = coefficientTransport (rescaledCoefficient_one w) := by
  apply AlgEquiv.ext
  intro x
  ext <;> simp

/-- The parameter transport records the equality of the nested and combined
square coefficients; no dependent source algebra is silently identified. -/
theorem unitFrameChange_cocycle (u v : Rˣ) (w : R) :
    (unitFrameChange u (rescaledCoefficient v w)).trans (unitFrameChange v w) =
      (coefficientTransport (rescaledCoefficient_mul u v w)).trans
        (unitFrameChange (u * v) w) := by
  apply AlgEquiv.ext
  intro x
  ext <;> simp [mul_assoc, mul_comm, mul_left_comm]

theorem unitFrameChange_deck_compatible (u : Rˣ) (w : R)
    (x : DoubleCover R (rescaledCoefficient u w)) :
    unitFrameChange u w (coverInvolution (rescaledCoefficient u w) x) =
      coverInvolution w (unitFrameChange u w x) := by
  ext <;> simp

theorem unitFrameChange_differential_compatible (u : Rˣ) (w : R)
    (x : LocalDifferentialModule R (rescaledCoefficient u w)) :
    unitFrameChange u w (differentialInvolution (rescaledCoefficient u w) x) =
      differentialInvolution w (unitFrameChange u w x) := by
  ext <;> simp

theorem unitFrameChange_invariant_coefficient (u : Rˣ) (w a : R) :
    unitFrameChange u w (invariantDifferentialCoefficient (rescaledCoefficient u w) a) =
      invariantDifferentialCoefficient w ((u : R) * a) := by
  ext <;> simp [invariantDifferentialCoefficient]

/-- Compatibility of the actual invariant-coefficient products under a
change of square-root frame. This does not choose a geometric differential
frame on either patch. -/
theorem unitFrameChange_invariant_product (u : Rˣ) (w a b : R) :
    invariantDifferentialCoefficient w ((u : R) * a) *
        invariantDifferentialCoefficient w ((u : R) * b) =
      coverConstant w (rescaledCoefficient u w * (a * b)) := by
  rw [invariantDifferentialCoefficient_product]
  congr 1
  unfold rescaledCoefficient
  ring

def coefficientTransitionMatrix (u : Rˣ) : Matrix (Fin 2) (Fin 2) R :=
  !![1, 0; 0, (u : R)]

theorem coefficientTransitionMatrix_coordinates (u : Rˣ) (w : R)
    (x : DoubleCover R (rescaledCoefficient u w)) :
    ![(unitFrameChange u w x).re, (unitFrameChange u w x).im] =
      coefficientTransitionMatrix u *ᵥ ![x.re, x.im] := by
  ext i
  fin_cases i <;> simp [coefficientTransitionMatrix, Matrix.mulVec, dotProduct]

/-- This matrix is derived from the actual module bases, rather than being
defined as an unrelated diagonal certificate. -/
theorem unitFrameChange_toMatrix (u : Rˣ) (w : R) :
    LinearMap.toMatrix (coverBasis (rescaledCoefficient u w)) (coverBasis w)
      (unitFrameChange u w).toLinearMap = coefficientTransitionMatrix u := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  fin_cases i <;> fin_cases j <;>
    simp [coverBasis_zero, coverBasis_one, coverBasis_repr,
      coefficientTransitionMatrix, coverGenerator, QuadraticAlgebra.re_one,
      QuadraticAlgebra.im_one]

theorem coefficientTransitionMatrix_det (u : Rˣ) :
    Matrix.det (coefficientTransitionMatrix u) = (u : R) := by
  simp [coefficientTransitionMatrix, Matrix.det_fin_two]

theorem unitFrameChange_basis_det (u : Rˣ) (w : R) :
    Matrix.det (LinearMap.toMatrix (coverBasis (rescaledCoefficient u w)) (coverBasis w)
      (unitFrameChange u w).toLinearMap) = (u : R) := by
  rw [unitFrameChange_toMatrix, coefficientTransitionMatrix_det]

theorem coefficientTransitionMatrix_det_isUnit (u : Rˣ) :
    IsUnit (Matrix.det (coefficientTransitionMatrix u)) := by
  rw [coefficientTransitionMatrix_det]
  exact u.isUnit

theorem coefficientTransitionMatrix_mul (u v : Rˣ) :
    coefficientTransitionMatrix u * coefficientTransitionMatrix v =
      coefficientTransitionMatrix (u * v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coefficientTransitionMatrix, Matrix.mul_apply, Fin.sum_univ_two]

theorem coefficientTransitionMatrix_inverse (u : Rˣ) :
    coefficientTransitionMatrix u * coefficientTransitionMatrix u⁻¹ = 1 := by
  rw [coefficientTransitionMatrix_mul]
  simp [coefficientTransitionMatrix, Matrix.one_fin_two]

end ArithCoh.Parshin.PrymCanonicalCover
