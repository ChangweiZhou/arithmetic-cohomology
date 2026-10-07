module
public import RequestProject.Parshin.PrymMultiNode.MultiQuadratic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.PrymMultiNode

/-!
The matrix below is the scalar extension of the actual invariant inclusion
classified in MultiQuadratic. Its determinant is derived from its genuine
character monomial columns. The source character multiplicities or genus
three marginal census are separate inputs; no geometric chart construction
or determinant order is assumed.
-/

variable {A J : Type*} [CommRing A] [Fintype J] [DecidableEq J]
  (t₁ t₂ : A)

def firstMargin (χ : J → TwoCharacter) : ℕ :=
  (Finset.univ.filter (fun j => (χ j).1 = true)).card

def secondMargin (χ : J → TwoCharacter) : ℕ :=
  (Finset.univ.filter (fun j => (χ j).2 = true)).card

/-- Coordinate matrix of the B-linear extension of the actual invariant
generators, before any determinant calculation. -/
def twoNodeAdjunctionMatrix (χ : J → TwoCharacter) :
    Matrix J J (TwoNodeAlgebra t₁ t₂) :=
  Matrix.diagonal (fun j => characterMonomial t₁ t₂ (χ j))

def twoNodeCoordinateAdjunction (χ : J → TwoCharacter) :
    (J → TwoNodeAlgebra t₁ t₂) →ₗ[TwoNodeAlgebra t₁ t₂]
      (J → TwoNodeAlgebra t₁ t₂) :=
  (twoNodeAdjunctionMatrix t₁ t₂ χ).mulVecLin

variable [Invertible (2 : A)]

/-- This B-linear map restricts to the inclusion of the complete simultaneous
invariant module. Thus the following determinant belongs to that lattice. -/
theorem twoNodeAdjunction_invariant_inclusion (χ : J → TwoCharacter) (x : J → A) :
    twoNodeCoordinateAdjunction t₁ t₂ χ (fun j => baseCoefficient t₁ t₂ (x j)) =
      (framedInvariantCoordinates t₁ t₂ χ x).val := by
  funext j
  simp only [twoNodeCoordinateAdjunction, twoNodeAdjunctionMatrix,
    Matrix.mulVecLin_apply, Matrix.mulVec_diagonal]
  exact (framedInvariantCoordinates_inclusion t₁ t₂ χ x j).symm

omit [Invertible (2 : A)] in
theorem twoNodeAdjunction_determinant (χ : J → TwoCharacter) :
    (twoNodeAdjunctionMatrix t₁ t₂ χ).det =
      firstParameter t₁ t₂ ^ firstMargin χ *
        secondParameter t₁ t₂ ^ secondMargin χ := by
  simp only [twoNodeAdjunctionMatrix, Matrix.det_diagonal, characterMonomial,
    Finset.prod_mul_distrib]
  simp [Finset.prod_ite, firstMargin, secondMargin]

omit [Invertible (2 : A)] in
/-- Only the two marginal counts affect the determinant. Source character
assignments can be correlated or nonfaithful; the algebra action still has
both independent generators. This does not restrict the base action to a
diagonal μ₂, whose full invariant module would be different. -/
theorem twoNodeAdjunction_same_margins (χ ψ : J → TwoCharacter)
    (h₁ : firstMargin χ = firstMargin ψ) (h₂ : secondMargin χ = secondMargin ψ) :
    (twoNodeAdjunctionMatrix t₁ t₂ χ).det =
      (twoNodeAdjunctionMatrix t₁ t₂ ψ).det := by
  rw [twoNodeAdjunction_determinant, twoNodeAdjunction_determinant, h₁, h₂]

omit [Invertible (2 : A)] in
/-- The independently computed genus-three census enters here as the two
displayed marginal equalities. The exponent 24 is then a conclusion from
the two actual quadratic relations. -/
theorem genus_three_twoNodeAdjunction_determinant (χ : J → TwoCharacter)
    (h₁ : firstMargin χ = 48) (h₂ : secondMargin χ = 48) :
    (twoNodeAdjunctionMatrix t₁ t₂ χ).det =
      baseCoefficient t₁ t₂ (t₁ ^ 24 * t₂ ^ 24) := by
  rw [twoNodeAdjunction_determinant, h₁, h₂]
  change firstParameter t₁ t₂ ^ (2*24) * secondParameter t₁ t₂ ^ (2*24) = _
  rw [pow_mul, pow_mul, firstParameter_square, secondParameter_square]
  simp only [baseCoefficient_eq_algebraMap, ← map_pow, ← map_mul]

/-- Explicit source coordinates with arbitrary multiplicity dχ for each
of the four simultaneous characters. -/
abbrev CharacterMultiplicityIndex (d : TwoCharacter → ℕ) :=
  Σ χ : TwoCharacter, Fin (d χ)

omit [Invertible (2 : A)] in
theorem character_multiplicity_determinant (d : TwoCharacter → ℕ) :
    (twoNodeAdjunctionMatrix t₁ t₂
      (fun j : CharacterMultiplicityIndex d => j.1)).det =
        ∏ χ : TwoCharacter, characterMonomial t₁ t₂ χ ^ d χ := by
  simp [twoNodeAdjunctionMatrix, Matrix.det_diagonal, Fintype.prod_sigma]

end ArithCoh.Parshin.PrymMultiNode
