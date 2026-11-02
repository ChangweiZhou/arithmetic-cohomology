module

public import RequestProject.SerreLambda.ExtEquationChangeOrientation
public import RequestProject.RelativeCanonical.ExteriorFrameTransition

/-!
# The actual equation-comparison map induced by a coefficient matrix

The arbitrary matrix acts on degree-one coordinate vectors by its rows. Its
exterior powers are transported through the proved adapter of the existing
equation resolution. The differential square and determinant top action are
proved for this concrete map, with no invertibility requirement.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.SerreLambda.ExtEquationChange

open ArithCoh.RelativeCanonical

variable {B : Type*} [CommRing B] {n : ℕ}

/-- The i-th coordinate vector is sent to the i-th row of the equation
coefficient matrix, so the column-convention linear matrix is its transpose. -/
def matrixCoordinateMap (a : Matrix (Fin n) (Fin n) B) :
    (Fin n → B) →ₗ[B] (Fin n → B) := Matrix.toLin' a.transpose

@[simp] theorem matrixCoordinateMap_basis (a : Matrix (Fin n) (Fin n) B) (i : Fin n) :
    matrixCoordinateMap a (Pi.basisFun B (Fin n) i) = fun j => a i j := by
  simp [matrixCoordinateMap, Matrix.toLin'_apply, Pi.basisFun_apply,
    Matrix.mulVec_single_one, Matrix.col]

@[simp] theorem matrixCoordinateMap_matrix (a : Matrix (Fin n) (Fin n) B) :
    LinearMap.toMatrix (Pi.basisFun B (Fin n)) (Pi.basisFun B (Fin n))
      (matrixCoordinateMap a) = a.transpose := by
  simp [matrixCoordinateMap]

theorem equationFunctional_matrix (f g : Fin n → B)
    (a : Matrix (Fin n) (Fin n) B) (ha : ∀ i, g i = ∑ j, a i j * f j) :
    (equationFunctional f).comp (matrixCoordinateMap a) = equationFunctional g := by
  ext v
  simp only [LinearMap.comp_apply, equationFunctional_apply, matrixCoordinateMap,
    Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [ha i, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- The comparison map on the original equation terms. -/
def equationComparison (a : Matrix (Fin n) (Fin n) B) (q : ℕ) :
    EquationTerm B n q →ₗ[B] EquationTerm B n q :=
  (equationExteriorEquiv B n q).symm.toLinearMap.comp
    ((exteriorPower.map q (matrixCoordinateMap a)).comp
      (equationExteriorEquiv B n q).toLinearMap)

@[simp] theorem equationComparison_transport (a : Matrix (Fin n) (Fin n) B) (q : ℕ)
    (x : EquationTerm B n q) :
    equationExteriorEquiv B n q (equationComparison a q x) =
      exteriorPower.map q (matrixCoordinateMap a) (equationExteriorEquiv B n q x) := by
  simp [equationComparison]

@[simp] theorem equationComparison_transport_coe (a : Matrix (Fin n) (Fin n) B) (q : ℕ)
    (x : EquationTerm B n q) :
    (equationExteriorEquiv B n q (equationComparison a q x) : ExteriorAlgebra B (Fin n → B)) =
      ExteriorAlgebra.map (matrixCoordinateMap a) (equationExteriorEquiv B n q x) := by
  rw [equationComparison_transport, exteriorMap_coe]

/-- Degree zero is the actual identity, so the comparison respects the
ordinary quotient augmentation once the equation-ideal inclusion is used. -/
@[simp] theorem equationComparison_zero (a : Matrix (Fin n) (Fin n) B) :
    equationComparison a 0 = LinearMap.id := by
  ext x
  apply (equationExteriorEquiv B n 0).injective
  apply Subtype.ext
  rw [equationComparison_transport_coe, equationExteriorEquiv_zero_coe,
    equationExteriorEquiv_zero_coe]
  exact AlgHom.commutes _ _

/-- The concrete arbitrary-matrix comparison commutes with the existing
signed equation differentials in every degree. -/
theorem equationComparison_differential (f g : Fin n → B)
    (a : Matrix (Fin n) (Fin n) B) (ha : ∀ i, g i = ∑ j, a i j * f j) (q : ℕ) :
    (equationDifferential f q).comp (equationComparison a (q + 1)) =
      (equationComparison a q).comp (equationDifferential g q) := by
  ext x
  apply (equationExteriorEquiv B n q).injective
  apply Subtype.ext
  change (equationExteriorEquiv B n q
    (equationDifferential f q (equationComparison a (q + 1) x)) :
      ExteriorAlgebra B (Fin n → B)) = _
  rw [equationExteriorEquiv_differential, equationComparison_transport_coe,
    exteriorContract_map, equationFunctional_matrix f g a ha,
    ← equationExteriorEquiv_differential, LinearMap.comp_apply,
    equationComparison_transport_coe]

/-- The actual exterior-power matrix map acts by its determinant on every
top vector. This uses the existing ordered determinant-frame API. -/
theorem equationComparison_top (a : Matrix (Fin n) (Fin n) B)
    (x : EquationTerm B n n) : equationComparison a n x = a.det • x := by
  apply (equationExteriorEquiv B n n).injective
  rw [equationComparison_transport, map_smul]
  apply (determinantFrame (Pi.basisFun B (Fin n))).injective
  rw [determinantFrame_map, map_smul, matrixCoordinateMap_matrix, Matrix.det_transpose]
  rfl

/-- Determinant action on the original normalized top equation generator. -/
theorem equationComparison_topGenerator (a : Matrix (Fin n) (Fin n) B) :
    equationComparison a n (equationTopGenerator B n) =
      a.det • equationTopGenerator B n := equationComparison_top a _

end ArithCoh.SerreLambda.ExtEquationChange
