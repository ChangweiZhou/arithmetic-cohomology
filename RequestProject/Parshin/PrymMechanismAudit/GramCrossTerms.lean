import RequestProject.Parshin.PrymIndependent.WeightedGram
set_option autoImplicit false
noncomputable section
open scoped ComplexOrder
namespace ArithCoh.Parshin.PrymMechanismAudit
open PrymIndependent

/-- A genuine non-diagonal positive source cometric. -/
def crossCometric : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 1/2; 1/2, 5/4]

def crossFactor : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 1/2, 1]

theorem cross_factor_identity : crossCometric=crossFactor*crossFactor.conjTranspose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [crossCometric, crossFactor, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_succ, map_ofNat]

theorem cross_cometric_positive : crossCometric.PosDef := by
  rw [cross_factor_identity]
  apply Matrix.PosDef.mul_conjTranspose_self
  apply Matrix.vecMul_injective_iff_isUnit.mpr
  apply (Matrix.isUnit_iff_isUnit_det crossFactor).mpr
  norm_num [crossFactor, Matrix.det_fin_two]

/-- The general Gram determinant contains cross terms, even for a positive
cometric; taking just its diagonal weights loses them. -/
theorem off_diagonal_gram_mass :
    (sourceCometricGram redundantPresentationC crossCometric).det.re=13/4 := by
  norm_num [sourceCometricGram, redundantPresentationC, crossCometric,
    Matrix.det_unique, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]

theorem diagonal_only_minor_mass :
    weightedMinorMass redundantPresentationC (fun j => (crossCometric j j).re)=9/4 := by
  rw [← real_weighted_gram_determinant]
  norm_num [sourceCometricGram, redundantPresentationC, crossCometric, diagonalCometric,
    Matrix.det_unique, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
    Matrix.diagonal_apply]

theorem diagonal_weights_insufficient : crossCometric.PosDef ∧
    (sourceCometricGram redundantPresentationC crossCometric).det.re ≠
      weightedMinorMass redundantPresentationC (fun j => (crossCometric j j).re) := by
  refine ⟨cross_cometric_positive, ?_⟩
  rw [off_diagonal_gram_mass, diagonal_only_minor_mass]
  norm_num

end ArithCoh.Parshin.PrymMechanismAudit
