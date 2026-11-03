import RequestProject.Parshin.PicardTheoremBFromStableModel.SymmetricProducts
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Transport the six actual symmetric products to an actual target module.
The product identities are hypotheses; geometric construction of the target
pushforward and its reduction is not asserted here. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardTheoremBFromStableModel
variable {R E F : Type*} [CommRing R] [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module R F]

def petriWeights (s : R) : Fin 6 → R := ![1,1,1,1,s,s]

/-- Once the products have been identified in the lifted target basis, the
Petri matrix follows in the actual symmetric-product basis. -/
theorem actual_petri_matrix (s : R) (b : Module.Basis (Fin 3) R E)
    (B : Module.Basis (Fin 6) R F)
    (μ : SymmetricQuadratics b →ₗ[R] F)
    (hμ : ∀ i, μ (symmetricQuadraticBasis b i) = petriWeights s i • B i) :
    LinearMap.toMatrix (symmetricQuadraticBasis b) B μ =
      Matrix.diagonal (petriWeights s) := by
  ext i j
  by_cases hij : i=j
  · subst j; simp [LinearMap.toMatrix_apply, hμ, Matrix.diagonal_apply, Finsupp.single_apply]
  · simp [LinearMap.toMatrix_apply, hμ, Matrix.diagonal_apply, Finsupp.single_apply,hij,Ne.symm hij]

theorem actual_petri_determinant (s : R) (b : Module.Basis (Fin 3) R E)
    (B : Module.Basis (Fin 6) R F)
    (μ : SymmetricQuadratics b →ₗ[R] F)
    (hμ : ∀ i, μ (symmetricQuadraticBasis b i) = petriWeights s i • B i) :
    (LinearMap.toMatrix (symmetricQuadraticBasis b) B μ).det = s^2 := by
  rw [actual_petri_matrix s b B μ hμ, Matrix.det_diagonal]
  simp [petriWeights, Fin.prod_univ_succ, pow_two]
end ArithCoh.Parshin.PicardTheoremBFromStableModel
