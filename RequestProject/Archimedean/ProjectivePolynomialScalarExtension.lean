import RequestProject.Archimedean.ProjectiveOriginalScalarPolynomialEquiv
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! The actual projective chart polynomial algebra after extension of the
original coefficient ring. The equivalence is linear over the new base and
keeps the original coordinate sections as the literal polynomial variables. -/

noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped TensorProduct
namespace ArithCoh.Projective

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (N : ℕ)

def projectiveChartScalarExtensionEquiv (i : Fin (N + 1)) :
    letI := (structureMap R N).sectionsAlgebra (standardOpen R N i)
    S ⊗[R] Γ(space R N, standardOpen R N i) ≃ₐ[S]
      MvPolynomial {j : Fin (N + 1) // j ≠ i} S := by
  letI := (structureMap R N).sectionsAlgebra (standardOpen R N i)
  exact (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S)
    (projectiveOriginalScalarPolynomialAlgEquiv R N i).symm).trans
      (MvPolynomial.algebraTensorAlgEquiv R S)

theorem projectiveChartScalarExtensionEquiv_coordinate (i : Fin (N + 1))
    (j : {j : Fin (N + 1) // j ≠ i}) :
    letI := (structureMap R N).sectionsAlgebra (standardOpen R N i)
    projectiveChartScalarExtensionEquiv R S N i
      (1 ⊗ₜ[R] coordinateSection R N i j.val) = MvPolynomial.X j := by
  letI := (structureMap R N).sectionsAlgebra (standardOpen R N i)
  rw [← projectiveOriginalScalarPolynomialAlgEquiv_X R N i j]
  simp [projectiveChartScalarExtensionEquiv]

end ArithCoh.Projective
