import FaltingsChiInsertion.RequestProject_Archimedean_ComplexPointInsertion_ExteriorExactRows
import FaltingsChiInsertion.RequestProject_Archimedean_ComplexPointInsertion_ExteriorContraction
noncomputable section
open scoped TensorProduct
open ArithCoh.FiniteHermitian
namespace ArithCoh.Archimedean.ComplexPointInsertion
end ArithCoh.Archimedean.ComplexPointInsertion
namespace ArithCoh.Archimedean.ComplexPointInsertion

section ActualImageInsertion
variable {A₀ B₀ Q A₁ B₁ : Type*}
  [AddCommGroup A₀] [Module ℂ A₀] [FiniteDimensional ℂ A₀]
  [AddCommGroup B₀] [Module ℂ B₀] [FiniteDimensional ℂ B₀]
  [AddCommGroup Q] [Module ℂ Q] [FiniteDimensional ℂ Q]
  [AddCommGroup A₁] [Module ℂ A₁] [FiniteDimensional ℂ A₁]
  [AddCommGroup B₁] [Module ℂ B₁] [FiniteDimensional ℂ B₁]

/-- The accepted five-term construction applied to the original four arrows.
The image subspaces and all three row maps are constructed here. -/
def imageFiveTermInsertion
    (f : A₀ →ₗ[ℂ] B₀) (q : B₀ →ₗ[ℂ] Q)
    (δ : Q →ₗ[ℂ] A₁) (h : A₁ →ₗ[ℂ] B₁)
    (hf : Function.Injective f) (h₀ : Function.Exact f q)
    (hQ : Function.Exact q δ) (h₁ : Function.Exact δ h)
    (hh : Function.Surjective h) :
    (CohomologyLine A₀ A₁ ⊗[ℂ] TopExterior Q) ≃ₗ[ℂ] CohomologyLine B₀ B₁ :=
  fiveTermExteriorMap (rowExterior (firstImageRow f q hf h₀))
    (rowExterior (middleImageRow q δ hQ)) (rowExterior (lastImageRow δ h h₁ hh))

end ActualImageInsertion

end ArithCoh.Archimedean.ComplexPointInsertion
