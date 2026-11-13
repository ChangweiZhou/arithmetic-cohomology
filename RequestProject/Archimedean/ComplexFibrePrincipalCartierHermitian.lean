import RequestProject.Archimedean.ComplexFibrePrincipalCartierPositivity
import RequestProject.RelativeCanonical.GeometricFibreWeightedHermitian

/-! A positive Hermitian structure on the original pole-ideal point fibre.
Its norm is the literal local Green coefficient construction already proved
independent of the regular equation. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
local instance principalCartierHermitianSectionAlgebra (W : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ) (W : (complexFibre C σ).Opens)
  (i : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
  (a : ComplexFibreChartSectionRing C σ hSmooth p)
  (hW : W = (complexFibre C σ).basicOpen a)
  (r : ComplexFibreAffinePoint C σ W)



variable (ξ : ℂ) (hξ : ξ ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
  (t : ComplexFibreOpenSectionRing C σ W)
  (ht : t ∈ nonZeroDivisors (ComplexFibreOpenSectionRing C σ W))
  (hI : (complexFibrePrincipalCartierPoint C σ hSmooth p W i a hW r ξ).ker.ideal
    (complexFibrePrincipalCartierOpen C σ hSmooth p W a hW) = Ideal.span {t})
  (R : ℂ → ℂ)

/-- The underlying vector space is the actual ideal sheaf pulled back to its
original pole; no independently chosen scalar carrier replaces it. -/
def complexFibrePrincipalCartierPoleHermitianCore :
    InnerProductSpace.Core ℂ
      (GeometricComplexPointFibre
        (complexFibrePrincipalCartierPoint C σ hSmooth p W i a hW r ξ).ker.toModules
        (complexFibrePrincipalCartierPoint C σ hSmooth p W i a hW r ξ)) :=
  geometricFibreWeightedHermitianCore
    (complexFibrePrincipalCartierPoint C σ hSmooth p W i a hW r ξ).ker.toModules
    (complexFibrePrincipalCartierPoint C σ hSmooth p W i a hW r ξ)
    (cartierGeometricPointCoordinates
      (complexFibrePrincipalCartierPoint C σ hSmooth p W i a hW r ξ).ker
      (complexFibrePrincipalCartierOpen C σ hSmooth p W a hW) t ht hI
      (complexFibrePrincipalCartierPoint C σ hSmooth p W i a hW r ξ)
      (complexFibrePrincipalCartierPoint_range C σ hSmooth p W i a hW r ξ))
    (chartCartierGreenNormCoefficient R
      (dslope (fun w => complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r w t) ξ) ξ)
    (complexFibrePrincipalCartierNormCoefficient_pos C σ hSmooth p W i a hW r ξ hξ t hI R)

/-- The constructed Hermitian norm is exactly the original frame expression. -/
theorem complexFibrePrincipalCartierPoleHermitianCore_norm
    (v : GeometricComplexPointFibre
      (complexFibrePrincipalCartierPoint C σ hSmooth p W i a hW r ξ).ker.toModules
      (complexFibrePrincipalCartierPoint C σ hSmooth p W i a hW r ξ)) :
    letI := complexFibrePrincipalCartierPoleHermitianCore C σ hSmooth p W i a hW r ξ hξ t ht hI R
    letI : NormedAddCommGroup (GeometricComplexPointFibre
      (complexFibrePrincipalCartierPoint C σ hSmooth p W i a hW r ξ).ker.toModules
      (complexFibrePrincipalCartierPoint C σ hSmooth p W i a hW r ξ)) :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    ‖v‖ = complexFibrePrincipalCartierFrameNorm C σ hSmooth p W i a hW r _ t ht hI R ξ ξ v := by
  exact geometricFibreWeightedHermitianCore_norm _ _ _ _ _ v

end ArithCoh.Archimedean
