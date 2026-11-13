import RequestProject.Archimedean.ComplexFibrePrincipalCartierPole
import RequestProject.RelativeCanonical.GeometricFibreWeightedHermitian

/-! The regularized Hermitian structure on the actual original pole fibre.
The principal inverse at zero has already been proved to be the original
scheme-valued point. This attachment retains the original carrier throughout. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance originalPoleHermitianSectionAlgebra (W : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W
variable (p : ComplexRationalPoint C σ) (W : (complexFibre C σ).Opens)
  (i : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
  (a : ComplexFibreChartSectionRing C σ hSmooth p)
  (hW : W = (complexFibre C σ).basicOpen a)
  (r : ComplexFibreAffinePoint C σ W)
  (h0 : (0 : ℂ) ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
  (t : ComplexFibreOpenSectionRing C σ W)
  (ht : t ∈ nonZeroDivisors (ComplexFibreOpenSectionRing C σ W))
  (hI : p.val.ker.ideal (complexFibrePrincipalCartierOpen C σ hSmooth p W a hW) =
    Ideal.span {t})
  (R : ℂ → ℂ)

include h0 in
/-- The original point lies in the actual principal open. -/
theorem complexFibreOriginalPole_principal_range :
    Set.range p.val ⊆
      (complexFibrePrincipalCartierOpen C σ hSmooth p W a hW : Set (complexFibre C σ)) := by
  simpa only [complexFibrePrincipalCartierPoint_zero C σ hSmooth p W i a hW r h0] using
    complexFibrePrincipalCartierPoint_range C σ hSmooth p W i a hW r 0

include h0 hI in
/-- Positivity follows from the original ideal equation and the proved
nonzero derivative; it is not a metric premise. -/
theorem complexFibreOriginalPole_normCoefficient_pos :
    0 < chartCartierGreenNormCoefficient R
      (dslope (fun z => complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r z t) 0) 0 := by
  have hI0 : (complexFibrePrincipalCartierPoint C σ hSmooth p W i a hW r 0).ker.ideal
      (complexFibrePrincipalCartierOpen C σ hSmooth p W a hW) = Ideal.span {t} := by
    simpa only [complexFibrePrincipalCartierPoint_zero C σ hSmooth p W i a hW r h0] using hI
  exact complexFibrePrincipalCartierNormCoefficient_pos C σ hSmooth p W i a hW r 0 h0 t hI0 R

/-- The Hermitian core is on the original ideal pulled back at the original
pole, with its regularized frame norm. -/
def complexFibreOriginalPoleHermitianCore :
    InnerProductSpace.Core ℂ (GeometricComplexPointFibre p.val.ker.toModules p.val) :=
  geometricFibreWeightedHermitianCore p.val.ker.toModules p.val
    (cartierGeometricPointCoordinates p.val.ker
      (complexFibrePrincipalCartierOpen C σ hSmooth p W a hW) t ht hI p.val
      (complexFibreOriginalPole_principal_range C σ hSmooth p W i a hW r h0))
    (chartCartierGreenNormCoefficient R
      (dslope (fun z => complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r z t) 0) 0)
    (complexFibreOriginalPole_normCoefficient_pos C σ hSmooth p W i a hW r h0 t hI R)

/-- The literal original Cartier coordinate gives the norm on the original
pole fibre, with the actual evaluator's divided-difference denominator. -/
theorem complexFibreOriginalPoleHermitianCore_norm
    (v : GeometricComplexPointFibre p.val.ker.toModules p.val) :
    letI := complexFibreOriginalPoleHermitianCore C σ hSmooth p W i a hW r h0 t ht hI R
    letI : NormedAddCommGroup (GeometricComplexPointFibre p.val.ker.toModules p.val) :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    ‖v‖ = ‖cartierGeometricPointCoordinates p.val.ker
      (complexFibrePrincipalCartierOpen C σ hSmooth p W a hW) t ht hI p.val
      (complexFibreOriginalPole_principal_range C σ hSmooth p W i a hW r h0) v‖ /
      chartCartierGreenNormCoefficient R
        (dslope (fun z => complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r z t) 0) 0 := by
  exact geometricFibreWeightedHermitianCore_norm _ _ _ _ _ v

end ArithCoh.Archimedean
