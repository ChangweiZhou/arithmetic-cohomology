import RequestProject.Archimedean.ComplexFibrePrincipalCartierNorm
import RequestProject.RelativeCanonical.CartierPointInclusionCoordinates

/-! Literal original ideal-inclusion formula in the retained principal
analytic chart, and its reciprocal-coefficient norm ratio off the equation's zero. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
local instance principalCartierInclusionSectionAlgebra (W : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ) (W : (complexFibre C σ).Opens)
  (i : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
  (a : ComplexFibreChartSectionRing C σ hSmooth p)
  (hW : W = (complexFibre C σ).basicOpen a)
  (r : ComplexFibreAffinePoint C σ W)


variable (I : (complexFibre C σ).IdealSheafData)
  (t : ComplexFibreOpenSectionRing C σ W)
  (ht : t ∈ nonZeroDivisors (ComplexFibreOpenSectionRing C σ W))
  (hI : I.ideal (complexFibrePrincipalCartierOpen C σ hSmooth p W a hW) = Ideal.span {t})
  (z : ℂ)
  (v : GeometricComplexPointFibre I.toModules
    (complexFibrePrincipalCartierPoint C σ hSmooth p W i a hW r z))

/-- The canonical ideal inclusion is evaluated by the literal principal-chart map. -/
theorem complexFibrePrincipalCartierInclusion_eq :
    cartierGeometricPointInclusion I
      (complexFibrePrincipalCartierPoint C σ hSmooth p W i a hW r z) v =
    complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r z t *
      cartierGeometricPointCoordinates I
        (complexFibrePrincipalCartierOpen C σ hSmooth p W a hW) t ht hI
        (complexFibrePrincipalCartierPoint C σ hSmooth p W i a hW r z)
        (complexFibrePrincipalCartierPoint_range C σ hSmooth p W i a hW r z) v := by
  rw [cartierGeometricPointInclusion_eq_evaluation
    (complexFibrePrincipalCartierOpen C σ hSmooth p W a hW)
    (complexFibrePrincipalCartierPoint C σ hSmooth p W i a hW r z)
    (complexFibrePrincipalCartierPoint_range C σ hSmooth p W i a hW r z) I t ht hI v,
    complexFibrePrincipalCartierPoint_evaluation]

/-- Away from the actual equation's zero, the intrinsic inclusion formula
is exactly the already constructed Cartier frame norm. -/
theorem complexFibrePrincipalCartierFrameNorm_eq_inclusion_ratio
    (R : ℂ → ℂ) (ξ : ℂ)
    (hne : complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r z t ≠ 0) :
    complexFibrePrincipalCartierFrameNorm C σ hSmooth p W i a hW r I t ht hI R ξ z v =
    ‖cartierGeometricPointInclusion I
      (complexFibrePrincipalCartierPoint C σ hSmooth p W i a hW r z) v‖ /
    (‖complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r z t‖ *
      chartCartierGreenNormCoefficient R
        (dslope (fun w => complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r w t) ξ) z) := by
  rw [complexFibrePrincipalCartierInclusion_eq, norm_mul]
  exact (mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hne)).symm

end ArithCoh.Archimedean
