import RequestProject.Archimedean.ChartCartierGreenChange
import RequestProject.Archimedean.ComplexFibrePrincipalChartKaehlerEvaluation

/-! Literal Green coefficient covariance for actual original section evaluations
on a retained principal chart. Analytic differentiability comes from the chart. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
local instance principalGreenSectionAlgebra (W : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ) (W : (complexFibre C σ).Opens)
  (i : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
  (a : ComplexFibreChartSectionRing C σ hSmooth p)
  (hW : W = (complexFibre C σ).basicOpen a)
  (r : ComplexFibreAffinePoint C σ W)

/-- The actual principal-chart evaluation respects equation changes at the pole. -/
theorem complexFibrePrincipalGreenNormCoefficient_change
    (R : ℂ → ℂ) (ξ : ℂ)
    (hξ : ξ ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
    (t₁ t₂ u : ComplexFibreOpenSectionRing C σ W)
    (hu : t₂ = u * t₁)
    (ht : complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r ξ t₁ = 0)
    (z : ℂ) :
    chartCartierGreenNormCoefficient R
      (dslope (fun w => complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r w t₂) ξ) z =
    chartCartierGreenNormCoefficient R
      (dslope (fun w => complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r w t₁) ξ) z /
      ‖complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r z u‖ := by
  have heq : (fun w => complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r w t₂) =
      (fun w => complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r w u *
        complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r w t₁) := by
    funext w
    rw [hu, map_mul]
  rw [heq]
  exact chartCartierGreenNormCoefficient_change R
    (complexFibrePrincipalChartEvaluationAlgHom_analytic C σ hSmooth p W i a hW r t₁ ξ hξ).differentiableAt
    (complexFibrePrincipalChartEvaluationAlgHom_analytic C σ hSmooth p W i a hW r u ξ hξ).differentiableAt ht z

end ArithCoh.Archimedean
