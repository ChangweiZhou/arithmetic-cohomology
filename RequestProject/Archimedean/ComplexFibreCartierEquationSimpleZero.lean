import RequestProject.Archimedean.ComplexFibrePrincipalChartKaehlerEvaluation
import RequestProject.Archimedean.ChartSimpleParameterFactor
import RequestProject.Archimedean.PointDerivationPrincipalKernel

/-! The actual point-ideal equation supplies the analytic simple zero,
without an extra cotangent-spanning or derivative-nonzero assumption. -/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter
open ArithCoh.Curves
open scoped Topology TensorProduct

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local instance cartierEquationSectionAlgebra (W : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ) (W : (complexFibre C σ).Opens)
  (i : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
  (a : ComplexFibreChartSectionRing C σ hSmooth p)
  (hW : W = (complexFibre C σ).basicOpen a)
  (r : ComplexFibreAffinePoint C σ W)
  (z : ℂ) (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)

include hz

/-- A literal generator of the actual evaluation kernel has nonzero analytic
first derivative, by the normalized original point derivation. -/
theorem complexFibrePrincipalChart_deriv_ne_zero_of_point_ideal
    (t : ComplexFibreOpenSectionRing C σ W)
    (hker : RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r z).toRingHom =
        Ideal.span {t}) :
    deriv (fun w => complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r w t) z ≠ 0 := by
  letI := complexFibrePrincipalChartPointModule C σ hSmooth p W i a hW r z
  exact pointDerivation_ne_zero_on_principal_kernel
    (complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r z) t
    (affineSectionRestriction i (complexFibreChosenChart C σ hSmooth p).coordinate) hker
    (complexFibrePrincipalChartPointDerivation C σ hSmooth p W i a hW r z hz)
    (by
      have hc := complexFibrePrincipalChartKaehlerEvaluation_coordinate C σ hSmooth p W i a hW r z hz
      rw [complexFibrePrincipalChartKaehlerEvaluation_D] at hc
      exact hc)

/-- The Green Cartier-frame denominator is the produced analytic unit of
this original local equation, with no analytic nonvanishing input. -/
theorem complexFibrePrincipalChart_point_ideal_factor
    (t : ComplexFibreOpenSectionRing C σ W)
    (hker : RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r z).toRingHom =
        Ideal.span {t}) :
    let f := fun w => complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r w t
    AnalyticAt ℂ (dslope f z) z ∧ dslope f z z ≠ 0 ∧
      (∀ w, f w = (w - z) * dslope f z w) ∧
      ∀ᶠ w in 𝓝 z, dslope f z w ≠ 0 := by
  have ht : complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r z t = 0 := by
    change t ∈ RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r z).toRingHom
    rw [hker]
    exact Ideal.subset_span (Set.mem_singleton t)
  exact analytic_simpleParameter_factor
    (complexFibrePrincipalChartEvaluationAlgHom_analytic C σ hSmooth p W i a hW r t z hz)
    ht (complexFibrePrincipalChart_deriv_ne_zero_of_point_ideal C σ hSmooth p W i a hW r z hz t hker)

end ArithCoh.Archimedean
