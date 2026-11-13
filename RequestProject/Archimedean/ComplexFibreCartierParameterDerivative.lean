import RequestProject.Archimedean.ComplexFibreCotangentFibre
import RequestProject.Archimedean.ChartSimpleParameterFactor

/-! An original algebraic cotangent generator has a simple analytic zero.
The evaluator and its nonzero normalization are the actual retained chart
constructions. The algebraic spanning premise remains explicit until the
original Cartier equation is attached; no analytic derivative premise is used. -/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter
open ArithCoh.Curves
open scoped Topology TensorProduct

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local instance cartierParameterSectionAlgebra (W : (complexFibre C σ).Opens) :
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

/-- The original universal differential, in its actual point tensor fibre,
is evaluated to the literal derivative of the original section. -/
theorem complexFibrePrincipalCotangentEvaluation_D
    (t : ComplexFibreOpenSectionRing C σ W) :
    letI := complexFibrePrincipalCotangentPointAlgebra C σ hSmooth p W i a hW r z
    complexFibrePrincipalCotangentEvaluation C σ hSmooth p W i a hW r z hz
      ((1 : ℂ) ⊗ₜ[ComplexFibreOpenSectionRing C σ W]
        KaehlerDifferential.D ℂ (ComplexFibreOpenSectionRing C σ W) t) =
      deriv (fun w => complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r w t) z := by
  letI := complexFibrePrincipalCotangentPointAlgebra C σ hSmooth p W i a hW r z
  change (complexFibrePrincipalChartKaehlerEvaluation C σ hSmooth p W i a hW r z hz).liftBaseChange ℂ _ = _
  rw [LinearMap.liftBaseChange_one_tmul]
  exact complexFibrePrincipalChartKaehlerEvaluation_D C σ hSmooth p W i a hW r z hz t

/-- A genuine algebraic generator cannot have vanishing analytic derivative:
otherwise the actual evaluator vanishes on the entire fibre, contradicting
its proved value one on the retained coordinate differential. -/
theorem complexFibrePrincipalChart_deriv_ne_zero_of_cotangent_span
    (t : ComplexFibreOpenSectionRing C σ W) :
    letI := complexFibrePrincipalCotangentPointAlgebra C σ hSmooth p W i a hW r z
    Submodule.span ℂ {(1 : ℂ) ⊗ₜ[ComplexFibreOpenSectionRing C σ W]
      KaehlerDifferential.D ℂ (ComplexFibreOpenSectionRing C σ W) t} = ⊤ →
      deriv (fun w => complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r w t) z ≠ 0 := by
  letI := complexFibrePrincipalCotangentPointAlgebra C σ hSmooth p W i a hW r z
  intro hspan hzero
  let E := complexFibrePrincipalCotangentEvaluation C σ hSmooth p W i a hW r z hz
  have hker : Submodule.span ℂ {(1 : ℂ) ⊗ₜ[ComplexFibreOpenSectionRing C σ W]
      KaehlerDifferential.D ℂ (ComplexFibreOpenSectionRing C σ W) t} ≤ E.ker := by
    apply Submodule.span_le.mpr
    intro v hv
    have hv' : v = (1 : ℂ) ⊗ₜ[ComplexFibreOpenSectionRing C σ W]
        KaehlerDifferential.D ℂ (ComplexFibreOpenSectionRing C σ W) t := Set.mem_singleton_iff.mp hv
    subst v
    change E _ = 0
    rw [complexFibrePrincipalCotangentEvaluation_D C σ hSmooth p W i a hW r z hz t]
    exact hzero
  rw [hspan] at hker
  have hc := hker (Submodule.mem_top (x :=
    ((1 : ℂ) ⊗ₜ[ComplexFibreOpenSectionRing C σ W]
      KaehlerDifferential.D ℂ (ComplexFibreOpenSectionRing C σ W)
        (affineSectionRestriction i (complexFibreChosenChart C σ hSmooth p).coordinate))))
  change E _ = 0 at hc
  rw [complexFibrePrincipalCotangentEvaluation_coordinate C σ hSmooth p W i a hW r z hz] at hc
  exact one_ne_zero hc

/-- The original section's analytic expression factors by the actual chart
parameter and a produced holomorphic unit, including its derivative value.
This is the precise local analytic bridge used for the Cartier Green weight. -/
theorem complexFibrePrincipalChart_simpleParameter_factor
    (t : ComplexFibreOpenSectionRing C σ W)
    (ht : complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r z t = 0) :
    letI := complexFibrePrincipalCotangentPointAlgebra C σ hSmooth p W i a hW r z
    Submodule.span ℂ {(1 : ℂ) ⊗ₜ[ComplexFibreOpenSectionRing C σ W]
      KaehlerDifferential.D ℂ (ComplexFibreOpenSectionRing C σ W) t} = ⊤ →
    let f := fun w => complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r w t
    AnalyticAt ℂ (dslope f z) z ∧ dslope f z z ≠ 0 ∧
      (∀ w, f w = (w - z) * dslope f z w) ∧
      ∀ᶠ w in 𝓝 z, dslope f z w ≠ 0 := by
  letI := complexFibrePrincipalCotangentPointAlgebra C σ hSmooth p W i a hW r z
  intro hspan
  exact analytic_simpleParameter_factor
    (complexFibrePrincipalChartEvaluationAlgHom_analytic C σ hSmooth p W i a hW r t z hz)
    ht (complexFibrePrincipalChart_deriv_ne_zero_of_cotangent_span C σ hSmooth p W i a hW r z hz t hspan)

end ArithCoh.Archimedean
