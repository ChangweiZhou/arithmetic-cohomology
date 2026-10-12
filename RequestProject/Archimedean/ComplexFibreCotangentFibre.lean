import RequestProject.Archimedean.ComplexFibrePrincipalKaehlerBasis
import RequestProject.Archimedean.ScalarExtensionRankOne

/-! Actual cotangent fibres of the smooth complex curve. Scalar extension
uses its genuine point evaluation, and the resulting linear equivalence
is the derivative evaluator already constructed on the retained chart.
The principal refinement and rank-one basis are obtained from the original
curve and point; no cotangent-frame or Jacobian equality is a premise. -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves
open ArithCoh.Archimedean.AffineSchemePoint
open scoped TensorProduct

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local instance cotangentFibreSectionAlgebra (W : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ) (W : (complexFibre C σ).Opens)
  (i : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
  (a : ComplexFibreChartSectionRing C σ hSmooth p)
  (hW : W = (complexFibre C σ).basicOpen a)
  (r : ComplexFibreAffinePoint C σ W)

/-- Scalar extension is along the actual inverse-chart point evaluation. -/
def complexFibrePrincipalCotangentPointAlgebra (z : ℂ) :
    Algebra (ComplexFibreOpenSectionRing C σ W) ℂ :=
  (complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r z).toRingHom.toAlgebra

/-- The genuine Kähler evaluator extended to the complex cotangent fibre. -/
def complexFibrePrincipalCotangentEvaluation (z : ℂ)
    (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target) :
    letI := complexFibrePrincipalCotangentPointAlgebra C σ hSmooth p W i a hW r z
    (ℂ ⊗[ComplexFibreOpenSectionRing C σ W]
      (KaehlerDifferential ℂ (ComplexFibreOpenSectionRing C σ W))) →ₗ[ℂ] ℂ := by
  letI := complexFibrePrincipalCotangentPointAlgebra C σ hSmooth p W i a hW r z
  exact (complexFibrePrincipalChartKaehlerEvaluation C σ hSmooth p W i a hW r z hz).liftBaseChange ℂ

/-- The original coordinate is an explicit normalized vector of the fibre. -/
theorem complexFibrePrincipalCotangentEvaluation_coordinate (z : ℂ)
    (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target) :
    letI := complexFibrePrincipalCotangentPointAlgebra C σ hSmooth p W i a hW r z
    complexFibrePrincipalCotangentEvaluation C σ hSmooth p W i a hW r z hz
      (1 ⊗ₜ[ComplexFibreOpenSectionRing C σ W]
        KaehlerDifferential.D ℂ (ComplexFibreOpenSectionRing C σ W)
          (affineSectionRestriction i (complexFibreChosenChart C σ hSmooth p).coordinate)) = 1 := by
  letI := complexFibrePrincipalCotangentPointAlgebra C σ hSmooth p W i a hW r z
  change (complexFibrePrincipalChartKaehlerEvaluation C σ hSmooth p W i a hW r z hz).liftBaseChange ℂ _ = 1
  rw [LinearMap.liftBaseChange_one_tmul]
  exact complexFibrePrincipalChartKaehlerEvaluation_coordinate C σ hSmooth p W i a hW r z hz

/-- The actual scalar-extended fibre has dimension one whenever its algebraic
basis has been constructed. -/
theorem complexFibrePrincipalCotangent_finrank
    (b : Module.Basis (Fin 1) (ComplexFibreOpenSectionRing C σ W)
      (KaehlerDifferential ℂ (ComplexFibreOpenSectionRing C σ W))) (z : ℂ) :
    letI := complexFibrePrincipalCotangentPointAlgebra C σ hSmooth p W i a hW r z
    Module.finrank ℂ (ℂ ⊗[ComplexFibreOpenSectionRing C σ W]
      (KaehlerDifferential ℂ (ComplexFibreOpenSectionRing C σ W))) = 1 := by
  letI := complexFibrePrincipalCotangentPointAlgebra C σ hSmooth p W i a hW r z
  exact scalarExtension_finrank_one b

/-- The normalized actual evaluator is bijective on the rank-one fibre. -/
def complexFibrePrincipalCotangentEquiv
    (b : Module.Basis (Fin 1) (ComplexFibreOpenSectionRing C σ W)
      (KaehlerDifferential ℂ (ComplexFibreOpenSectionRing C σ W)))
    (z : ℂ) (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target) :
    letI := complexFibrePrincipalCotangentPointAlgebra C σ hSmooth p W i a hW r z
    (ℂ ⊗[ComplexFibreOpenSectionRing C σ W]
      (KaehlerDifferential ℂ (ComplexFibreOpenSectionRing C σ W))) ≃ₗ[ℂ] ℂ := by
  letI := complexFibrePrincipalCotangentPointAlgebra C σ hSmooth p W i a hW r z
  exact scalarExtensionNormalizedEquiv b
    (complexFibrePrincipalChartKaehlerEvaluation C σ hSmooth p W i a hW r z hz)
    (KaehlerDifferential.D ℂ (ComplexFibreOpenSectionRing C σ W)
      (affineSectionRestriction i (complexFibreChosenChart C σ hSmooth p).coordinate))
    (complexFibrePrincipalChartKaehlerEvaluation_coordinate C σ hSmooth p W i a hW r z hz)

theorem complexFibrePrincipalCotangentEquiv_toLinearMap
    (b : Module.Basis (Fin 1) (ComplexFibreOpenSectionRing C σ W)
      (KaehlerDifferential ℂ (ComplexFibreOpenSectionRing C σ W)))
    (z : ℂ) (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target) :
    letI := complexFibrePrincipalCotangentPointAlgebra C σ hSmooth p W i a hW r z
    (complexFibrePrincipalCotangentEquiv C σ hSmooth p W i a hW r b z hz).toLinearMap =
      complexFibrePrincipalCotangentEvaluation C σ hSmooth p W i a hW r z hz := rfl

/-- Original-premises endpoint: a constructed principal restriction at the
same genuine point, and the actual normalized cotangent-fibre equivalence. -/
theorem complexFibreChosenChart_exists_cotangentFibreEquiv :
    ∃ (a : ComplexFibreChartSectionRing C σ hSmooth p)
      (r : ComplexFibreAffinePoint C σ ((complexFibre C σ).basicOpen a)),
      mapOfLE (complexFibreMap C σ) ((complexFibre C σ).basicOpen_le a) r =
        (complexFibreChosenChart C σ hSmooth p).center ∧
      ∃ (hz : (0 : ℂ) ∈ (complexFibrePrincipalChart C σ hSmooth p
        ((complexFibre C σ).basicOpen a) ((complexFibre C σ).basicOpen_le a) a rfl r).target),
      letI := complexFibrePrincipalCotangentPointAlgebra C σ hSmooth p
        ((complexFibre C σ).basicOpen a) ((complexFibre C σ).basicOpen_le a) a rfl r 0
      ∃ E : (ℂ ⊗[ComplexFibreOpenSectionRing C σ ((complexFibre C σ).basicOpen a)]
          (KaehlerDifferential ℂ
            (ComplexFibreOpenSectionRing C σ ((complexFibre C σ).basicOpen a)))) ≃ₗ[ℂ] ℂ,
        E.toLinearMap = complexFibrePrincipalCotangentEvaluation C σ hSmooth p
          ((complexFibre C σ).basicOpen a) ((complexFibre C σ).basicOpen_le a) a rfl r 0 hz ∧
        E (1 ⊗ₜ[ComplexFibreOpenSectionRing C σ ((complexFibre C σ).basicOpen a)]
          KaehlerDifferential.D ℂ
            (ComplexFibreOpenSectionRing C σ ((complexFibre C σ).basicOpen a))
            (affineSectionRestriction ((complexFibre C σ).basicOpen_le a)
              (complexFibreChosenChart C σ hSmooth p).coordinate)) = 1 ∧
        Module.finrank ℂ (ℂ ⊗[ComplexFibreOpenSectionRing C σ ((complexFibre C σ).basicOpen a)]
          (KaehlerDifferential ℂ
            (ComplexFibreOpenSectionRing C σ ((complexFibre C σ).basicOpen a)))) = 1 := by
  obtain ⟨a, r, hr, ⟨b⟩⟩ :=
    complexFibreChosenChart_exists_principalKaehlerBasis C σ hSmooth p
  let d := complexFibrePrincipalChart C σ hSmooth p
    ((complexFibre C σ).basicOpen a) ((complexFibre C σ).basicOpen_le a) a rfl r
  have hs : r ∈ d.source := by
    change r ∈ Set.univ ∧ mapOfLE (complexFibreMap C σ)
      ((complexFibre C σ).basicOpen_le a) r ∈
        (complexFibreChosenChart C σ hSmooth p).chart.source
    refine ⟨Set.mem_univ _, ?_⟩
    rw [hr]
    exact (complexFibreChosenChart C σ hSmooth p).mem_source
  have hd : d r = 0 := by
    change (complexFibreChosenChart C σ hSmooth p).chart
      (mapOfLE (complexFibreMap C σ) ((complexFibre C σ).basicOpen_le a) r) = 0
    rw [hr]
    exact (complexFibreChosenChart C σ hSmooth p).map_center
  have hz : (0 : ℂ) ∈ d.target := hd ▸ d.map_source hs
  refine ⟨a, r, hr, hz, ?_⟩
  letI := complexFibrePrincipalCotangentPointAlgebra C σ hSmooth p
    ((complexFibre C σ).basicOpen a) ((complexFibre C σ).basicOpen_le a) a rfl r 0
  refine ⟨complexFibrePrincipalCotangentEquiv C σ hSmooth p
    ((complexFibre C σ).basicOpen a) ((complexFibre C σ).basicOpen_le a) a rfl r b 0 hz,
    rfl, ?_, ?_⟩
  · exact complexFibrePrincipalCotangentEvaluation_coordinate C σ hSmooth p
      ((complexFibre C σ).basicOpen a) ((complexFibre C σ).basicOpen_le a) a rfl r 0 hz
  · exact complexFibrePrincipalCotangent_finrank C σ hSmooth p
      ((complexFibre C σ).basicOpen a) ((complexFibre C σ).basicOpen_le a) a rfl r b 0

end ArithCoh.Archimedean
