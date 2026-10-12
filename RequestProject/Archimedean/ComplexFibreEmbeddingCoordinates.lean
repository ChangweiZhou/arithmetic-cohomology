import RequestProject.Archimedean.ComplexProjectiveAmbientPolynomial
import RequestProject.Archimedean.AffineSectionPullback
import RequestProject.Archimedean.ComplexFibreCoordinatePolynomialExtension

/-! Literal coordinate compatibility for the original complex closed embedding.
Its actual section pullback, composed with the produced ambient polynomial
equivalence, is the independently defined curve coordinate presentation. -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Projective
namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local instance embeddingCoordinatesAmbientAlgebra (i : Fin (C.dimension + 1)) :
    Algebra ℂ Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i) :=
  affineSectionAlgebra (pullback.snd (structureMap (𝓞 K) C.dimension)
    (complexArithmeticBaseMap K σ)) (complexProjectiveAmbientChartOpen C σ i)
local instance embeddingCoordinatesCurveAlgebra (i : Fin (C.dimension + 1)) :
    Algebra ℂ Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) :=
  affineSectionAlgebra (complexFibreMap C σ) (complexFibreCurveChartOpen C σ i)

def complexFibreEmbeddingChartMap (i : Fin (C.dimension + 1)) :
    Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i) →ₐ[ℂ]
      Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) :=
  affineSectionPullbackAlgHom (complexFibreMap C σ)
    (pullback.snd (structureMap (𝓞 K) C.dimension) (complexArithmeticBaseMap K σ))
    (complexFibreProjectiveEmbedding C σ) (complexFibreProjectiveEmbedding_base C σ)
    (complexProjectiveAmbientChartOpen C σ i) (complexFibreCurveChartOpen C σ i)
    (complexProjectiveAmbientChart_curve_preimage C σ i).ge

theorem complexFibreEmbeddingChartMap_coordinate
    (i : Fin (C.dimension + 1)) (a : Fin C.dimension) :
    complexFibreEmbeddingChartMap C σ i
      (complexProjectiveAmbientPolynomialAlgEquiv C σ i (MvPolynomial.X a)) =
        complexFibreCurveCoordinateSection C σ i (i.succAbove a) := by
  rw [complexProjectiveAmbientPolynomialAlgEquiv_X]
  change ((complexProjectiveAmbientProjection C σ).app
      (standardOpen (𝓞 K) C.dimension i) ≫
    (complexFibreProjectiveEmbedding C σ).appLE
      (complexProjectiveAmbientChartOpen C σ i) (complexFibreCurveChartOpen C σ i)
      (complexProjectiveAmbientChart_curve_preimage C σ i).ge).hom
        (coordinateSection (𝓞 K) C.dimension i (i.succAbove a)) = _
  dsimp only [complexProjectiveAmbientChartOpen]
  rw [← Scheme.Hom.comp_appLE]
  simp only [complexFibreProjectiveEmbedding_projection]
  change ((complexFibreι C σ ≫ C.embedding).appLE
    (standardOpen (𝓞 K) C.dimension i)
    ((complexFibreι C σ ≫ C.embedding) ⁻¹ᵁ standardOpen (𝓞 K) C.dimension i)
    le_rfl).hom (coordinateSection (𝓞 K) C.dimension i (i.succAbove a)) = _
  rw [Scheme.Hom.appLE_eq_app]
  exact (complexFibreCurveCoordinateSection_eq_composite C σ i (i.succAbove a)).symm

theorem complexFibreEmbeddingChartMap_polynomial (i : Fin (C.dimension + 1)) :
    (complexFibreEmbeddingChartMap C σ i).comp
      (complexProjectiveAmbientPolynomialAlgEquiv C σ i).toAlgHom =
        complexFibreCoordinatePolynomialMap C σ i := by
  ext a
  exact (complexFibreEmbeddingChartMap_coordinate C σ i a).trans
    (complexFibreCoordinatePolynomialMap_variable C σ i a).symm

theorem complexFibreEmbeddingChartMap_surjective (i : Fin (C.dimension + 1)) :
    Function.Surjective (complexFibreEmbeddingChartMap C σ i) := by
  intro s
  obtain ⟨p, hp⟩ := complexFibreCoordinatePolynomialMap_surjective C σ i s
  refine ⟨complexProjectiveAmbientPolynomialAlgEquiv C σ i p, ?_⟩
  exact (congrArg (fun f => f p) (complexFibreEmbeddingChartMap_polynomial C σ i)).trans hp

end ArithCoh.Archimedean
