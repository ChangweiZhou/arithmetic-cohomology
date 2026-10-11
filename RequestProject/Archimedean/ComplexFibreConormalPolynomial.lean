import RequestProject.Archimedean.ComplexFibreEmbeddingCoordinates
import RequestProject.Archimedean.ComplexFibreOriginalConormal
import RequestProject.Archimedean.OriginalConormalChartRestriction
import RequestProject.Archimedean.ExtensionAffineConormal
import RequestProject.Archimedean.ExtensionCotangentCoordinateChange

/-! The original global conormal is identified with the actual cotangent
module of the independently defined complex coordinate polynomial extension.
The isomorphism is built from original affine restriction, actual section
pullback, and the proved literal coordinate square. -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Projective ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local instance conormalPolynomialAmbientAlgebra (i : Fin (C.dimension + 1)) :
    Algebra ℂ Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i) :=
  affineSectionAlgebra (pullback.snd (structureMap (𝓞 K) C.dimension)
    (complexArithmeticBaseMap K σ)) (complexProjectiveAmbientChartOpen C σ i)
local instance conormalPolynomialCurveAlgebra (i : Fin (C.dimension + 1)) :
    Algebra ℂ Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) :=
  affineSectionAlgebra (complexFibreMap C σ) (complexFibreCurveChartOpen C σ i)
local instance conormalPolynomialClosed :
    IsClosedImmersion (complexFibreProjectiveEmbedding C σ) :=
  complexFibreProjectiveEmbedding_isClosedImmersion C σ

def complexFibreEmbeddingExtension (i : Fin (C.dimension + 1)) :
    Algebra.Extension ℂ Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) :=
  Algebra.Extension.ofSurjective (complexFibreEmbeddingChartMap C σ i)
    (complexFibreEmbeddingChartMap_surjective C σ i)

def complexFibreConormalCoordinateEquiv (i : Fin (C.dimension + 1)) :
    (complexFibreCoordinatePolynomialExtension C σ i).Cotangent ≃ₗ[
      Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)]
        (complexFibreEmbeddingExtension C σ i).Cotangent :=
  extensionCotangentCoordinateEquiv
    (complexFibreCoordinatePolynomialExtension C σ i)
    (complexFibreEmbeddingExtension C σ i)
    (complexProjectiveAmbientPolynomialAlgEquiv C σ i)
    (fun p => congrArg (fun f => f p) (complexFibreEmbeddingChartMap_polynomial C σ i))

def complexFibreOriginalConormalPolynomialIso (i : Fin (C.dimension + 1)) :
    (immersionConormalSheaf (complexFibreProjectiveEmbedding C σ)).restrict
        (complexFibreCurveChart_isAffineOpen C σ i).fromSpec ≅
      tilde (ModuleCat.of Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)
        (complexFibreCoordinatePolynomialExtension C σ i).Cotangent) := by
  let Q := complexFibreEmbeddingExtension C σ i
  refine originalClosedConormalAffineTensorIsoLE
    (complexFibreProjectiveEmbedding C σ) (complexProjectiveAmbientChartOpen C σ i)
    (complexProjectiveAmbientChart_isAffine C σ i) (complexFibreCurveChartOpen C σ i)
    (complexFibreCurveChart_isAffineOpen C σ i)
    (complexProjectiveAmbientChart_curve_preimage C σ i).symm ≪≫ ?_
  exact (tilde.functor Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)).mapIso
    (extensionScalarsCotangentIso Q ≪≫
      (complexFibreConormalCoordinateEquiv C σ i).symm.toModuleIso)

end ArithCoh.Archimedean
