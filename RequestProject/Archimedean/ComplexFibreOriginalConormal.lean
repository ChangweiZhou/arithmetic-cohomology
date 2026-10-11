import RequestProject.Archimedean.ClosedImmersionIdealQuasicoherent
import RequestProject.Archimedean.ComplexProjectiveAmbientChart

/-! The actual global conormal of the original complex projective embedding
has its affine kernel model on the produced ambient polynomial charts. Its
quasicoherence is proved from the closed immersion, with no supplied local
frame, ideal presentation, or conormal isomorphism. -/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local instance complexOriginalConormalClosed :
    IsClosedImmersion (complexFibreProjectiveEmbedding C σ) :=
  complexFibreProjectiveEmbedding_isClosedImmersion C σ

theorem complexFibreOriginalIdeal_isQuasicoherent :
    (immersionIdealSheaf (complexFibreProjectiveEmbedding C σ)).IsQuasicoherent :=
  originalClosedImmersionIdeal_isQuasicoherent (complexFibreProjectiveEmbedding C σ)

def complexFibreOriginalConormalAffineIso (i : Fin (C.dimension + 1)) :
    (immersionConormalSheaf (complexFibreProjectiveEmbedding C σ)).restrict
        ((complexProjectiveAmbientChart_isAffine C σ i).preimage
          (complexFibreProjectiveEmbedding C σ)).fromSpec ≅
      tilde ((ModuleCat.extendScalars
        ((complexFibreProjectiveEmbedding C σ).app
          (complexProjectiveAmbientChartOpen C σ i)).hom).obj
        (ModuleCat.of
          Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i)
          (RingHom.ker ((complexFibreProjectiveEmbedding C σ).app
            (complexProjectiveAmbientChartOpen C σ i)).hom))) :=
  originalClosedConormalAffineTensorIso (complexFibreProjectiveEmbedding C σ)
    (complexProjectiveAmbientChartOpen C σ i)
    (complexProjectiveAmbientChart_isAffine C σ i)

theorem complexFibreOriginalConormal_chart (i : Fin (C.dimension + 1)) :
    complexFibreProjectiveEmbedding C σ ⁻¹ᵁ complexProjectiveAmbientChartOpen C σ i =
      complexFibreCurveChartOpen C σ i :=
  complexProjectiveAmbientChart_curve_preimage C σ i

end ArithCoh.Archimedean
