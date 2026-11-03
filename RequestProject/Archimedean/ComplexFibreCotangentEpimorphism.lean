import RequestProject.Archimedean.ComplexFibreCotangentProjection
import RequestProject.Archimedean.ClosedImmersionKaehlerEpimorphism

/-! The actual original complex projective embedding has a global
surjective cotangent morphism onto the original intrinsic Kähler sheaf. -/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

 theorem complexFibreCotangentProjection_epi : Epi (complexFibreCotangentProjection C σ) := by
  letI := complexFibreProjectiveEmbedding_isClosedImmersion C σ
  exact closedImmersionKaehlerProjection_epi (complexProjectiveAmbientMap C σ)
    (complexFibreMap C σ) (complexFibreProjectiveEmbedding C σ)
    (complexFibreCotangentProjection_square C σ)

end ArithCoh.Archimedean
