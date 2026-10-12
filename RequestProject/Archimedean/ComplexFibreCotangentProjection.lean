import RequestProject.Archimedean.ComplexFibreProjectiveEmbedding
import RequestProject.Reuse.AnthropicKaehlerPullback

/-! The cotangent projection of the original complex projective embedding.
The structural square is derived from its actual pullback construction.
This reconstructs a missing source; it is not a recovered source snapshot. -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves
namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

def complexProjectiveAmbientMap :
    complexProjectiveAmbient C σ ⟶ Spec (CommRingCat.of ℂ) :=
  pullback.snd _ _

theorem complexFibreCotangentProjection_square :
    complexFibreProjectiveEmbedding C σ ≫ complexProjectiveAmbientMap C σ =
      complexFibreMap C σ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) := by
  change complexFibreProjectiveEmbedding C σ ≫ pullback.snd _ _ =
    complexFibreMap C σ ≫ Spec.map (𝟙 (CommRingCat.of ℂ))
  rw [Spec.map_id, Category.comp_id]
  exact complexFibreProjectiveEmbedding_base C σ

def complexFibreCotangentProjection :
    (Scheme.Modules.pullback (complexFibreProjectiveEmbedding C σ)).obj
        (complexProjectiveAmbientMap C σ).kaehler ⟶
      (complexFibreMap C σ).kaehler :=
  Scheme.Hom.kaehlerPullbackMap (complexProjectiveAmbientMap C σ)
    (complexFibreMap C σ) (complexFibreProjectiveEmbedding C σ)
    (complexFibreCotangentProjection_square C σ)

end ArithCoh.Archimedean
