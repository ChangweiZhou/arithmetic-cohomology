import RequestProject.Archimedean.ComplexFibreChartTensor

/-! The original arithmetic closed projective embedding is base changed to the
actual complex fibre. The constructed square is cartesian, so closed immersion
is proved by geometric base change. Its standard-chart inverse images are the
same original complex-fibre charts used by the coordinate presentations. -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves
namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

def complexProjectiveAmbient : Scheme :=
  pullback (ArithCoh.Projective.structureMap (𝓞 K) C.dimension)
    (complexArithmeticBaseMap K σ)

def complexProjectiveAmbientProjection :
    complexProjectiveAmbient C σ ⟶ ArithCoh.Projective.space (𝓞 K) C.dimension :=
  pullback.fst _ _

def complexFibreProjectiveEmbedding : complexFibre C σ ⟶ complexProjectiveAmbient C σ :=
  pullback.lift (complexFibreι C σ ≫ C.embedding) (complexFibreMap C σ) (by
    rw [Category.assoc, C.overBase]
    exact complexFibre_arithmetic_condition C σ)

theorem complexFibreProjectiveEmbedding_projection :
    complexFibreProjectiveEmbedding C σ ≫ complexProjectiveAmbientProjection C σ =
      complexFibreι C σ ≫ C.embedding :=
  pullback.lift_fst _ _ _

theorem complexFibreProjectiveEmbedding_base :
    complexFibreProjectiveEmbedding C σ ≫ pullback.snd _ _ = complexFibreMap C σ :=
  pullback.lift_snd _ _ _

theorem complexFibreProjectiveEmbedding_isPullback :
    IsPullback (complexFibreProjectiveEmbedding C σ) (complexFibreι C σ)
      (complexProjectiveAmbientProjection C σ) C.embedding := by
  have h : IsPullback
      (complexFibreProjectiveEmbedding C σ ≫ pullback.snd _ _)
      (complexFibreι C σ) (complexArithmeticBaseMap K σ)
      (C.embedding ≫ ArithCoh.Projective.structureMap (𝓞 K) C.dimension) := by
    rw [complexFibreProjectiveEmbedding_base, C.overBase]
    exact (complexFibre_isPullback C σ).flip
  exact h.of_right (complexFibreProjectiveEmbedding_projection C σ)
    (IsPullback.of_hasPullback _ _).flip

theorem complexFibreProjectiveEmbedding_isClosedImmersion :
    IsClosedImmersion (complexFibreProjectiveEmbedding C σ) :=
  MorphismProperty.of_isPullback
    (complexFibreProjectiveEmbedding_isPullback C σ).flip C.closed

theorem complexFibreProjectiveEmbedding_chart (i : Fin (C.dimension + 1)) :
    complexFibreProjectiveEmbedding C σ ⁻¹ᵁ
      (complexProjectiveAmbientProjection C σ ⁻¹ᵁ
        ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i) =
      complexFibreCurveChartOpen C σ i := by
  rw [← Scheme.Hom.comp_preimage, complexFibreProjectiveEmbedding_projection]
  rfl

end ArithCoh.Archimedean
