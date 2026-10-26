import RequestProject.Archimedean.OriginalConormalChartRestriction
import RequestProject.Archimedean.ComplexFibreActualChartIdeal

/-!
# Restricting the original coefficient pullback to the actual complex chart

The comparison uses the original chart projection and the actual affine
Spec-of-sections maps. It introduces no conormal comparison as a hypothesis.
The section square is the original geometric projection square on sections.

The subsequent ideal-extension comparison and conormal scalar-extension
composition are separate consumers of this owner.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Projective

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
variable (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1))

local instance actualAmbientAlgebra_ComplexFibreConormalChartRestriction :
    Algebra ℂ Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i) :=
  affineSectionAlgebra (pullback.snd (structureMap (𝓞 K) C.dimension)
    (complexArithmeticBaseMap K σ)) (complexProjectiveAmbientChartOpen C σ i)
local instance actualCurveAlgebra_ComplexFibreConormalChartRestriction :
    Algebra ℂ Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) :=
  affineSectionAlgebra (complexFibreMap C σ) (complexFibreCurveChartOpen C σ i)

/-- Restricting the actual coefficient pullback is pullback along the actual
section map between the original and complex curve charts. -/
def complexLineChartRestrictionIso (M : C.X.Modules) :
    (complexLine C σ M).restrict
        (complexFibreCurveChart_isAffineOpen C σ i).fromSpec ≅
      (Scheme.Modules.pullback
        (Spec.map ((complexFibreι C σ).app (C.curveStandardOpen i)))).obj
          (M.restrict (C.curveStandardOpen_isAffine i).fromSpec) := by
  let g := (C.curveStandardOpen_isAffine i).fromSpec
  let g' := (complexFibreCurveChart_isAffineOpen C σ i).fromSpec
  let b := (complexFibreι C σ).app (C.curveStandardOpen i)
  have hsquare : g' ≫ complexFibreι C σ = Spec.map b ≫ g := by
    have h := (IsAffineOpen.SpecMap_appLE_fromSpec (complexFibreι C σ)
      (C.curveStandardOpen_isAffine i)
      (complexFibreCurveChart_isAffineOpen C σ i) le_rfl).symm
    change g' ≫ complexFibreι C σ =
      Spec.map ((complexFibreι C σ).appLE (C.curveStandardOpen i)
        (complexFibreι C σ ⁻¹ᵁ C.curveStandardOpen i) le_rfl) ≫ g at h
    simpa only [Scheme.Hom.appLE_eq_app] using h
  exact
    (Scheme.Modules.restrictFunctorIsoPullback g').app (complexLine C σ M) ≪≫
      (Scheme.Modules.pullbackComp g' (complexFibreι C σ)).app M ≪≫
      (Scheme.Modules.pullbackCongr hsquare).app M ≪≫
      (Scheme.Modules.pullbackComp (Spec.map b) g).symm.app M ≪≫
      (Scheme.Modules.pullback (Spec.map b)).mapIso
        ((Scheme.Modules.restrictFunctorIsoPullback g).symm.app M)

/-- The actual section square of the original and complex projective
embeddings, using the independently specified actual complex curve chart. -/
theorem complexFibreEmbeddingChartSectionSquare :
    C.embedding.app (standardOpen (𝓞 K) C.dimension i) ≫
        (complexFibreι C σ).app (C.curveStandardOpen i) =
      (complexProjectiveAmbientProjection C σ).app
          (standardOpen (𝓞 K) C.dimension i) ≫
        (complexFibreProjectiveEmbedding C σ).appLE
          (complexProjectiveAmbientChartOpen C σ i)
          (complexFibreCurveChartOpen C σ i)
          (complexProjectiveAmbientChart_curve_preimage C σ i).ge := by
  symm
  dsimp only [complexProjectiveAmbientChartOpen]
  rw [← Scheme.Hom.comp_appLE]
  simp only [complexFibreProjectiveEmbedding_projection]
  change ((complexFibreι C σ ≫ C.embedding).appLE
    (standardOpen (𝓞 K) C.dimension i)
    ((complexFibreι C σ ≫ C.embedding) ⁻¹ᵁ
      standardOpen (𝓞 K) C.dimension i) le_rfl) = _
  rw [Scheme.Hom.appLE_eq_app, Scheme.Hom.comp_app]
  rfl

/-- The same actual square in the ring-hom form used by extension of scalars.
The target quotient is precisely `ComplexFibreActualChartIdeal.actualQuotient`. -/
theorem complexFibreEmbeddingChartRingSquare :
    ((complexFibreι C σ).app (C.curveStandardOpen i)).hom.comp
        (C.embedding.app (standardOpen (𝓞 K) C.dimension i)).hom =
      (ComplexFibreActualChartIdeal.actualQuotient C σ i).toRingHom.comp
        ((complexProjectiveAmbientProjection C σ).app
          (standardOpen (𝓞 K) C.dimension i)).hom := by
  exact congrArg
    (fun f : Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,
        standardOpen (𝓞 K) C.dimension i) ⟶
        Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) => f.hom)
    (complexFibreEmbeddingChartSectionSquare C σ i)

end ArithCoh.Archimedean
