import RequestProject.Archimedean.ThetaFamily.ComplexFibreCohomologyScalar
import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointCohomologyInsertion

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# Finite cohomology inputs for the original ordered insertion

The actual pulled tail is locally rank one. Its original supported quotient
has finite H0 and zero H1; finiteness of each point-kernel cohomology group
then follows from finiteness of the corresponding tail group through the
original insertion sequence. Both line-sheaf H1 groups are retained.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ComplexPointInsertion

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (r : ℕ)
  (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ (r + 1)).left)
  (hb : b ≫ (orderedParameters C σ (r + 1)).hom = 𝟙 _)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (E : (complexFibre C σ).Modules) (hE : LocallyRankOne E)

include hSmooth hE

/-- The actual tail retains rank one, even when ordered points coincide. -/
theorem orderedHeadPulledTail_locallyRankOne :
    LocallyRankOne (orderedHeadPulledTail C σ r b hb E) := by
  letI : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 (orderedProjection C σ (r + 1)) :=
    MorphismProperty.pullback_snd _ _ (inferInstance :
      SmoothOfRelativeDimension 1 (complexFibreMap C σ))
  have hM : LocallyRankOne (iteratedKernel (orderedProjection C σ (r + 1))
      (orderedCoefficient C σ (r + 1) E) (orderedSections C σ (r + 1)).tail) :=
    iteratedKernel_locallyRankOne (orderedProjection C σ (r + 1))
      (orderedCoefficient C σ (r + 1) E) (pullback_locallyRankOne _ E hE)
      (orderedSections C σ (r + 1)).tail
  exact pullback_locallyRankOne (orderedFibreMap C σ (r + 1) b hb) _ hM

variable [hExtX : HasExt.{0}
  (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0})]

/-- The original quotient H0 is finite through its actual point fibre. -/
theorem orderedHeadPointQuotient_H0_finite :
    FiniteDimensional ℂ (HR (orderedHeadFibreScalar C σ)
      (orderedHeadPointQuotient C σ r b hb E) 0) := by
  rw [orderedHeadFibreScalar_eq_baseHom]
  exact supportedH0PointFibre_finite (complexFibreMap C σ)
    (orderedFibrePoint C σ (r + 1) b hb 0).val
    (orderedFibrePoint C σ (r + 1) b hb 0).property
    (orderedHeadPulledTail C σ r b hb E)
    (orderedHeadPulledTail_locallyRankOne C σ r b hb hSmooth E hE)

/-- Only the point-supported quotient H1 vanishes. -/
theorem orderedHeadPointQuotient_H1_subsingleton
    [hExtP : HasExt.{0}
      (CategoryTheory.Sheaf (Opens.grothendieckTopology
        (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
    [hInjP : EnoughInjectives
      (CategoryTheory.Sheaf (Opens.grothendieckTopology
        (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})] :
    Subsingleton (HR (orderedHeadFibreScalar C σ)
      (orderedHeadPointQuotient C σ r b hb E) 1) := by
  rw [orderedHeadFibreScalar_eq_baseHom]
  exact pointQuotient_H1_subsingleton C σ (orderedFibrePoint C σ (r + 1) b hb 0)
    (orderedHeadPulledTail C σ r b hb E)
    (orderedHeadPulledTail_locallyRankOne C σ r b hb hSmooth E hE)

/-- Original inclusion gives finite kernel H0 from finite tail H0. -/
theorem orderedHeadPointKernel_H0_finite
    [hN0 : FiniteDimensional ℂ (HR (orderedHeadFibreScalar C σ)
      (orderedHeadPulledTail C σ r b hb E) 0)] :
    FiniteDimensional ℂ (HR (orderedHeadFibreScalar C σ)
      (orderedHeadPointKernel C σ r b hb E) 0) := by
  letI : FiniteDimensional ℂ (pointH C σ (orderedHeadPulledTail C σ r b hb E) 0) := by
    change FiniteDimensional ℂ (HR (baseHom (complexFibreMap C σ))
      (orderedHeadPulledTail C σ r b hb E) 0)
    rw [← orderedHeadFibreScalar_eq_baseHom C σ]
    exact hN0
  rw [orderedHeadFibreScalar_eq_baseHom]
  exact pointTwist_H0_finite C σ (orderedFibrePoint C σ (r + 1) b hb 0)
    (orderedHeadPulledTail C σ r b hb E)
    (orderedHeadPulledTail_locallyRankOne C σ r b hb hSmooth E hE)

/-- The original connecting map gives finite kernel H1 from finite tail H1. -/
theorem orderedHeadPointKernel_H1_finite
    [hN1 : FiniteDimensional ℂ (HR (orderedHeadFibreScalar C σ)
      (orderedHeadPulledTail C σ r b hb E) 1)] :
    FiniteDimensional ℂ (HR (orderedHeadFibreScalar C σ)
      (orderedHeadPointKernel C σ r b hb E) 1) := by
  letI : FiniteDimensional ℂ (pointH C σ (orderedHeadPulledTail C σ r b hb E) 1) := by
    change FiniteDimensional ℂ (HR (baseHom (complexFibreMap C σ))
      (orderedHeadPulledTail C σ r b hb E) 1)
    rw [← orderedHeadFibreScalar_eq_baseHom C σ]
    exact hN1
  rw [orderedHeadFibreScalar_eq_baseHom]
  exact pointTwist_H1_finite C σ (orderedFibrePoint C σ (r + 1) b hb 0)
    (orderedHeadPulledTail C σ r b hb E)
    (orderedHeadPulledTail_locallyRankOne C σ r b hb hSmooth E hE)

end ArithCoh.Archimedean.ThetaFamily
