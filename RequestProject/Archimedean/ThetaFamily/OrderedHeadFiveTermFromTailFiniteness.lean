import RequestProject.Archimedean.ThetaFamily.OrderedHeadFiniteCohomologyInputs
import RequestProject.Archimedean.ThetaFamily.OrderedHeadInsertionPullbackFiveTerm

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# The original ordered five-term square from finite tail cohomology

The original point insertion supplies all remaining finite-dimensional inputs
and the supported quotient's H1 vanishing. Only the actual pulled tail's H0
and H1 finiteness remain as cohomological seeds. The result retains the exact
five-term square and its separately proved identity middle transport.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.OrderedFamily

namespace ArithCoh.Archimedean.ThetaFamily

/-- The actual five-term comparison from the two genuine tail finite inputs. -/
def orderedHeadInsertionPullback_fiveTerm_of_tail_finite
    {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (r : ℕ)
    (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ (r + 1)).left)
    (hb : b ≫ (orderedParameters C σ (r + 1)).hom = 𝟙 _)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (E : (complexFibre C σ).Modules) (hE : LocallyRankOne E)
    [hExtX : HasExt.{0} (CategoryTheory.Sheaf
      (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0})]
    [hExtP : HasExt.{0} (CategoryTheory.Sheaf
      (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
    [hInjP : EnoughInjectives (CategoryTheory.Sheaf
      (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
    [hN0 : FiniteDimensional ℂ (HR (orderedHeadFibreScalar C σ)
      (orderedHeadPulledTail C σ r b hb E) 0)]
    [hN1 : FiniteDimensional ℂ (HR (orderedHeadFibreScalar C σ)
      (orderedHeadPulledTail C σ r b hb E) 1)] :=
  letI hK0 : FiniteDimensional ℂ (HR (orderedHeadFibreScalar C σ)
      (orderedHeadPointKernel C σ r b hb E) 0) :=
    orderedHeadPointKernel_H0_finite C σ r b hb hSmooth E hE
  letI hK1 : FiniteDimensional ℂ (HR (orderedHeadFibreScalar C σ)
      (orderedHeadPointKernel C σ r b hb E) 1) :=
    orderedHeadPointKernel_H1_finite C σ r b hb hSmooth E hE
  letI hQ0 : FiniteDimensional ℂ (HR (orderedHeadFibreScalar C σ)
      (orderedHeadPointQuotient C σ r b hb E) 0) :=
    orderedHeadPointQuotient_H0_finite C σ r b hb hSmooth E hE
  letI hQ1 : Subsingleton (HR (orderedHeadFibreScalar C σ)
      (orderedHeadPointQuotient C σ r b hb E) 1) :=
    orderedHeadPointQuotient_H1_subsingleton C σ r b hb hSmooth E hE
  orderedHeadInsertionPullback_fiveTerm_naturality C σ r b hb hSmooth E hE
    (hExt := hExtX) (hK0 := hK0) (hK1 := hK1) (hN0 := hN0) (hN1 := hN1)
    (hQ0 := hQ0) (hQ1 := hQ1)

end ArithCoh.Archimedean.ThetaFamily
