import RequestProject.Archimedean.ComplexLineCohomologyFinite
import RequestProject.Archimedean.ThetaFamily.OrderedHeadFiveTermFromTailFiniteness
import RequestProject.SheafCohomology.AbelianSheafExt

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# The original ordered five-term comparison with its finite inputs proved

SOURCE-ONLY: this consumer has not been compiled. It uses the exact original
ordered carriers and scalar from the accepted finite-input owner, the direct
tail-finiteness receiver, and the pending common context of the actual complex
line-cohomology theorem. Its inferred type must be printed and audited after
those prerequisites are qualified.

The arbitrary line E remains on the actual complex fibre. Ordered points may
coincide. Both the point-kernel and pulled-tail H1 determinant factors survive
in the receiver's genuine five-term square. Only the point-supported quotient
H1 is shown to vanish, by the already existing point-insertion producer. The
middle cohomology identity is the receiver's separately proved identity.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.OrderedFamily

namespace ArithCoh.Archimedean.ThetaFamily

/-- All-degree finiteness on the actual pulled ordered tail, with the original
ordered-insertion scalar. No condition distinguishes colliding points. -/
theorem orderedHeadPulledTail_cohomology_finite
    {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (r : ℕ)
    (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ (r + 1)).left)
    (hb : b ≫ (orderedParameters C σ (r + 1)).hom = 𝟙 _)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (E : (complexFibre C σ).Modules) (hE : LocallyRankOne E) (q : ℕ) :
    FiniteDimensional ℂ (HR (orderedHeadFibreScalar C σ)
      (orderedHeadPulledTail C σ r b hb E) q) := by
  rw [orderedHeadFibreScalar_eq_baseHom]
  exact complexFibre_line_cohomology_finite C σ
    (orderedHeadPulledTail C σ r b hb E)
    (orderedHeadPulledTail_locallyRankOne C σ r b hb hSmooth E hE) q

/-- The actual five-term square and identity middle transport, with both tail
finite-dimensional inputs derived from projective geometry and the needed
categorical foundations supplied for these same actual open-site categories.
The result type is inferred from the exact direct receiver application. -/
def orderedHeadInsertionPullback_fiveTerm_of_projective_geometry
    {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (r : ℕ)
    (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ (r + 1)).left)
    (hb : b ≫ (orderedParameters C σ (r + 1)).hom = 𝟙 _)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (E : (complexFibre C σ).Modules) (hE : LocallyRankOne E) :=
  letI hExtX : HasExt.{0} (CategoryTheory.Sheaf
      (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0}) :=
    ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (complexFibre C σ))
  letI hExtP : HasExt.{0} (CategoryTheory.Sheaf
      (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0}) :=
    ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (Spec (CommRingCat.of ℂ)))
  letI hInjP : EnoughInjectives (CategoryTheory.Sheaf
      (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0}) :=
    ArithCoh.SheafCoh.abelianSheaf_enoughInjectives
      (TopCat.of (Spec (CommRingCat.of ℂ)))
  letI hN0 : FiniteDimensional ℂ (HR (orderedHeadFibreScalar C σ)
      (orderedHeadPulledTail C σ r b hb E) 0) :=
    orderedHeadPulledTail_cohomology_finite C σ r b hb hSmooth E hE 0
  letI hN1 : FiniteDimensional ℂ (HR (orderedHeadFibreScalar C σ)
      (orderedHeadPulledTail C σ r b hb E) 1) :=
    orderedHeadPulledTail_cohomology_finite C σ r b hb hSmooth E hE 1
  orderedHeadInsertionPullback_fiveTerm_of_tail_finite C σ r b hb hSmooth E hE
    (hExtX := hExtX) (hExtP := hExtP) (hInjP := hInjP)
    (hN0 := hN0) (hN1 := hN1)

end ArithCoh.Archimedean.ThetaFamily
