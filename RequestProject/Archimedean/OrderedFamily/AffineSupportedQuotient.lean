module

public import RequestProject.DRR.Divisor.SupportedQuotientH1

/-!
# Actual insertion quotients over affine parameter opens

The original supported-quotient vanishing proof is applied on an arbitrary
open whose inverse image in the closed support is affine. For a genuine
section of a family, this includes the inverse image of every affine
parameter open. No distinctness or ambient-line cohomology hypothesis occurs.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ArithCoh.ClosedImmersion ArithCoh.Curves ArithCoh.Projective
  ArithCoh.ProjectiveFiniteness ArithCoh.RelativeCanonical

namespace ArithCoh.DRR.Divisor

variable {X D : Scheme.{0}} (ι : D ⟶ X) [IsClosedImmersion ι]
  [hExtX : HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
  [hExtD : HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology D) AddCommGrpCat.{0})]
  [hInjD : EnoughInjectives
    (CategoryTheory.Sheaf (Opens.grothendieckTopology D) AddCommGrpCat.{0})]
  (N : X.Modules) (hN : LocallyRankOne N)

include hExtD hInjD hN

/-- The actual supported restriction has zero H¹ on every open with affine
inverse image in the support. -/
theorem restrictQuot_H1_subsingleton_on (U : X.Opens)
    (hU : IsAffineOpen (ι ⁻¹ᵁ U)) :
    Subsingleton ((modAb (restrictQuot ι N)).H' 1 U) := by
  let L := (Scheme.Modules.pullback ι).obj N
  haveI : L.IsQuasicoherent :=
    isQuasicoherent_of_localRankOneFrames L (pullback_locallyRankOne ι N hN)
  have hL : Subsingleton ((modAb L).H' 1 (ι ⁻¹ᵁ U)) :=
    H1_subsingleton_of_localizesOn hU (localizesOn_of_isQuasicoherent L hU)
  exact @pushforwardAb_H1_subsingleton.{0} D.toTopCat X.toTopCat
    hExtD hExtX hInjD ι.base ι.isClosedEmbedding (modAb L) U hL

/-- Vanishing for the literal categorical cokernel, using the already proved
comparison with the original supported quotient. -/
theorem insertionCokernel_H1_subsingleton_on (U : X.Opens)
    (hU : IsAffineOpen (ι ⁻¹ᵁ U)) :
    Subsingleton ((modAb (cokernel (insertionSequence ι N).f)).H' 1 U) := by
  let e := (SheafOfModules.toSheaf X.ringCatSheaf).mapIso
    (insertionSupportedQuotientIso ι N hN)
  let h := ((CategoryTheory.Sheaf.cohomologyPresheafFunctor
    (Opens.grothendieckTopology X) 1).mapIso e).app (op U)
  exact h.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr
    (restrictQuot_H1_subsingleton_on ι N hN U hU)

/-- For an actual section, every affine parameter open kills the obstruction
for the next original insertion. Repeated sections are allowed. -/
theorem insertionCokernel_H1_subsingleton_over_affine
    (π : X ⟶ D) (hι : ι ≫ π = 𝟙 D)
    (U : D.Opens) (hU : IsAffineOpen U) :
    Subsingleton ((modAb (cokernel (insertionSequence ι N).f)).H' 1 (π ⁻¹ᵁ U)) := by
  apply insertionCokernel_H1_subsingleton_on ι N hN
  have hpre : ι ⁻¹ᵁ (π ⁻¹ᵁ U) = U := by
    rw [← Scheme.Hom.comp_preimage, hι]
    rfl
  rw [hpre]
  exact hU

end ArithCoh.DRR.Divisor
