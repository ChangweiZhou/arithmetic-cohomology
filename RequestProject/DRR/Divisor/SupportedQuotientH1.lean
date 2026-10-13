module

public import RequestProject.DRR.Divisor.InsertionSupportedQuotient
public import RequestProject.ClosedImmersion.PushforwardH1
public import RequestProject.ClosedImmersion.LocalFrameQuasicoherent
public import RequestProject.ProjectiveFiniteness.AffineQuasicoherentLocalization
public import RequestProject.RelativeCanonical.PullbackLocalFramesCore
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! Degree-one vanishing for the original insertion quotient on actual affine
support. Local frames produce quasicoherence of the actual pulled-back line;
affine denominator clearing proves its H¹ vanishing. An actual injective
presentation then transfers this through the original closed direct image.
The final comparison is the checked canonical insertion-cokernel isomorphism. -/

@[expose] public section
noncomputable section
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

/-- The original supported restriction quotient has zero H¹ when its actual
support scheme is affine. The vanishing is derived from its original frames. -/
theorem restrictQuot_H1_subsingleton [IsAffine D] :
    Subsingleton ((modAb (restrictQuot ι N)).H' 1 ⊤) := by
  let L := (Scheme.Modules.pullback ι).obj N
  haveI : L.IsQuasicoherent :=
    isQuasicoherent_of_localRankOneFrames L (pullback_locallyRankOne ι N hN)
  have hL : Subsingleton ((modAb L).H' 1 ⊤) :=
    H1_subsingleton_of_localizesOn (isAffineOpen_top D)
      (localizesOn_of_isQuasicoherent L (isAffineOpen_top D))
  exact @pushforwardAb_H1_subsingleton.{0} D.toTopCat X.toTopCat
    hExtD hExtX hInjD ι.base ι.isClosedEmbedding (modAb L) ⊤ hL

/-- The literal categorical cokernel of the original insertion kernel has zero
H¹, via the actual canonical supported-quotient comparison. -/
theorem insertionCokernel_H1_subsingleton [IsAffine D] :
    Subsingleton ((modAb (cokernel (insertionSequence ι N).f)).H' 1 ⊤) := by
  let e := (SheafOfModules.toSheaf X.ringCatSheaf).mapIso
    (insertionSupportedQuotientIso ι N hN)
  let h := ((CategoryTheory.Sheaf.cohomologyPresheafFunctor
    (Opens.grothendieckTopology X) 1).mapIso e).app (op ⊤)
  exact h.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr
    (restrictQuot_H1_subsingleton ι N hN)

/-- A genuine finite support morphism to an affine base supplies the required
affineness; no extra support-acyclicity hypothesis is supplied. -/
theorem insertionCokernel_H1_subsingleton_of_finite
    {B : Scheme} [IsAffine B] (π : D ⟶ B) [IsFinite π] :
    Subsingleton ((modAb (cokernel (insertionSequence ι N).f)).H' 1 ⊤) := by
  haveI : IsAffine D := isAffine_of_isAffineHom π
  exact insertionCokernel_H1_subsingleton ι N hN

end ArithCoh.DRR.Divisor
