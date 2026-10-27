import GateASourceLineInvAppNaturality
import GateASourceLineTwistPullback

/-! SOURCE ONLY SCRATCH for root review. Generic equality-of-opens transport,
not a replacement actual-forward compatibility premise. The actual inputs are
provided by the checked original overlapOpen_eq and refinement/lift maps. -/
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
universe u
namespace Iut.SourceFaithful.GateASourceLineTransitionTransportScratch

/-- Pullback then restriction commutes with transporting both original open
images to their proved-equal actual node intersections. Equality induction
retains the exact eqToHom maps and uses no source transition assumption. -/
theorem transport_direct_section {X Y : LocallyRingedSpace.{u}} (f : Y ⟶ X)
    (On Wn : Opens X) (Om Wm : Opens Y) (hOn : On = Wn) (hOm : Om = Wm)
    (hle : Om ≤ (Opens.map f.base).obj On)
    (hle' : Wm ≤ (Opens.map f.base).obj Wn) :
    (f.c.app (op On) ≫ Y.presheaf.map (homOfLE hle).op) ≫
        Y.presheaf.map (eqToHom (congrArg op hOm)) =
      X.presheaf.map (eqToHom (congrArg op hOn)) ≫
        f.c.app (op Wn) ≫ Y.presheaf.map (homOfLE hle').op := by
  cases hOn
  cases hOm
  simp only [eqToHom_refl, Functor.map_id, Category.comp_id, Category.id_comp]

/-- The original forward cocycle is literally the intersection transport
of T². This helper stays generic before specializing the original tower. -/
theorem divisorCocycle_forward (R : Type u) [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (q : R) (hq : q ∈ I) (i : ℤ) :
    (GateASourceEtaLevelLine.divisorCocycle R I q hq).g i (i+1) =
      GateASourceEtaLevelLine.intersectionTransition R I q hq
        (show (⟨i+1⟩ : ULift.{u} ℤ).down-(⟨i⟩ : ULift.{u} ℤ).down=1 by simp) := by
  simp [GateASourceEtaLevelLine.divisorCocycle, GateASourceEtaLevelLine.transition,
    GateASourceEtaLevelLine.positiveTransition]
end Iut.SourceFaithful.GateASourceLineTransitionTransportScratch
