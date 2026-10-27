import GateASourceLineInvAppNaturality
import GateASourceLineNodeRefinement
import Iut.SourceFaithful.Algebra.SectionOpenTransport
import GateASourceLineTwistPullback

/-! SOURCE ONLY. Immediate actual pulled-cocycle instantiation; compatibility
is a proof target here, never an input to a claimed original-source result. -/
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
universe u
namespace Iut.SourceFaithful.GateASourceLineActualForwardCompatibility

/-- The original forward cocycle is literally the intersection transport
of T². This helper stays generic before specializing the original tower. -/
private theorem divisorCocycle_forward (R : Type u) [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (q : R) (hq : q ∈ I) (i : ℤ) :
    (GateASourceEtaLevelLine.divisorCocycle R I q hq).g i (i+1) =
      GateASourceEtaLevelLine.intersectionTransition R I q hq
        (show (⟨i+1⟩ : ULift.{u} ℤ).down-(⟨i⟩ : ULift.{u} ℤ).down=1 by simp) := by
  simp [GateASourceEtaLevelLine.divisorCocycle, GateASourceEtaLevelLine.transition,
    GateASourceEtaLevelLine.positiveTransition]

#print axioms divisorCocycle_forward

open GateASourceLineNodePullback GateASourceLineNodeRefinement
  GateASourceLineOverlapSquare GateASourceLineInvAppNaturality GateASourceConstTower.Actual
variable (D : Iut.InitialThetaData.{u}) (w : NumberField.FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)
private abbrev T := actualTower D w htwo hw
private abbrev C (n : ℕ+) := GateASourceEtaLevelLine.divisorCocycle
  ((T D w htwo hw).R n) ((T D w htwo hw).I n) ((T D w htwo hw).q n) ((T D w htwo hw).q_mem n)

/-- Literal actual pulled transition on the original m-node intersection. -/
def pulledTransitionOnOverlap (n m : ℕ+) (h : (n : ℕ) ∣ m) (i j : ℤ) :=
  ((sourceChain D w htwo hw m).presheaf.map
    (homOfLE (overlap_refines_preimage D w htwo hw n m h i j)).op).hom
    ((GateASourceLineTwistPullback.cocycleComap (sourceLevel D w htwo hw n m h)
      (C D w htwo hw n)).g i j)

set_option backward.isDefEq.respectTransparency false in
/-- Actual forward overlap equality: source pullback scalar equals the
m-level tensor scalar, retaining k=m/n and the original T orientation. -/
theorem actualForwardCompatibility (n m : ℕ+) (h : (n : ℕ) ∣ m) (i : ℤ) :
    pulledTransitionOnOverlap D w htwo hw n m h i (i+1) =
      ((C D w htwo hw m).g i (i+1)) ^ ((m : ℕ)/(n : ℕ)) := by
  let X := sourceChain D w htwo hw n
  let Y := sourceChain D w htwo hw m
  let f : Y ⟶ X := sourceLevel D w htwo hw n m h
  let On : Opens X := GateASourceEtaLevelLine.overlapOpen
    ((T D w htwo hw).R n) ((T D w htwo hw).I n) ((T D w htwo hw).q n)
    ((T D w htwo hw).q_mem n) ⟨i⟩
  let Om : Opens Y := GateASourceEtaLevelLine.overlapOpen
    ((T D w htwo hw).R m) ((T D w htwo hw).I m) ((T D w htwo hw).q m)
    ((T D w htwo hw).q_mem m) ⟨i⟩
  let Wn : Opens X := nodeOpen D w htwo hw n i ⊓ nodeOpen D w htwo hw n (i+1)
  let Wm : Opens Y := nodeOpen D w htwo hw m i ⊓ nodeOpen D w htwo hw m (i+1)
  have hOn : On = Wn := GateASourceEtaLevelLine.overlapOpen_eq
    ((T D w htwo hw).R n) ((T D w htwo hw).I n) ((T D w htwo hw).q n)
    ((T D w htwo hw).q_mem n)
    (show (⟨i+1⟩ : ULift.{u} ℤ).down-(⟨i⟩ : ULift.{u} ℤ).down=1 by simp)
  have hOm : Om = Wm := GateASourceEtaLevelLine.overlapOpen_eq
    ((T D w htwo hw).R m) ((T D w htwo hw).I m) ((T D w htwo hw).q m)
    ((T D w htwo hw).q_mem m)
    (show (⟨i+1⟩ : ULift.{u} ℤ).down-(⟨i⟩ : ULift.{u} ℤ).down=1 by simp)
  have hle' : Wm ≤ (Opens.map f.base).obj Wn :=
    overlap_refines_preimage D w htwo hw n m h i (i+1)
  have hle : Om ≤ (Opens.map f.base).obj On := by
    rw [hOn, hOm]
    exact hle'
  let tn : X.presheaf.obj (op On) := GateASourceEtaLevelLine.quadraticTransition
    ((T D w htwo hw).R n) ((T D w htwo hw).I n) ((T D w htwo hw).q n)
    ((T D w htwo hw).q_mem n) ⟨i⟩
  let tm : Y.presheaf.obj (op Om) := GateASourceEtaLevelLine.quadraticTransition
    ((T D w htwo hw).R m) ((T D w htwo hw).I m) ((T D w htwo hw).q m)
    ((T D w htwo hw).q_mem m) ⟨i⟩
  have hn : (C D w htwo hw n).g i (i+1) =
      (X.presheaf.map (eqToHom (congrArg op hOn))).hom tn :=
    divisorCocycle_forward
      ((T D w htwo hw).R n) ((T D w htwo hw).I n) ((T D w htwo hw).q n)
      ((T D w htwo hw).q_mem n) i
  have hm : (C D w htwo hw m).g i (i+1) =
      (Y.presheaf.map (eqToHom (congrArg op hOm))).hom tm :=
    divisorCocycle_forward
      ((T D w htwo hw).R m) ((T D w htwo hw).I m) ((T D w htwo hw).q m)
      ((T D w htwo hw).q_mem m) i
  have hp : (originalDirectSectionMap D w htwo hw n m h ⟨i⟩).hom tn =
      tm ^ ((m : ℕ)/(n : ℕ)) :=
    originalDirect_quadraticTransition D w htwo hw n m h ⟨i⟩
  have hpm := congrArg (Y.presheaf.map (eqToHom (congrArg op hOm))).hom hp
  rw [map_pow] at hpm
  have ht := Iut.SourceFaithful.SectionOpenTransport.transport_direct_section
    f On Wn Om Wm hOn hOm hle hle' tn
  change (Y.presheaf.map (eqToHom (congrArg op hOm))).hom
      ((originalDirectSectionMap D w htwo hw n m h ⟨i⟩).hom tn) = _ at ht
  change (Y.presheaf.map (homOfLE hle').op).hom
      ((f.c.app (op Wn)).hom ((C D w htwo hw n).g i (i+1))) = _
  rw [hn, hm]
  exact ht.symm.trans hpm

end Iut.SourceFaithful.GateASourceLineActualForwardCompatibility
#print axioms Iut.SourceFaithful.GateASourceLineActualForwardCompatibility.actualForwardCompatibility
