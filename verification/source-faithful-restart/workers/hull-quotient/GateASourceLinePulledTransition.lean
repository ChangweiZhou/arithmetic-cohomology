import GateASourceLineOverlapRestriction

/-! SOURCE ONLY. Actual pulled-cocycle naturality with the library's exact
open-set transports retained. The equation is DERIVED from original lift_fac;
no equality of pulled cocycles, global tensor map or source marking is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry FormalSpectrum Opposite
universe u
namespace Iut.SourceFaithful.GateASourceLinePulledTransition
open GateASourceLineNodePullback GateASourceLineOverlapSquare
  GateASourceLineOverlapRestriction GateASourceConstTower.Actual
variable (D : Iut.InitialThetaData.{u}) (w : NumberField.FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)
private abbrev T := actualTower D w htwo hw

/-- Exact actual c.app naturality, including the necessary dependent-open
transport. Both sides are the SAME fixed canonical overlap morphism. -/
def originalSectionNaturality (n m : ℕ+) (h : (n : ℕ) ∣ m) (i : ULift.{u} ℤ) :=
  PresheafedSpace.congr_app
    (congrArg (fun f : overlapSpace D w htwo hw m ⟶ sourceChain D w htwo hw n => f.toHom)
      (canonicalOverlapRestriction_fac D w htwo hw n m h i))
    (op (GateASourceEtaLevelLine.overlapOpen ((T D w htwo hw).R n)
      ((T D w htwo hw).I n) ((T D w htwo hw).q n) ((T D w htwo hw).q_mem n) i))

private theorem ringAppEq {R S : CommRingCat.{u}} {f g : R ⟶ S}
    (h : f = g) (x : R) : f.hom x = g.hom x :=
  congrArg (fun a : R ⟶ S => a.hom x) h

/-- The actual original quadratic transition is inserted into the exact
naturality square; no replacement scalar is used. The next normalization
uses invApp_app to compare this with intrinsicSectionMap_quadraticTransition. -/
def originalTransitionNaturality (n m : ℕ+) (h : (n : ℕ) ∣ m) (i : ULift.{u} ℤ) :=
  ringAppEq (originalSectionNaturality D w htwo hw n m h i)
    (GateASourceEtaLevelLine.quadraticTransition ((T D w htwo hw).R n)
      ((T D w htwo hw).I n) ((T D w htwo hw).q n) ((T D w htwo hw).q_mem n) i)
end Iut.SourceFaithful.GateASourceLinePulledTransition
#print axioms Iut.SourceFaithful.GateASourceLinePulledTransition.originalSectionNaturality
#print axioms Iut.SourceFaithful.GateASourceLinePulledTransition.originalTransitionNaturality
