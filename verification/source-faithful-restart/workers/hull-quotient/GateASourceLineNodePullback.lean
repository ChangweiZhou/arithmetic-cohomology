import GateASourceEtaLevelLine
import Oka.Geometry.RingedSpace.LocallyRingedSpace.ModulesComp

/-! SOURCE-ONLY DRAFT. The first actual LRS sheaf-pullback adapter on the
SAME original actualTower. No line-bundle/source marking is supplied as
an input: the square is derived from the constructed original power map.
The local unit-frame adapter below is not an identification of EtTh L_n.
The missing e_n→e_m^(m/n) tensor/source marking remains explicit. -/
noncomputable section
open CategoryTheory AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateASourceLineNodePullback
open GateALevelRootCover GateASourceConstTower.Actual GateARootChainToChain
variable (D : Iut.InitialThetaData.{u}) (w : NumberField.FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

private abbrev T : ConstTower.{u} := actualTower D w htwo hw
abbrev sourceChain (n : ℕ+) : LocallyRingedSpace.{u} :=
  (tateChainInv ((T D w htwo hw).R n) ((T D w htwo hw).I n)
    ((T D w htwo hw).q n) ((T D w htwo hw).q_mem n)
    ((T D w htwo hw).I n).fg_of_isNoetherianRing).toLocallyRingedSpace
abbrev sourceNode (n : ℕ+) : LocallyRingedSpace.{u} :=
  locallyRingedSpaceObj (GateARootChainGlue.J ((T D w htwo hw).R n)
    ((T D w htwo hw).I n) ((T D w htwo hw).q n))
def sourceChart (n : ℕ+) (i : ULift.{u} ℤ) : sourceNode D w htwo hw n ⟶ sourceChain D w htwo hw n :=
  ιT ((T D w htwo hw).R n) ((T D w htwo hw).I n) ((T D w htwo hw).q n)
    ((T D w htwo hw).q_mem n) ((T D w htwo hw).I n).fg_of_isNoetherianRing i

def sourceLevel (n m : ℕ+) (h : (n : ℕ) ∣ m) :
    sourceChain D w htwo hw m ⟶ sourceChain D w htwo hw n :=
  GateASourceEtaLevelLine.actualBaseMap D w htwo hw n m h

/-- The actual local power map retains the integer quotient m/n. -/
def sourceNodeLevel (n m : ℕ+) (h : (n : ℕ) ∣ m) :
    sourceNode D w htwo hw m ⟶ sourceNode D w htwo hw n :=
  GateASourceEtaBaseChain.nodeMap ((T D w htwo hw).I n) ((T D w htwo hw).I m)
    ((T D w htwo hw).φ n m h) ((T D w htwo hw).φ_le n m h)
    ((T D w htwo hw).q n) ((T D w htwo hw).q m) ((m : ℕ)/(n : ℕ))
    ((T D w htwo hw).φ_q n m h)

/-- Derived original chart square, not a supplied line/source premise. -/
theorem sourceNode_square (n m : ℕ+) (h : (n : ℕ) ∣ m) (i : ULift.{u} ℤ) :
    sourceChart D w htwo hw m i ≫ sourceLevel D w htwo hw n m h =
      sourceNodeLevel D w htwo hw n m h ≫ sourceChart D w htwo hw n i := by
  exact (tateChainInvFormalGlueData ((T D w htwo hw).R m) ((T D w htwo hw).I m)
    ((T D w htwo hw).q m) ((T D w htwo hw).q_mem m)
    ((T D w htwo hw).I m).fg_of_isNoetherianRing).ι_glueMorphisms _
    (GateASourceEtaBaseChain.glue_compat ((T D w htwo hw).I m)
      ((T D w htwo hw).q m) ((T D w htwo hw).q_mem m) _
      (GateASourceEtaBaseChain.chart_forward ((T D w htwo hw).I n)
        ((T D w htwo hw).I m) ((T D w htwo hw).φ n m h)
        ((T D w htwo hw).φ_le n m h) ((T D w htwo hw).q n)
        ((T D w htwo hw).q m) ((m : ℕ)/(n : ℕ))
        ((T D w htwo hw).φ_q n m h) ((T D w htwo hw).q_mem n))) i

/-- ACTUAL module pullback square: restrict the global pullback to the
original m-node, or first restrict at n and use the original local map. -/
def sourceNodePullbackSquare (n m : ℕ+) (h : (n : ℕ) ∣ m) (i : ULift.{u} ℤ) :
    (sourceLevel D w htwo hw n m h).pullbackModules ⋙
        (sourceChart D w htwo hw m i).pullbackModules ≅
      (sourceChart D w htwo hw n i).pullbackModules ⋙
        (sourceNodeLevel D w htwo hw n m h).pullbackModules :=
  LocallyRingedSpace.Hom.pullbackModulesCommSqIso (sourceNode_square D w htwo hw n m h i)

/-- The canonical actual local structure-sheaf frame adapter, rather than
an assumed trivialization of the desired global L_n. -/
def sourceNodeUnitFrame (n m : ℕ+) (h : (n : ℕ) ∣ m) :
    (sourceNodeLevel D w htwo hw n m h).pullbackModules.obj
        (SheafOfModules.unit (sourceNode D w htwo hw n).ringSheaf) ≅
      SheafOfModules.unit (sourceNode D w htwo hw m).ringSheaf :=
  (sourceNodeLevel D w htwo hw n m h).pullbackModulesUnitIso

/-- Apply the actual pullback square to the already constructed SAME T²
quadratic sheaf. This is not an identification with prescribed source L_n. -/
def quadraticPullbackOnNode (n m : ℕ+) (h : (n : ℕ) ∣ m) (i : ULift.{u} ℤ) :=
  (sourceNodePullbackSquare D w htwo hw n m h i).app
    (GateASourceEtaLevelLine.quadraticLine ((T D w htwo hw).R n) ((T D w htwo hw).I n)
      ((T D w htwo hw).q n) ((T D w htwo hw).q_mem n))

end Iut.SourceFaithful.GateASourceLineNodePullback
#print axioms Iut.SourceFaithful.GateASourceLineNodePullback.sourceNode_square
#print axioms Iut.SourceFaithful.GateASourceLineNodePullback.sourceNodePullbackSquare
#print axioms Iut.SourceFaithful.GateASourceLineNodePullback.sourceNodeUnitFrame
#print axioms Iut.SourceFaithful.GateASourceLineNodePullback.quadraticPullbackOnNode
