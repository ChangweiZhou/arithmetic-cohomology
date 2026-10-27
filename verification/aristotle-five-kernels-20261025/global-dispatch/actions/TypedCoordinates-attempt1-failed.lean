import GateASourceLineCoordinateBridge

/-! SOURCE ONLY. Pay concrete source-coordinate conversion once in named,
publicly typed declarations; downstream generic cancellation uses these
constants instead of re-elaborating closure/formal-spectrum coordinates. -/
noncomputable section
open CategoryTheory AlgebraicGeometry FormalSpectrum Opposite
universe u
namespace Iut.SourceFaithful.GateASourceLineTypedCoordinates
open GateASourceLineOverlapRestriction GateASourceLineOverlapSquare
  GateASourceLineCoordinateBridge GateASourceConstTower.Actual
variable (D : Iut.InitialThetaData.{u}) (w : NumberField.FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

local instance coordinateAdic (n : ℕ+) :
    IsAdicRing (GateARootChainGlue.Jx ((actualTower D w htwo hw).R n)
      ((actualTower D w htwo hw).I n) ((actualTower D w htwo hw).q n)) :=
  GateASourceEtaLevelLine.overlapAdic ((actualTower D w htwo hw).R n)
    ((actualTower D w htwo hw).I n) ((actualTower D w htwo hw).q n)
    ((actualTower D w htwo hw).q_mem n)

local instance overlapOpen (n : ℕ+) (i : ULift.{u} ℤ) :
    LocallyRingedSpace.IsOpenImmersion (sourceOverlap D w htwo hw n i) :=
  GateASourceEtaLevelLine.overlapMap_open ((actualTower D w htwo hw).R n)
    ((actualTower D w htwo hw).I n) ((actualTower D w htwo hw).q n)
    ((actualTower D w htwo hw).q_mem n) i

/-- Literal original completed-overlap Gamma coordinates, explicitly typed. -/
def originalGammaCoordinates (n : ℕ+) :
    (overlapSpace D w htwo hw n).presheaf.obj (op ⊤) ≃+*
      GateARootChainGlue.Ax ((actualTower D w htwo hw).R n)
        ((actualTower D w htwo hw).I n) ((actualTower D w htwo hw).q n) :=
  globalSectionsEquiv (GateARootChainGlue.Jx ((actualTower D w htwo hw).R n)
    ((actualTower D w htwo hw).I n) ((actualTower D w htwo hw).q n))

/-- Literal original open-immersion image isomorphism, with the checked
IsIso proof supplied explicitly. -/
def originalImageIso (n : ℕ+) (i : ULift.{u} ℤ) :
    (overlapSpace D w htwo hw n).presheaf.obj (op ⊤) ≅
      (GateASourceLineNodePullback.sourceChain D w htwo hw n).presheaf.obj
        (op (GateAOpenImmersionSectionKernel.imageTop (sourceOverlap D w htwo hw n i))) :=
  @asIso CommRingCat _ _ _
    (PresheafedSpace.IsOpenImmersion.invApp (sourceOverlap D w htwo hw n i).toHom ⊤)
    (GateAOpenImmersionSectionKernel.invApp_isIso _ _)

/-- Gamma of the SAME canonical original overlap restriction. -/
def originalOverlapGamma (n m : ℕ+) (h : (n : ℕ) ∣ m) (i : ULift.{u} ℤ) :
    (overlapSpace D w htwo hw n).presheaf.obj (op ⊤) ⟶
      (overlapSpace D w htwo hw m).presheaf.obj (op ⊤) :=
  LocallyRingedSpace.Γ.map (canonicalOverlapRestriction D w htwo hw n m h i).op

/-- Public frame identification in terms of the typed named coordinates. -/
theorem overlapSectionsEquiv_typed (n : ℕ+) (i : ULift.{u} ℤ) :
    overlapSectionsEquiv D w htwo hw n i =
      (originalGammaCoordinates D w htwo hw n).symm.trans
        (originalImageIso D w htwo hw n i).commRingCatIsoToRingEquiv := by
  rw [overlapSectionsEquiv_coordinates]
  rfl

/-- Entire intrinsic-map formula in those SAME typed coordinates. -/
theorem intrinsicSectionMap_typed (n m : ℕ+) (h : (n : ℕ) ∣ m) (i : ULift.{u} ℤ) :
    intrinsicSectionMap D w htwo hw n m h i =
      ((originalGammaCoordinates D w htwo hw m).symm.trans
        (originalImageIso D w htwo hw m i).commRingCatIsoToRingEquiv).toRingHom.comp
      ((((originalGammaCoordinates D w htwo hw m).toRingHom.comp
        (originalOverlapGamma D w htwo hw n m h i).hom).comp
        (originalGammaCoordinates D w htwo hw n).symm.toRingHom).comp
        ((originalGammaCoordinates D w htwo hw n).symm.trans
          (originalImageIso D w htwo hw n i).commRingCatIsoToRingEquiv).symm.toRingHom) := by
  rw [intrinsicSectionMap_coordinates, overlapSectionsEquiv_typed, overlapSectionsEquiv_typed]
  rfl
end Iut.SourceFaithful.GateASourceLineTypedCoordinates
#print axioms Iut.SourceFaithful.GateASourceLineTypedCoordinates.originalGammaCoordinates
#print axioms Iut.SourceFaithful.GateASourceLineTypedCoordinates.originalImageIso
#print axioms Iut.SourceFaithful.GateASourceLineTypedCoordinates.intrinsicSectionMap_typed
