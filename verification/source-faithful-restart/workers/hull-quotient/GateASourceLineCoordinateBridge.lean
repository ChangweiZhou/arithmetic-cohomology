import GateASourceLineOverlapRestriction

/-! SOURCE ONLY. Public typed coordinate equality, with no private tower
abbreviation in the statement. It aligns the exact Jx convention used by
intrinsicSectionMap with the overlap-section equivalence. -/
noncomputable section
open CategoryTheory AlgebraicGeometry FormalSpectrum Opposite
universe u
namespace Iut.SourceFaithful.GateASourceLineCoordinateBridge
open GateASourceLineOverlapRestriction GateASourceLineOverlapSquare
  GateASourceConstTower.Actual
variable (D : Iut.InitialThetaData.{u}) (w : NumberField.FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

local instance coordinateAdic (n : ℕ+) :
    IsAdicRing (GateARootChainGlue.Jx ((actualTower D w htwo hw).R n)
      ((actualTower D w htwo hw).I n) ((actualTower D w htwo hw).q n)) :=
  GateASourceEtaLevelLine.overlapAdic ((actualTower D w htwo hw).R n)
    ((actualTower D w htwo hw).I n) ((actualTower D w htwo hw).q n)
    ((actualTower D w htwo hw).q_mem n)

local instance coordinateOverlapOpen (n : ℕ+) (i : ULift.{u} ℤ) :
    LocallyRingedSpace.IsOpenImmersion (sourceOverlap D w htwo hw n i) :=
  GateASourceEtaLevelLine.overlapMap_open ((actualTower D w htwo hw).R n)
    ((actualTower D w htwo hw).I n) ((actualTower D w htwo hw).q n)
    ((actualTower D w htwo hw).q_mem n) i

/-- The actual section equivalence uses exactly the Jx global-section
coordinates appearing in intrinsicSectionMap, not a separate coordinate choice. -/
theorem overlapSectionsEquiv_coordinates (n : ℕ+) (i : ULift.{u} ℤ) :
    overlapSectionsEquiv D w htwo hw n i =
      (globalSectionsEquiv (GateARootChainGlue.Jx
        ((actualTower D w htwo hw).R n) ((actualTower D w htwo hw).I n)
        ((actualTower D w htwo hw).q n))).symm.trans
      (GateAOpenImmersionSectionKernel.sectionRingEquiv
        (sourceOverlap D w htwo hw n i) ⊤) := rfl
/-- Public fully typed intrinsic-map formula. This exposes the exact
coordinate maps without unfolding the private tower abbreviation downstream. -/
theorem intrinsicSectionMap_coordinates (n m : ℕ+) (h : (n : ℕ) ∣ m)
    (i : ULift.{u} ℤ) :
    intrinsicSectionMap D w htwo hw n m h i =
      (overlapSectionsEquiv D w htwo hw m i).toRingHom.comp
        ((((globalSectionsEquiv (GateARootChainGlue.Jx
          ((actualTower D w htwo hw).R m) ((actualTower D w htwo hw).I m)
          ((actualTower D w htwo hw).q m))).toRingHom.comp
          ((canonicalOverlapRestriction D w htwo hw n m h i).c.app (op ⊤)).hom).comp
          (globalSectionsEquiv (GateARootChainGlue.Jx
            ((actualTower D w htwo hw).R n) ((actualTower D w htwo hw).I n)
            ((actualTower D w htwo hw).q n))).symm.toRingHom).comp
          (overlapSectionsEquiv D w htwo hw n i).symm.toRingHom) := rfl
end Iut.SourceFaithful.GateASourceLineCoordinateBridge
#print axioms Iut.SourceFaithful.GateASourceLineCoordinateBridge.overlapSectionsEquiv_coordinates

#print axioms Iut.SourceFaithful.GateASourceLineCoordinateBridge.intrinsicSectionMap_coordinates
