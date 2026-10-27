import GateASourceLineNodePullback

/-! SOURCE ONLY. The actual original overlap square consumed by the
sheaf-frame restriction calculation. All maps retain the fixed tower and m/n. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
universe u
namespace Iut.SourceFaithful.GateASourceLineOverlapSquare
open GateASourceLineNodePullback GateASourceConstTower.Actual
variable (D : Iut.InitialThetaData.{u}) (w : NumberField.FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)
private abbrev T := actualTower D w htwo hw
abbrev sourceOverlap (n : ℕ+) (i : ULift.{u} ℤ) :=
  GateASourceEtaLevelLine.overlapMap ((T D w htwo hw).R n) ((T D w htwo hw).I n)
    ((T D w htwo hw).q n) ((T D w htwo hw).q_mem n) i
abbrev sourceOverlapLevel (n m : ℕ+) (h : (n : ℕ) ∣ m) :=
  GateASourceEtaBaseChain.xMap ((T D w htwo hw).I n) ((T D w htwo hw).I m)
    ((T D w htwo hw).φ n m h) ((T D w htwo hw).φ_le n m h)
    ((T D w htwo hw).q n) ((T D w htwo hw).q m) ((m : ℕ)/(n : ℕ))
    ((T D w htwo hw).φ_q n m h)

/-- The SAME actual completed overlap map, not a new scalar action or
assumed frame compatibility. This square controls pullback on sections. -/
theorem originalOverlap_square (n m : ℕ+) (h : (n : ℕ) ∣ m) (i : ULift.{u} ℤ) :
    sourceOverlap D w htwo hw m i ≫ sourceLevel D w htwo hw n m h =
      sourceOverlapLevel D w htwo hw n m h ≫ sourceOverlap D w htwo hw n i := by
  change (_ ≫ sourceChart D w htwo hw m i) ≫ sourceLevel D w htwo hw n m h =
    sourceOverlapLevel D w htwo hw n m h ≫ (_ ≫ sourceChart D w htwo hw n i)
  rw [Category.assoc, sourceNode_square, ← Category.assoc]
  unfold sourceNodeLevel sourceOverlapLevel
  rw [GateASourceEtaBaseChain.x_square]
  exact Category.assoc _ _ _

/-- The actual completed-overlap coefficient transport, reusing the checked
Laurent level theorem. This is not yet its identification with f.c on the
original chain overlap; that step is the invApp naturality comparison. -/
theorem originalOverlap_framePower (n m : ℕ+) (h : (n : ℕ) ∣ m) :
    GateALevelRootCover.axLevel ((T D w htwo hw).I n) ((T D w htwo hw).I m)
      ((T D w htwo hw).φ n m h) ((T D w htwo hw).φ_le n m h)
      ((T D w htwo hw).q n) ((T D w htwo hw).q m) ((m : ℕ)/(n : ℕ))
      ((GateARootChainCuspCoeff.Φ ((T D w htwo hw).R n) ((T D w htwo hw).I n)
        ((T D w htwo hw).q n) ((T D w htwo hw).I n).fg_of_isNoetherianRing).symm
        (RestrictedLaurentSeries.X ((T D w htwo hw).R n) ((T D w htwo hw).I n) 1 ^ 2)) =
    (GateARootChainCuspCoeff.Φ ((T D w htwo hw).R m) ((T D w htwo hw).I m)
      ((T D w htwo hw).q m) ((T D w htwo hw).I m).fg_of_isNoetherianRing).symm
      (RestrictedLaurentSeries.X ((T D w htwo hw).R m) ((T D w htwo hw).I m) 1 ^
        (((m : ℕ)/(n : ℕ)) * 2)) := by
  apply (GateARootChainCuspCoeff.Φ ((T D w htwo hw).R m) ((T D w htwo hw).I m)
    ((T D w htwo hw).q m) ((T D w htwo hw).I m).fg_of_isNoetherianRing).injective
  simp only [GateALevelRootCover.axLevel, RingHom.comp_apply,
    RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply]
  exact GateALevelNodeMap.overlapLevelMap_T_pow ((T D w htwo hw).I n)
    ((T D w htwo hw).I m) ((T D w htwo hw).φ n m h)
    ((T D w htwo hw).φ_le n m h) ((m : ℕ)/(n : ℕ)) 2

end Iut.SourceFaithful.GateASourceLineOverlapSquare
#print axioms Iut.SourceFaithful.GateASourceLineOverlapSquare.originalOverlap_square

#print axioms Iut.SourceFaithful.GateASourceLineOverlapSquare.originalOverlap_framePower
