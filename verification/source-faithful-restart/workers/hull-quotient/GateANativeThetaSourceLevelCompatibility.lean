import GateANativeThetaSourceNodeCoordinates

/-! UNVERIFIED source-only actual level-map compatibility. Kept separate from
literal node-parameter identification because large actualTower aliases caused
kernel conversion timeouts. No accepted theorem is claimed here. -/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaSourceLevelCompatibility
open NumberField Iut.LocalConstruct ActualNativeTateBase
open GateASourceConstants GateASourceConstTower.Actual
open GateANativeThetaSourceCoefficientMap GateANativeThetaSourceIdeal
open GateANativeThetaSourceClosureMap
universe u
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (prime : Nat.Primes) [Fact (residueChar w = prime)]
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)
/-- The SAME retained completed coefficient map commutes with the actual level map. -/
theorem coefficientMap_level (N M : ℕ+) (h : (N : ℕ) ∣ M)
    (a : (actualTower D w htwo hw).R N) :
    coefficientMap D w prime htwo hw M ((actualTower D w htwo hw).φ N M h a) =
      coefficientMap D w prime htwo hw N a := by
  apply Subtype.ext
  rw [coefficientMap_val, coefficientMap_val]
  exact congrArg (originalClosureCompleted D w prime)
    (val_incl (Kfield_le (parameter D w htwo hw) (2 * D.ℓ) N.pos h M.pos) a)

/-- The exact image ideals are compatible under original source level inclusions. -/
theorem imageIdeal_level_le (N M : ℕ+) (h : (N : ℕ) ∣ M) :
    imageIdeal D w prime htwo hw N ≤ imageIdeal D w prime htwo hw M := by
  have hs : (coefficientMap D w prime htwo hw M).comp
      ((actualTower D w htwo hw).φ N M h) =
      coefficientMap D w prime htwo hw N :=
    RingHom.ext (coefficientMap_level D w prime htwo hw N M h)
  change ((actualTower D w htwo hw).I N).map (coefficientMap D w prime htwo hw N) ≤
    ((actualTower D w htwo hw).I M).map (coefficientMap D w prime htwo hw M)
  have hm := Ideal.map_map (I := (actualTower D w htwo hw).I N)
    ((actualTower D w htwo hw).φ N M h) (coefficientMap D w prime htwo hw M)
  have he := congrArg (fun f : (actualTower D w htwo hw).R N →+*
      GateANativeThetaCompletedIntegers.CompletedIntegers prime =>
      ((actualTower D w htwo hw).I N).map f) hs
  exact (le_of_eq (hm.trans he).symm).trans
    (Ideal.map_mono ((actualTower D w htwo hw).φ_le N M h))

end Iut.SourceFaithful.GateANativeThetaSourceLevelCompatibility
#print axioms Iut.SourceFaithful.GateANativeThetaSourceLevelCompatibility.coefficientMap_level
#print axioms Iut.SourceFaithful.GateANativeThetaSourceLevelCompatibility.imageIdeal_level_le
