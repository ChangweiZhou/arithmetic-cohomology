import GateANativeThetaSourceClosureMap

/-!
UNVERIFIED DRAFT. Actual source O_KN coefficients map into the valuation integers
of the completion of the SAME retained closure. The bound is derived from
integrality, not asserted as a map/evaluation field. Source tower rings below
are definitionally actualTower.R N. No action comparison is assumed.
-/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaSourceCoefficientMap
open NumberField Iut.LocalConstruct ActualNativeTateBase
open GateASourceConstants GateASourceConstTower.Actual
open GateANativeThetaCompletedIntegers GateANativeThetaSourceIntegerMap
open GateANativeThetaSourceClosureMap
universe u
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (prime : Nat.Primes) [Fact (residueChar w = prime)]
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

abbrev SourceField (N : ℕ+) := Kfield (Kw D w)
  (rts (parameter D w htwo hw) (2 * D.ℓ) (Ωw D w)) N
abbrev SourceIntegers (N : ℕ+) := integralClosure (Integers D w) (SourceField D w htwo hw N)

def coefficientHom (N : ℕ+) : SourceIntegers D w htwo hw N →+* ℂ_[prime] where
  toFun x := originalClosureCompleted D w prime (val x)
  map_zero' := by simp only [val, ZeroMemClass.coe_zero, map_zero]
  map_one' := by simp only [val_one, map_one]
  map_add' x y := by simp only [val, AddMemClass.coe_add, map_add]
  map_mul' x y := by simp only [val_mul, map_mul]

/-- The scalar square is the retained original completion square. -/
theorem coefficient_base_square :
    (algebraMap (CompletedIntegers prime) ℂ_[prime]).comp
        (originalIntegerMap D w prime) =
      (originalClosureCompleted D w prime).comp
        (algebraMap (Integers D w) (Ωw D w)) := by
  ext a
  change (originalIntegerMap D w prime a : ℂ_[prime]) =
    originalClosureCompleted D w prime (algebraMap (Integers D w) (Ωw D w) a)
  rw [originalIntegerMap_val]
  rw [IsScalarTower.algebraMap_apply (Integers D w) (Kw D w) (Ωw D w),
    originalClosureCompleted_base]
  rfl

/-- Integral source coefficients are actually integral in the completed target. -/
theorem coefficientHom_mem (N : ℕ+) (x : SourceIntegers D w htwo hw N) :
    coefficientHom D w prime htwo hw N x ∈
      (NormedField.valuation (K := ℂ_[prime])).integer := by
  have hx : IsIntegral (Integers D w) (val x : Ωw D w) :=
    x.prop.map ((SourceField D w htwo hw N).val.restrictScalars (Integers D w))
  have ht : IsIntegral (CompletedIntegers prime)
      (originalClosureCompleted D w prime (val x)) :=
    IsIntegral.map_of_comp_eq (originalIntegerMap D w prime)
      (originalClosureCompleted D w prime) (coefficient_base_square D w prime) hx
  exact ((Valuation.integer.integers (NormedField.valuation (K := ℂ_[prime]))).isIntegral_iff_v_le_one).mp ht

/-- Actual all-level source integer inclusion, with no assumed boundedness. -/
def coefficientMap (N : ℕ+) : SourceIntegers D w htwo hw N →+* CompletedIntegers prime :=
  (coefficientHom D w prime htwo hw N).codRestrict
    (NormedField.valuation (K := ℂ_[prime])).integer
    (coefficientHom_mem D w prime htwo hw N)

@[simp] theorem coefficientMap_val (N : ℕ+) (x : SourceIntegers D w htwo hw N) :
    (coefficientMap D w prime htwo hw N x : ℂ_[prime]) =
      originalClosureCompleted D w prime (val x) := rfl

end Iut.SourceFaithful.GateANativeThetaSourceCoefficientMap
#print axioms Iut.SourceFaithful.GateANativeThetaSourceCoefficientMap.SourceField
#print axioms Iut.SourceFaithful.GateANativeThetaSourceCoefficientMap.SourceIntegers
#print axioms Iut.SourceFaithful.GateANativeThetaSourceCoefficientMap.coefficientHom
#print axioms Iut.SourceFaithful.GateANativeThetaSourceCoefficientMap.coefficient_base_square
#print axioms Iut.SourceFaithful.GateANativeThetaSourceCoefficientMap.coefficientHom_mem
#print axioms Iut.SourceFaithful.GateANativeThetaSourceCoefficientMap.coefficientMap
#print axioms Iut.SourceFaithful.GateANativeThetaSourceCoefficientMap.coefficientMap_val
