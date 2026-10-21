import ActualOriginalQDeterminantTensorTwist

/-!
# Original q-root choices preserve the actual integral tensor lattices

Two original 2ell-roots differ by a finite-order unit in the SAME native
completion. Both that ratio and its inverse are integral over Zp. Hence the
ratio is a unit of the ORIGINAL integral closure, so their principal q lines,
full O-tensor structure lattices and normalized determinant ideals agree.

The raw field values and their all-N Kummer classes are not identified. This
is equality of integral objects after multiplication by a proved integer
unit, before the own-object mu quotient or arithmetic realification.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.LocalSourceBindingIntegralRoots
open NumberField Module Iut.LocalConstruct
open ActualInitialThetaGaussianPilot ActualInitialThetaSourcePacket
open ActualInitialThetaWeightedDeterminant ActualSelectedFactorStructure
open ActualOriginalQDeterminantStructure
open ActualOriginalQDeterminantTensorTwist
open scoped nonZeroDivisors TensorProduct

variable (D : Iut.InitialThetaData.{u}) (p : Nat.Primes)
variable (htwo : Iut.TwoTorsionRational D) (w : ModFiber D p)

local notation "F" => NativeField D p w
local notation "O" => NativeIntegers D p w

local instance basePrime : Fact (residueChar w.val = p) := ⟨w.property⟩
local instance nativePrime : Fact (residueChar (D.V.sectFin w.val) = p) :=
  ⟨(Iut.residueChar_eq_of_liesOver (D.V.sectFin_liesOver w.val)).trans w.property⟩
local instance nativeLiesOver : Fact (FinitePlace.LiesOver (D.V.sectFin w.val) w.val) :=
  ⟨D.V.sectFin_liesOver w.val⟩
local instance nativePadic : Algebra ℚ_[p] F := padicAlgebra (nativePrime D p w).out
local instance nativeInteger : Algebra ℤ_[p] F :=
  ((algebraMap ℚ_[p] F).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
local instance nativeTower : IsScalarTower ℤ_[p] ℚ_[p] F :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance nativeFinite : Module.Finite ℚ_[p] F :=
  finite_padicAlgebra (nativePrime D p w).out
local instance nativeFraction : IsFractionRing O F :=
  integralClosure.isFractionRing_of_finite_extension ℚ_[p] F

/-- A genuine finite-order native field unit is a unit of its ORIGINAL
integer closure: both inverse relations are proved in that same field. -/
def torsionIntegralUnit (a : Fˣ) (n : ℕ) (hn : 0 < n) (hpow : a ^ n = 1) : Oˣ := by
  have ha : (a : F) ^ n = 1 := by
    simpa only [Units.val_pow_eq_pow_val,Units.val_one] using
      congrArg (fun b : Fˣ => (b : F)) hpow
  have hai : (a : F)⁻¹ ^ n = 1 := by
    rw [inv_pow,ha,inv_one]
  exact
    { val := ⟨a,IsIntegral.of_pow hn (by rw [ha];exact isIntegral_one)⟩
      inv := ⟨a⁻¹,IsIntegral.of_pow hn (by rw [hai];exact isIntegral_one)⟩
      val_inv := by apply Subtype.ext;simp
      inv_val := by apply Subtype.ext;simp }

/-- Its field value is literally the given native unit, without any scalar
change or identification of distinct original root representatives. -/
theorem torsionIntegralUnit_value (a : Fˣ) (n : ℕ) (hn : 0 < n) (hpow : a ^ n = 1) :
    ((torsionIntegralUnit D p w a n hn hpow : O) : F) = a := rfl

/-- Principal native integer lines agree under a proved torsion ratio. -/
theorem spanSingleton_eq_of_torsion_ratio (a b : Fˣ) (n : ℕ) (hn : 0 < n)
    (hpow : (b / a) ^ n = 1) :
    FractionalIdeal.spanSingleton O⁰ (a : F) =
      FractionalIdeal.spanSingleton O⁰ (b : F) := by
  apply FractionalIdeal.spanSingleton_eq_spanSingleton.mpr
  refine ⟨torsionIntegralUnit D p w (b / a) n hn hpow,?_⟩
  change ((b / a : Fˣ) : F) * (a : F) = (b : F)
  rw [Units.val_div_eq_div_val,div_mul_cancel₀ _ a.ne_zero]

/-- The ratio relation is derived directly from the original rootFiber
equations, before determinant normalization and before mu. -/
theorem original_root_ratio_pow
    (z z' : rootFiber D htwo (D.V.sectFin w.val)) :
    (z'.val / z.val) ^ (2 * D.ℓ) = 1 := by
  rw [div_pow,z'.property,z.property,div_self']

/-- The actual principal q-line in the selected integer field is independent
of the original 2ell-root choice. -/
theorem qLine_root_independent
    (z z' : rootFiber D htwo (D.V.sectFin w.val)) :
    qLine D p htwo w z = qLine D p htwo w z' := by
  unfold qLine
  exact congrArg (fun I : FractionalIdeal O⁰ F => I.val)
    (spanSingleton_eq_of_torsion_ratio D p w z.val z'.val (2 * D.ℓ)
      (Nat.mul_pos (by decide) D.prime.ℓ_prime.pos)
      (original_root_ratio_pow D p htwo w z z'))

local instance packetNativeAlgebra (i : GaussianLabel D) (t : Tail D p i) :
    Algebra F (Block D p i w t) :=
  selectedAlgebra p (places D p i (tuple D p i w t))
    (ActualInitialThetaGaussianHull.zeroLabel D i)
local instance packetIntegerAlgebra (i : GaussianLabel D) (t : Tail D p i) :
    Algebra O (Block D p i w t) :=
  selectedIntegerAlgebra p (places D p i (tuple D p i w t))
    (ActualInitialThetaGaussianHull.zeroLabel D i)
local instance structureIntegerModule (i : GaussianLabel D) (t : Tail D p i) :
    Module O (structureLattice D p i w t) := Submodule.module _
local instance qLineIntegerModule (z : rootFiber D htwo (D.V.sectFin w.val)) :
    Module O (qLine D p htwo w z) := Submodule.module _

set_option synthInstance.maxHeartbeats 100000 in
/-- Equality is on the FULL original tensor structure lattice, derived from
the actual q-line and multiplication map. No replacement scalar line or
volume-only comparison is used. -/
theorem qTensorLattice_root_independent (i : GaussianLabel D) (t : Tail D p i)
    (z z' : rootFiber D htwo (D.V.sectFin w.val)) :
    qTensorLattice D p htwo i w t z = qTensorLattice D p htwo i w t z' := by
  rw [← twistMap_range D p htwo i w t z,← twistMap_range D p htwo i w t z']
  unfold twistMap
  rw [qLine_root_independent D p htwo w z z']

/-- The normalized determinant IDEAL also retains the same original mark
across root choices and Gaussian capsules. This is stronger than equality
of its subsequently realified degree. -/
theorem determinantIdeal_root_labels (i j : GaussianLabel D)
    (z z' : rootFiber D htwo (D.V.sectFin w.val)) :
    determinantIdeal D p htwo i w z = determinantIdeal D p htwo j w z' := by
  rw [determinantIdeal_eq,determinantIdeal_eq]
  apply spanSingleton_eq_of_torsion_ratio D p w _ _ (2 * D.ℓ)
    (Nat.mul_pos (by decide) D.prime.ℓ_prime.pos)
  have hexponent : exponent D p i w = exponent D p j w := by
    apply Nat.eq_of_mul_eq_mul_left
      (ActualCompletionTower.localDegree_pos p w.val (D.V.sectFin w.val))
    exact (exponent_degree D p i w).trans (exponent_degree D p j w).symm
  have hcoefficient : coefficient D p htwo i w z' = coefficient D p htwo j w z' := by
    rw [coefficient_eq,coefficient_eq,hexponent]
  rw [← hcoefficient]
  exact coefficient_root_twist D p htwo i w z' z

end Iut.SourceFaithful.LocalSourceBindingIntegralRoots

#print axioms Iut.SourceFaithful.LocalSourceBindingIntegralRoots.torsionIntegralUnit
#print axioms Iut.SourceFaithful.LocalSourceBindingIntegralRoots.torsionIntegralUnit_value
#print axioms Iut.SourceFaithful.LocalSourceBindingIntegralRoots.spanSingleton_eq_of_torsion_ratio
#print axioms Iut.SourceFaithful.LocalSourceBindingIntegralRoots.original_root_ratio_pow
#print axioms Iut.SourceFaithful.LocalSourceBindingIntegralRoots.qLine_root_independent
#print axioms Iut.SourceFaithful.LocalSourceBindingIntegralRoots.qTensorLattice_root_independent
#print axioms Iut.SourceFaithful.LocalSourceBindingIntegralRoots.determinantIdeal_root_labels
