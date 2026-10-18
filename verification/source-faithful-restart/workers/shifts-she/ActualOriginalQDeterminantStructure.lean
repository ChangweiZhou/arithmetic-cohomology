import ActualSourceCommonRootNormalization
import ActualFixedStageQMonoid

/-!
# Original q-root action on the ACTUAL structure lattices and relative determinants

IUT I3.2(iv), II4.9(ii)-(iii), III3.1.1 and3.9.5(vii)(Ob3).
Every selected0 q is in the ORIGINAL rootFiber. The tensor summands, maximal
orders, exterior determinant ideals, inverse structure determinant, tuple
weights and common procession power are the existing actual arithmetic objects.
This is a direct computation on O tensor q-ideal, not a Gaussian/Theta hull
relabeled q. No whole-log/Kummer source-pilot identification is asserted.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.ActualOriginalQDeterminantStructure
open NumberField Module Iut.LocalConstruct
open ActualInitialThetaGaussianPilot ActualInitialThetaSourcePacket
open ActualInitialThetaWeightedDeterminant ActualSelectedFactorStructure
open ActualSourceCommonRootNormalization
open scoped Pointwise nonZeroDivisors

variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG) (p : Nat.Primes)
variable (htwo : Iut.TwoTorsionRational D) (i : GaussianLabel D)

local instance nativePrime (w : ModFiber D p) :
    Fact (residueChar (D.V.sectFin w.val) = p) :=
  ⟨(Iut.residueChar_eq_of_liesOver (D.V.sectFin_liesOver w.val)).trans w.property⟩
local instance nativePadic (w : ModFiber D p) : Algebra ℚ_[p] (NativeField D p w) :=
  padicAlgebra (nativePrime D p w).out
local instance nativeIntAlgebra (w : ModFiber D p) : Algebra ℤ_[p] (NativeField D p w) :=
  ((algebraMap ℚ_[p] (NativeField D p w)).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
local instance nativeScalarTower (w : ModFiber D p) :
    IsScalarTower ℤ_[p] ℚ_[p] (NativeField D p w) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance nativeFinite (w : ModFiber D p) : Module.Finite ℚ_[p] (NativeField D p w) :=
  finite_padicAlgebra (nativePrime D p w).out

/-- Fractional determinant line on the actual selected integer ring. -/
abbrev NativeIntegers (w : ModFiber D p) := integralClosure ℤ_[p] (NativeField D p w)
local instance nativeFractionRing (w : ModFiber D p) :
    IsFractionRing (NativeIntegers D p w) (NativeField D p w) :=
  integralClosure.isFractionRing_of_finite_extension ℚ_[p] (NativeField D p w)

local instance nativeBlockAlgebra (w : ModFiber D p) (t : Tail D p i) :
    Algebra (NativeField D p w) (Block D p i w t) :=
  selectedAlgebra p (places D p i (tuple D p i w t))
    (ActualInitialThetaGaussianHull.zeroLabel D i)
local instance nativeBlockFinite (w : ModFiber D p) (t : Tail D p i) :
    Module.Finite (NativeField D p w) (Block D p i w t) :=
  selected_finite p (places D p i (tuple D p i w t))
    (ActualInitialThetaGaussianHull.zeroLabel D i)

/-- Actual chosen0 local q-ideal, with ALL original2ell root choices visible. -/
def qIdeal (w : ModFiber D p)
    (z : rootFiber D htwo (D.V.sectFin w.val)) : Set (NativeField D p w) :=
  (z.val : NativeField D p w) • (integralClosure ℤ_[p] (NativeField D p w) : Set _)

/-- The actual structure-sheaf lattice of this ORIGINAL completion tensor. -/
def structureLattice (w : ModFiber D p) (t : Tail D p i) :=
  nativeIntegralLattice p (places D p i (tuple D p i w t))
    (ActualInitialThetaGaussianHull.zeroLabel D i)

/-- Tensor the genuine selected0 q-ideal with the actual structure lattice. -/
def qTensorLattice (w : ModFiber D p) (t : Tail D p i)
    (z : rootFiber D htwo (D.V.sectFin w.val)) :=
  nativeHullLattice p (places D p i (tuple D p i w t))
    (ActualInitialThetaGaussianHull.zeroLabel D i) (scalarBlock D p i w t z.val)

/-- This is multiplication through the ORIGINAL selected0 factor, on O itself. -/
theorem qTensorLattice_carrier (w : ModFiber D p) (t : Tail D p i)
    (z : rootFiber D htwo (D.V.sectFin w.val)) :
    (qTensorLattice D p htwo i w t z : Set (Block D p i w t)) =
      (scalarBlock D p i w t z.val : Block D p i w t) •
        integral p (places D p i (tuple D p i w t)) :=
  coe_nativeHullLattice p _ _ _

/-- Genuine selected-field basis of the WHOLE actual summand, not a q-line shell. -/
def packetBasis (w : ModFiber D p) (t : Tail D p i) :=
  Module.finBasis (NativeField D p w) (Block D p i w t)

/-- Ob3-1-2: actual exterior determinant of qO, divided by determinant of O. -/
def blockDeterminantIdeal (w : ModFiber D p) (t : Tail D p i)
    (z : rootFiber D htwo (D.V.sectFin w.val)) :=
  normalizedDeterminantIdeal p (places D p i (tuple D p i w t))
    (ActualInitialThetaGaussianHull.zeroLabel D i) (packetBasis D p i w t)
    (scalarBlock D p i w t z.val)

/-- The corresponding ACTUAL norm determinant, before torsion or volume. -/
def blockCoefficient (w : ModFiber D p) (t : Tail D p i)
    (z : rootFiber D htwo (D.V.sectFin w.val)) : (NativeField D p w)ˣ :=
  Units.map (Algebra.norm (NativeField D p w)) (scalarBlock D p i w t z.val)

theorem blockCoefficient_eq (w : ModFiber D p) (t : Tail D p i)
    (z : rootFiber D htwo (D.V.sectFin w.val)) :
    blockCoefficient D p htwo i w t z = z.val ^ blockRank D p i w t := by
  apply Units.ext
  change Algebra.norm (NativeField D p w)
    (algebraMap (NativeField D p w) (Block D p i w t) z.val) = _
  exact Algebra.norm_algebraMap _

/-- The coefficient generates the computed normalized EXTERIOR determinant ideal. -/
theorem blockDeterminantIdeal_eq (w : ModFiber D p) (t : Tail D p i)
    (z : rootFiber D htwo (D.V.sectFin w.val)) :
    blockDeterminantIdeal D p htwo i w t z =
      FractionalIdeal.spanSingleton
        (NativeIntegers D p w)⁰
        (blockCoefficient D p htwo i w t z : NativeField D p w) :=
  normalizedDeterminantIdeal_eq p _ _ _ _

/-- All original tuples with chosen0=w, using exactly their source integer weights. -/
def weightedCoefficient (w : ModFiber D p)
    (z : rootFiber D htwo (D.V.sectFin w.val)) : (NativeField D p w)ˣ :=
  ∏ t : Tail D p i, blockCoefficient D p htwo i w t z ^ weight D p i w t

theorem weightedCoefficient_eq (w : ModFiber D p)
    (z : rootFiber D htwo (D.V.sectFin w.val)) :
    weightedCoefficient D p htwo i w z = z.val ^ nativePower D p i w := by
  unfold weightedCoefficient nativePower
  simp only [blockCoefficient_eq, ← pow_mul]
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro t _
  rw [Nat.mul_comm]

/-- Tensor ALL normalized exterior determinant ideals with the ORIGINAL weights. -/
def weightedIdeal (w : ModFiber D p)
    (z : rootFiber D htwo (D.V.sectFin w.val)) :
    FractionalIdeal (NativeIntegers D p w)⁰ (NativeField D p w) :=
  ∏ t : Tail D p i, blockDeterminantIdeal D p htwo i w t z ^ weight D p i w t

private theorem span_product (w : ModFiber D p) (s : Finset (Tail D p i))
    (f : Tail D p i → NativeField D p w) :
    (∏ t ∈ s, FractionalIdeal.spanSingleton (NativeIntegers D p w)⁰ (f t)) =
      FractionalIdeal.spanSingleton (NativeIntegers D p w)⁰ (∏ t ∈ s, f t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, FractionalIdeal.spanSingleton_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
      FractionalIdeal.spanSingleton_mul_spanSingleton]

/-- The genuine weighted determinant IDEAL has the actual computed native generator. -/
theorem weightedIdeal_eq (w : ModFiber D p)
    (z : rootFiber D htwo (D.V.sectFin w.val)) :
    weightedIdeal D p htwo i w z =
      FractionalIdeal.spanSingleton (NativeIntegers D p w)⁰
        (weightedCoefficient D p htwo i w z : NativeField D p w) := by
  unfold weightedIdeal weightedCoefficient
  simp only [blockDeterminantIdeal_eq, FractionalIdeal.spanSingleton_pow,
    Units.val_pow_eq_pow_val, Units.coe_prod]
  exact span_product D p i w Finset.univ _

/-- Common source-permitted tensor power, derived uniformly over ALL primes/labels. -/
def coefficient (w : ModFiber D p)
    (z : rootFiber D htwo (D.V.sectFin w.val)) : (NativeField D p w)ˣ :=
  weightedCoefficient D p htwo i w z ^ processionEnlargement D p i

def exponent (w : ModFiber D p) : ℕ :=
  nativePower D p i w * processionEnlargement D p i

theorem coefficient_eq (w : ModFiber D p)
    (z : rootFiber D htwo (D.V.sectFin w.val)) :
    coefficient D p htwo i w z = z.val ^ exponent D p i w := by
  rw [coefficient, weightedCoefficient_eq, ← pow_mul]
  rfl

/-- The local RELATIVE degree cancels against the ACTUAL computed exponent. -/
theorem exponent_degree (w : ModFiber D p) :
    ActualInitialThetaWeightedPower.selectedDegree D p w * exponent D p i w = processionM D :=
  nativePower_procession D p i w

/-- The common power is taken on the ACTUAL normalized determinant line. -/
def determinantIdeal (w : ModFiber D p)
    (z : rootFiber D htwo (D.V.sectFin w.val)) :
    FractionalIdeal (NativeIntegers D p w)⁰ (NativeField D p w) :=
  weightedIdeal D p htwo i w z ^ processionEnlargement D p i

theorem determinantIdeal_eq (w : ModFiber D p)
    (z : rootFiber D htwo (D.V.sectFin w.val)) :
    determinantIdeal D p htwo i w z =
      FractionalIdeal.spanSingleton (NativeIntegers D p w)⁰
        (coefficient D p htwo i w z : NativeField D p w) := by
  rw [determinantIdeal,weightedIdeal_eq,FractionalIdeal.spanSingleton_pow]
  rfl

/-- Every original source summand receives the SAME place-correlated chosen0 root. -/
def packetUnit (r : RootChoices D p htwo) (t : SourceTuple D p i) :
    (Tensor D.Kt (.finite p) (places D p i t))ˣ :=
  Units.map (selectedEmbedding p (places D p i t)
    (ActualInitialThetaGaussianHull.zeroLabel D i)).toMonoidHom
      (r (t (ActualInitialThetaGaussianHull.zeroLabel D i))).val

/-- The original whole q-twisted structure packet, with no summand omitted. -/
def qStructurePacket (r : RootChoices D p htwo) :
    Set (ActualInitialThetaSourcePacket.Packet D p i) :=
  {x | ∀ t, x t ∈
    (packetUnit D p htwo i r t : Tensor D.Kt (.finite p) (places D p i t)) •
    integral p (places D p i t)}

/-- The grouped determinant computations use exactly those whole-packet components. -/
theorem grouped_component (r : RootChoices D p htwo) (w : ModFiber D p)
    (t : Tail D p i) :
    (qTensorLattice D p htwo i w t (r w) : Set (Block D p i w t)) =
      (packetUnit D p htwo i r (tuple D p i w t) : Block D p i w t) •
        integral p (places D p i (tuple D p i w t)) := by
  rw [qTensorLattice_carrier]
  rfl

/-- Actual prequotient torsion twist remains visible before own-stage mu. -/
theorem coefficient_root_twist (w : ModFiber D p)
    (z z' : rootFiber D htwo (D.V.sectFin w.val)) :
    (coefficient D p htwo i w z / coefficient D p htwo i w z') ^ (2 * D.ℓ) = 1 := by
  rw [coefficient_eq, coefficient_eq, ← div_pow, ← pow_mul, Nat.mul_comm, pow_mul]
  have hz : (z.val / z'.val) ^ (2 * D.ℓ) = 1 := by
    rw [div_pow, z.property, z'.property, div_self']
  rw [hz, one_pow]

/-- The original2ell normalization is used exactly once at each actual bad place. -/
theorem original_tate_equation (w : ModFiber D p)
    (hw : Iut.IsBadK D (D.V.sectFin w.val))
    (z : rootFiber D htwo (D.V.sectFin w.val)) :
    (z.val : NativeField D p w) ^ (2 * D.ℓ) =
      ((D.tate.S (D.V.sectFin w.val) hw).t.q : Iut.localCompletion _) :=
  rootFiber_tate D htwo hw z.property

end Iut.SourceFaithful.ActualOriginalQDeterminantStructure
