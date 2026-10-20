import ActualOriginalNativeProfileSupportFull
import ActualInitialThetaWeightedCofinite

/-!
# Actual full native-profile weighted objects and DERIVED cofinite support

These determinants use the NEW actual full root/mu-profile/Ind1 least hulls.
Every original source tuple, selected0 completion and original integer weight
is retained. Native coefficients are constructed before embedding/own-mu;
their inverse divisors define genuine local Frobenioid objects at EVERY place.
Support is derived from the proved new good-prime hull, never assumed.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualOriginalNativeProfileSupportWeighted
open NumberField Module CategoryTheory Iut.LocalConstruct Iut.Frobenioid
open ActualTautologicalLogFrobenioid ActualInitialThetaGaussianPilot
open ActualInitialThetaSourcePacket ActualSelectedFactorStructure
open ActualInitialThetaWeightedDeterminant ActualLocalFieldRealization
open ActualInitialThetaWeightedSupport
open scoped Pointwise
variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG)
variable (logs : ∀ p : Nat.Primes, NativeLogarithm p)
variable (htwo : Iut.TwoTorsionRational D) (i : GaussianLabel D)
variable (R : ActualInitialThetaInd1Procession.NativeReconstruction D logs)
variable (p : Nat.Primes)

local instance nativePrime (w : ModFiber D p) :
    Fact (residueChar (D.V.sectFin w.val) = p) :=
  ⟨(Iut.residueChar_eq_of_liesOver (D.V.sectFin_liesOver w.val)).trans w.property⟩
local instance nativePadic (w : ModFiber D p) : Algebra ℚ_[p] (NativeField D p w) :=
  padicAlgebra (nativePrime D p w).out
local instance nativeBlockAlgebra (w : ModFiber D p) (tail : Tail D p i) :
    Algebra (NativeField D p w) (Block D p i w tail) :=
  selectedAlgebra p (places D p i (tuple D p i w tail))
    (ActualInitialThetaGaussianHull.zeroLabel D i)

/-- The NEW full native-profile/Ind1 hull at the SAME original source tuple. -/
def blockHull (w : ModFiber D p) (tail : Tail D p i) : (Block D p i w tail)ˣ :=
  ActualInitialThetaNativeProfileInd1.hullUnit D logs p htwo i R (tuple D p i w tail)

/-- Genuine selected0 normalized relative determinant of that NEW actual hull. -/
def blockCoefficient (w : ModFiber D p) (tail : Tail D p i) : (NativeField D p w)ˣ :=
  ActualHullFrobenioidObject.determinantCoefficient p
    (places D p i (tuple D p i w tail)) (ActualInitialThetaGaussianHull.zeroLabel D i)
    (blockHull D logs htwo i R p w tail)

/-- Every ORIGINAL tuple and weight contributes to the enlarged family's native coefficient. -/
def coefficient (w : ModFiber D p) : (NativeField D p w)ˣ :=
  ∏ tail : Tail D p i,
    blockCoefficient D logs htwo i R p w tail ^ weight D p i w tail

/-- The ACTUAL native coefficient in the selected finite subfield, before own-mu quotient. -/
def fieldCoefficient (w : ModFiber D p) : (localField D p w)ˣ :=
  Units.map (completionImageEquiv p (D.V.sectFin w.val)).toMonoidHom
    (coefficient D logs htwo i R p w)

/-- Its SAME original embedding into Qpbar. -/
def ambientCoefficient (w : ModFiber D p) : (PadicAlgCl p)ˣ :=
  Units.map (completionEmbedding p (D.V.sectFin w.val)).toMonoidHom
    (coefficient D logs htwo i R p w)

@[simp] theorem fieldCoefficient_val (w : ModFiber D p) :
    (((fieldCoefficient D logs htwo i R p w).val : localField D p w) : PadicAlgCl p) =
      (ambientCoefficient D logs htwo i R p w).val := rfl

/-- The inverse native determinant has its genuine rational divisor. -/
def divisor (w : ModFiber D p) : PAdicGalois.gammaQ :=
  ⟨-PAdicGalois.ord p (Additive.ofMul (ambientCoefficient D logs htwo i R p w)),
    PAdicGalois.gammaQ.neg_mem
      (ord_mem_gammaQ p (ambientCoefficient D logs htwo i R p w))⟩

/-- Actual original local Galois Frobenioid object for the enlarged source arithmetic family. -/
def determinantObject (w : ModFiber D p) : PAdicGalois.FrobPf p (localField D p w) :=
  ⟨OrbitObj.top,divisor D logs htwo i R p w⟩

@[simp] theorem determinantObject_base (w : ModFiber D p) :
    (determinantObject D logs htwo i R p w).base = OrbitObj.top := rfl

@[simp] theorem determinantObject_divisor (w : ModFiber D p) :
    ((determinantObject D logs htwo i R p w).α : ℝ) =
      -PAdicGalois.ord p (Additive.ofMul (ambientCoefficient D logs htwo i R p w)) := rfl

/-- The actual larger-family object at EVERY finite place, with that place's original packet. -/
def allFiniteObject (w : FinitePlace (ModField D)) :
    ActualNonarchGlobalCollection.LocalOrdinary D.V.sectFin w :=
  determinantObject D logs htwo i R (ActualNonarchGlobalCollection.placePrime w) ⟨w,rfl⟩

@[simp] theorem allFiniteObject_base (w : FinitePlace (ModField D)) :
    (allFiniteObject D logs htwo i R w).base = OrbitObj.top := rfl

variable (QI : Iut.QPilotInputs D) (hp : (p : ℕ) ∉ exceptionalChars D QI)
include hp

/-- Actual determinant norm1 follows from the NEW full-profile/Ind1 hull normalization. -/
theorem block_norm (w : ModFiber D p) (tail : Tail D p i) :
    ‖(ActualHullFrobenioidObject.ambientCoefficient p
      (places D p i (tuple D p i w tail)) (ActualInitialThetaGaussianHull.zeroLabel D i)
      (blockHull D logs htwo i R p w tail) : PadicAlgCl p)‖ = 1 :=
  ActualInitialThetaWeightedCofinite.coefficient_norm_one p _ _ _
    (ActualOriginalNativeProfileSupportFull.hull_eq_integral D p logs htwo i QI hp R _)

/-- The SAME original weighted native coefficient has norm1 outside genuine exceptions. -/
theorem weighted_norm (w : ModFiber D p) :
    ‖(ambientCoefficient D logs htwo i R p w : PadicAlgCl p)‖ = 1 := by
  change ‖completionEmbedding p (D.V.sectFin w.val)
    (↑(∏ tail : Tail D p i, blockCoefficient D logs htwo i R p w tail ^
      weight D p i w tail))‖ = 1
  simp only [Units.coe_prod,Units.val_pow_eq_pow_val,map_prod,map_pow,norm_prod,norm_pow]
  apply Finset.prod_eq_one
  intro tail _
  have h := block_norm D logs htwo i R p QI hp w tail
  change ‖completionEmbedding p (D.V.sectFin w.val)
    (blockCoefficient D logs htwo i R p w tail : NativeField D p w)‖ = 1 at h
  rw [h,one_pow]

/-- Zero inverse divisor is DERIVED for the actual larger-family coefficient at good primes. -/
theorem weighted_divisor_zero (w : ModFiber D p) :
    divisor D logs htwo i R p w = 0 := by
  apply Subtype.ext
  change -(-Real.logb (p : ℝ)
    ‖(ambientCoefficient D logs htwo i R p w : PadicAlgCl p)‖) = 0
  rw [weighted_norm D logs htwo i R p QI hp w,Real.logb_one,neg_zero,neg_zero]

omit hp in
/-- The enlarged actual finite object is zero away from the proved original exception set. -/
theorem allFinite_divisor_zero (w : FinitePlace (ModField D))
    (hw : residueChar w ∉ exceptionalChars D QI) :
    (allFiniteObject D logs htwo i R w).α = 0 :=
  weighted_divisor_zero D logs htwo i R (ActualNonarchGlobalCollection.placePrime w) QI hw ⟨w,rfl⟩

omit hp in
include QI in
/-- Actual finite support for the full native-profile/Ind1 weighted determinant family.
There is NO support, E1/E2 or final comparison premise. -/
theorem allFinite_support :
    {w : FinitePlace (ModField D) |
      ((allFiniteObject D logs htwo i R w).α : ℝ) ≠ 0}.Finite := by
  apply (exceptionalPlaces_finite D QI).subset
  intro w hw
  by_contra hgood
  apply hw
  rw [allFinite_divisor_zero D logs htwo i R QI w hgood]
  rfl

end Iut.SourceFaithful.ActualOriginalNativeProfileSupportWeighted
