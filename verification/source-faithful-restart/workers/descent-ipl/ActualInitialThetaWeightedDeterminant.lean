import ActualInitialThetaGaussianHull
import ActualGroupedDeterminantNormalization
import ActualLocalMuRealification

/-!
# ORIGINAL initial-Theta hulls: grouped source-weighted native determinants

III Remark3.1.1(iii)-(iv), Remark3.9.5(vii)(Ob3), Theorem3.11(i).
The tuples, chosen completion fields, Gaussian/root/Ind2 hull units and
integer weights here are ALL the existing original InitialThetaData objects.
We group by the ORIGINAL selected0 Fmod place. Every remaining source tuple
is retained; no arbitrary index family, degree, unit coefficient or scalar
weight substitutes for those inputs. Native completion units are retained
before embedding into Qpbar and before the own-stage mu quotient.

This is the actual Gaussian/Ind2 subfamily application, not the entire U.
Finite support across all rational primes, actual original arch hull data,
and identification with the source's original marked globally glued family
are not silently installed as assumptions or concluded here.
-/

noncomputable section
universe u
namespace Iut.SourceFaithful.ActualInitialThetaWeightedDeterminant

open NumberField Module CategoryTheory Iut.LocalConstruct Iut.Frobenioid
open ActualTautologicalLogFrobenioid ActualInitialThetaGaussianPilot
open ActualInitialThetaSourcePacket ActualSelectedFactorStructure
open ActualLocalFieldRealization
open scoped Pointwise

variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG) (p : Nat.Primes) (L : NativeLogarithm p)
variable (htwo : Iut.TwoTorsionRational D) (i : GaussianLabel D)

abbrev Tail := Fin (i.val + 1) → ModFiber D p

/-- EXACT original place product with only label0 held fixed. -/
def tuple (w : ModFiber D p) (tail : Tail D p i) : SourceTuple D p i :=
  Fin.cases w tail

@[simp] theorem tuple_zero (w : ModFiber D p) (tail : Tail D p i) :
    tuple D p i w tail (ActualInitialThetaGaussianHull.zeroLabel D i) = w := rfl

@[simp] theorem tuple_succ (w : ModFiber D p) (tail : Tail D p i) (a : Fin (i.val + 1)) :
    tuple D p i w tail a.succ = tail a := rfl

/-- All original tuples occur: no source summand is discarded by the grouping. -/
theorem tuple_reconstruct (t : SourceTuple D p i) :
    tuple D p i (t (ActualInitialThetaGaussianHull.zeroLabel D i)) (fun a => t a.succ) = t := by
  funext a
  refine Fin.cases ?_ (fun a => ?_) a <;> rfl

/-- The original selected0 completion, before any unit quotient. -/
abbrev NativeField (w : ModFiber D p) := completionAt D.Kt (D.V.sectFin w.val)

local instance nativePrime (w : ModFiber D p) :
    Fact (residueChar (D.V.sectFin w.val) = p) :=
  ⟨(Iut.residueChar_eq_of_liesOver (D.V.sectFin_liesOver w.val)).trans w.property⟩

local instance nativePadic (w : ModFiber D p) : Algebra ℚ_[p] (NativeField D p w) :=
  padicAlgebra (nativePrime D p w).out

/-- This block is the ORIGINAL arithmetic tensor summand; no model packet. -/
abbrev Block (w : ModFiber D p) (tail : Tail D p i) :=
  Tensor D.Kt (.finite p) (places D p i (tuple D p i w tail))

local instance nativeBlockAlgebra (w : ModFiber D p) (tail : Tail D p i) :
    Algebra (NativeField D p w) (Block D p i w tail) :=
  selectedAlgebra p (places D p i (tuple D p i w tail))
    (ActualInitialThetaGaussianHull.zeroLabel D i)

/-- Actual ORIGINAL Gaussian/Ind2 least-hull generator, retained literally. -/
def blockHull (w : ModFiber D p) (tail : Tail D p i) : (Block D p i w tail)ˣ :=
  ActualInitialThetaGaussianHull.hullUnit D p L htwo i (tuple D p i w tail)

/-- Exact integer weight of THIS original place tuple. -/
def weight (w : ModFiber D p) (tail : Tail D p i) : ℕ :=
  determinantWeight D p i (tuple D p i w tail)

/-- Source N_v clearing holds on each actual member, with the SAME N_E. -/
theorem weight_clears (w : ModFiber D p) (tail : Tail D p i) :
    normalizationDegree D p i (tuple D p i w tail) * weight D p i w tail =
      ActualSourceDeterminantWeights.sourceDenominator p (chosen D p i) :=
  normalization_clears D p i (tuple D p i w tail)

/-- The true relative hull determinant in the native selected completion. -/
def blockCoefficient (w : ModFiber D p) (tail : Tail D p i) : (NativeField D p w)ˣ :=
  ActualHullFrobenioidObject.determinantCoefficient p
    (places D p i (tuple D p i w tail)) (ActualInitialThetaGaussianHull.zeroLabel D i)
    (blockHull D p L htwo i w tail)

/-- The actual weighted tensor-product determinant generator, BEFORE mu. -/
def coefficient (w : ModFiber D p) : (NativeField D p w)ˣ :=
  ∏ tail : Tail D p i, blockCoefficient D p L htwo i w tail ^ weight D p i w tail

/-- Exact selected-field block dimension, with the actual scalar embedding. -/
def blockRank (w : ModFiber D p) (tail : Tail D p i) : ℕ :=
  Module.finrank (NativeField D p w) (Block D p i w tail)

/-- The native tensor power is DERIVED on this original grouped family. -/
def nativePower (w : ModFiber D p) : ℕ :=
  ∑ tail : Tail D p i, weight D p i w tail * blockRank D p i w tail

/-- An actual scalar acts through the original selected0 tensor-factor map. -/
def scalarBlock (w : ModFiber D p) (tail : Tail D p i) (s : (NativeField D p w)ˣ) :
    (Block D p i w tail)ˣ :=
  Units.map (selectedEmbedding p (places D p i (tuple D p i w tail))
    (ActualInitialThetaGaussianHull.zeroLabel D i)).toMonoidHom s

/-- Determinant covariance is computed on the actual original blocks. -/
theorem block_scalar_coefficient (w : ModFiber D p) (tail : Tail D p i)
    (s : (NativeField D p w)ˣ) :
    Units.map (Algebra.norm (NativeField D p w))
      (scalarBlock D p i w tail s * blockHull D p L htwo i w tail) =
        s ^ blockRank D p i w tail * blockCoefficient D p L htwo i w tail := by
  apply Units.ext
  change Algebra.norm (NativeField D p w)
    (algebraMap (NativeField D p w) (Block D p i w tail) (s : NativeField D p w) *
      (blockHull D p L htwo i w tail : Block D p i w tail)) = _
  rw [map_mul, Algebra.norm_algebraMap]
  rfl

/-- Actual simultaneous native line scalar action on the ORIGINAL weighted blocks. -/
def scalarCoefficient (w : ModFiber D p) (s : (NativeField D p w)ˣ) : (NativeField D p w)ˣ :=
  ∏ tail : Tail D p i,
    (Units.map (Algebra.norm (NativeField D p w))
      (scalarBlock D p i w tail s * blockHull D p L htwo i w tail)) ^ weight D p i w tail

/-- Exact M covariance; no positive integer is inserted by calibration. -/
theorem coefficient_scalar (w : ModFiber D p) (s : (NativeField D p w)ˣ) :
    scalarCoefficient D p L htwo i w s =
      s ^ nativePower D p i w * coefficient D p L htwo i w := by
  classical
  unfold scalarCoefficient
  calc
    (∏ tail : Tail D p i,
      (Units.map (Algebra.norm (NativeField D p w))
        (scalarBlock D p i w tail s * blockHull D p L htwo i w tail)) ^ weight D p i w tail) =
        ∏ tail : Tail D p i,
          (s ^ blockRank D p i w tail * blockCoefficient D p L htwo i w tail) ^ weight D p i w tail := by
      apply Finset.prod_congr rfl
      intro tail _
      exact congrArg (fun x => x ^ weight D p i w tail)
        (block_scalar_coefficient D p L htwo i w tail s)
    _ = _ := by
      simp only [mul_pow, Finset.prod_mul_distrib]
      congr 1
      calc
        (∏ tail : Tail D p i, (s ^ blockRank D p i w tail) ^ weight D p i w tail) =
            ∏ tail : Tail D p i, s ^ (weight D p i w tail * blockRank D p i w tail) := by
          apply Finset.prod_congr rfl
          intro tail _
          rw [← pow_mul, Nat.mul_comm]
        _ = _ := Finset.prod_pow_eq_pow_sum _ _ _

/-- Genuine roots-of-unity ambiguity remains a roots-of-unity ambiguity after weighting. -/
theorem coefficient_root_twist (w : ModFiber D p) (s : (NativeField D p w)ˣ)
    (N : ℕ) (hs : s ^ N = 1) :
    (scalarCoefficient D p L htwo i w s / coefficient D p L htwo i w) ^ N = 1 := by
  rw [coefficient_scalar, mul_div_cancel_right]
  rw [← pow_mul, Nat.mul_comm, pow_mul, hs, one_pow]

/-- The selected completion is realized in Qpbar, without discarding its native coefficient. -/
def localField (w : ModFiber D p) := completionImage p (D.V.sectFin w.val)

def fieldCoefficient (w : ModFiber D p) : (localField D p w)ˣ :=
  Units.map (completionImageEquiv p (D.V.sectFin w.val)).toMonoidHom
    (coefficient D p L htwo i w)

def ambientCoefficient (w : ModFiber D p) : (PadicAlgCl p)ˣ :=
  Units.map (completionEmbedding p (D.V.sectFin w.val)).toMonoidHom
    (coefficient D p L htwo i w)

@[simp] theorem fieldCoefficient_val (w : ModFiber D p) :
    (((fieldCoefficient D p L htwo i w : (localField D p w)ˣ) : localField D p w) : PadicAlgCl p) =
      (ambientCoefficient D p L htwo i w : PadicAlgCl p) := rfl

theorem ambientCoefficient_fixed (w : ModFiber D p)
    (σ : PAdicGalois.GK p (localField D p w)) :
    σ (ambientCoefficient D p L htwo i w : PadicAlgCl p) = ambientCoefficient D p L htwo i w :=
  σ.commutes (fieldCoefficient D p L htwo i w : localField D p w)

/-- Inverse determinant orientation is retained from the source's actual lattice convention. -/
def divisor (w : ModFiber D p) : PAdicGalois.gammaQ :=
  ⟨-PAdicGalois.ord p (Additive.ofMul (ambientCoefficient D p L htwo i w)),
    PAdicGalois.gammaQ.neg_mem (ord_mem_gammaQ p (ambientCoefficient D p L htwo i w))⟩

/-- Concrete original source-weighted local object over the FULL native Galois category. -/
def determinantObject (w : ModFiber D p) : PAdicGalois.FrobPf p (localField D p w) :=
  ⟨OrbitObj.top, divisor D p L htwo i w⟩

@[simp] theorem determinantObject_base (w : ModFiber D p) :
    (determinantObject D p L htwo i w).base = OrbitObj.top := rfl

@[simp] theorem determinantObject_divisor (w : ModFiber D p) :
    ((determinantObject D p L htwo i w).α : ℝ) =
      -PAdicGalois.ord p (Additive.ofMul (ambientCoefficient D p L htwo i w)) := rfl

end Iut.SourceFaithful.ActualInitialThetaWeightedDeterminant
