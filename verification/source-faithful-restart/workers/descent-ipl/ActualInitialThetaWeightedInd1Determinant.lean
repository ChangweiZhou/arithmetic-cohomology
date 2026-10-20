import ActualInitialThetaWeightedInd1

/-!
# Original full nonarchimedean Ind1 hulls: native weighted determinant objects

The input hulls are the LEAST hulls proved for the original source-correlated
Gaussian/Ind2 family after every original full categorical procession Ind1
choice.  The original actual selected0 completion, all remaining original
place tuples and the integer weights normalizationDegree*weight=N_E are
retained.  The actual native determinant units are formed BEFORE embedding
in Qpbar and BEFORE the own-fixed-group mu quotient.

This is the nonarchimedean categorical-Ind1 extension.  The full all-integer
log/Ind3 family, arch procession action and fixed-q marked identification
are separate.  No finite support or final comparison is assumed here.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualInitialThetaWeightedInd1Determinant
open NumberField Module CategoryTheory Iut.LocalConstruct Iut.Frobenioid
open ActualTautologicalLogFrobenioid ActualInitialThetaGaussianPilot
open ActualInitialThetaSourcePacket ActualSelectedFactorStructure
open ActualInitialThetaWeightedDeterminant ActualLocalFieldRealization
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

/-- Actual derived full-procession arithmetic hull, at the SAME original tuple. -/
def blockHull (w : ModFiber D p) (tail : Tail D p i) : (Block D p i w tail)ˣ :=
  ActualInitialThetaWeightedInd1.hullUnit D logs p htwo i R (tuple D p i w tail)

/-- Actual relative determinant in the ORIGINAL selected0 completion. -/
def blockCoefficient (w : ModFiber D p) (tail : Tail D p i) : (NativeField D p w)ˣ :=
  ActualHullFrobenioidObject.determinantCoefficient p
    (places D p i (tuple D p i w tail)) (ActualInitialThetaGaussianHull.zeroLabel D i)
    (blockHull D logs htwo i R p w tail)

/-- Native full-Ind1 weighted determinant, with every original source tuple retained. -/
def coefficient (w : ModFiber D p) : (NativeField D p w)ˣ :=
  ∏ tail : Tail D p i,
    blockCoefficient D logs htwo i R p w tail ^ weight D p i w tail

/-- The covariance exponent is the SAME actual tensor rank/weight sum as before. -/
theorem block_scalar_coefficient (w : ModFiber D p) (tail : Tail D p i)
    (s : (NativeField D p w)ˣ) :
    Units.map (Algebra.norm (NativeField D p w))
      (scalarBlock D p i w tail s * blockHull D logs htwo i R p w tail) =
        s ^ blockRank D p i w tail * blockCoefficient D logs htwo i R p w tail := by
  apply Units.ext
  change Algebra.norm (NativeField D p w)
    (algebraMap (NativeField D p w) (Block D p i w tail) s *
      (blockHull D logs htwo i R p w tail).val) = _
  rw [map_mul,Algebra.norm_algebraMap]
  rfl

/-- Simultaneous native selected0 scalar action on the actual larger hulls. -/
def scalarCoefficient (w : ModFiber D p) (s : (NativeField D p w)ˣ) : (NativeField D p w)ˣ :=
  ∏ tail : Tail D p i,
    (Units.map (Algebra.norm (NativeField D p w))
      (scalarBlock D p i w tail s * blockHull D logs htwo i R p w tail)) ^ weight D p i w tail

/-- True original source-weight covariance, derived from actual norm determinants. -/
theorem coefficient_scalar (w : ModFiber D p) (s : (NativeField D p w)ˣ) :
    scalarCoefficient D logs htwo i R p w s =
      s ^ nativePower D p i w * coefficient D logs htwo i R p w := by
  classical
  unfold scalarCoefficient
  calc
    (∏ tail : Tail D p i,
      (Units.map (Algebra.norm (NativeField D p w))
        (scalarBlock D p i w tail s * blockHull D logs htwo i R p w tail)) ^
          weight D p i w tail) =
      ∏ tail : Tail D p i,
        (s ^ blockRank D p i w tail * blockCoefficient D logs htwo i R p w tail) ^
          weight D p i w tail := by
      apply Finset.prod_congr rfl
      intro tail _
      exact congrArg (fun x => x ^ weight D p i w tail)
        (block_scalar_coefficient D logs htwo i R p w tail s)
    _ = _ := by
      simp only [mul_pow,Finset.prod_mul_distrib]
      congr 1
      calc
        (∏ tail : Tail D p i, (s ^ blockRank D p i w tail) ^ weight D p i w tail) =
            ∏ tail : Tail D p i, s ^ (weight D p i w tail * blockRank D p i w tail) := by
          apply Finset.prod_congr rfl
          intro tail _
          rw [← pow_mul,Nat.mul_comm]
        _ = _ := Finset.prod_pow_eq_pow_sum _ _ _

/-- The actual native unit, then embedded into its selected finite subfield of Qpbar. -/
def fieldCoefficient (w : ModFiber D p) : (localField D p w)ˣ :=
  Units.map (completionImageEquiv p (D.V.sectFin w.val)).toMonoidHom
    (coefficient D logs htwo i R p w)

/-- Ambient image keeps the SAME coefficient; no independently chosen q value is used. -/
def ambientCoefficient (w : ModFiber D p) : (PadicAlgCl p)ˣ :=
  Units.map (completionEmbedding p (D.V.sectFin w.val)).toMonoidHom
    (coefficient D logs htwo i R p w)

@[simp] theorem fieldCoefficient_val (w : ModFiber D p) :
    (((fieldCoefficient D logs htwo i R p w).val : localField D p w) : PadicAlgCl p) =
      (ambientCoefficient D logs htwo i R p w).val := rfl

/-- The inverse native determinant has its ACTUAL rational divisor. -/
def divisor (w : ModFiber D p) : PAdicGalois.gammaQ :=
  ⟨-PAdicGalois.ord p (Additive.ofMul (ambientCoefficient D logs htwo i R p w)),
    PAdicGalois.gammaQ.neg_mem
      (ord_mem_gammaQ p (ambientCoefficient D logs htwo i R p w))⟩

/-- Full original local Galois-cover Frobenioid, not its numerical degree alone. -/
def determinantObject (w : ModFiber D p) : PAdicGalois.FrobPf p (localField D p w) :=
  ⟨OrbitObj.top,divisor D logs htwo i R p w⟩

@[simp] theorem determinantObject_base (w : ModFiber D p) :
    (determinantObject D logs htwo i R p w).base = OrbitObj.top := rfl

@[simp] theorem determinantObject_divisor (w : ModFiber D p) :
    ((determinantObject D logs htwo i R p w).α : ℝ) =
      -PAdicGalois.ord p (Additive.ofMul (ambientCoefficient D logs htwo i R p w)) := rfl

/-- The original full-Ind1 object at EVERY actual finite place, using that place's packet. -/
def allFiniteObject (w : FinitePlace (ModField D)) :
    ActualNonarchGlobalCollection.LocalOrdinary D.V.sectFin w :=
  determinantObject D logs htwo i R (ActualNonarchGlobalCollection.placePrime w) ⟨w,rfl⟩

@[simp] theorem allFiniteObject_base (w : FinitePlace (ModField D)) :
    (allFiniteObject D logs htwo i R w).base = OrbitObj.top := rfl

end Iut.SourceFaithful.ActualInitialThetaWeightedInd1Determinant
