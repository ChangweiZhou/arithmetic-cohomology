import ActualInitialThetaWeightedDeterminant

/-!
# Common native powers DERIVED on the ORIGINAL initial-Theta tuples

This directly specializes III3.1.1's source normalization to the actual D.V
section, capsule Fin(i+2), actual hull determinant blocks and exact weights.
It proves d0*M_w=N_E*(sum actual Fmod completion degrees)^(i+1), independent
of w, without replacing those actual completion degrees by e*f or inserting
a desired numerical bound. This is the local-prime common-power stage;
the common sufficiently divisible global root system remains separate.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualInitialThetaWeightedPower

open NumberField Module Iut.LocalConstruct
open ActualTautologicalLogFrobenioid ActualInitialThetaGaussianPilot
open ActualInitialThetaSourcePacket ActualSelectedFactorStructure
open ActualInitialThetaWeightedDeterminant ActualCompletionTower

variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG) (p : Nat.Primes) (i : GaussianLabel D)

local instance modPadic (w : ModFiber D p) : Algebra ℚ_[p] (completionAt (ModField D) w.val) :=
  padicAlgebra w.property
local instance selectedPrime (w : ModFiber D p) : Fact (residueChar (D.V.sectFin w.val) = p) :=
  ⟨(Iut.residueChar_eq_of_liesOver (D.V.sectFin_liesOver w.val)).trans w.property⟩
local instance selectedPadic (w : ModFiber D p) : Algebra ℚ_[p] (NativeField D p w) :=
  padicAlgebra (selectedPrime D p w).out
local instance towerBasePrime (w : ModFiber D p) : Fact (residueChar w.val = p) := ⟨w.property⟩
local instance towerLiesOver (w : ModFiber D p) :
    Fact (FinitePlace.LiesOver (D.V.sectFin w.val) w.val) := ⟨D.V.sectFin_liesOver w.val⟩

/-- Native degree of the actual Fmod completion. -/
def baseRank (w : ModFiber D p) : ℕ := Module.finrank ℚ_[p] (completionAt (ModField D) w.val)

theorem baseRank_pos (w : ModFiber D p) : 0 < baseRank D p w := by
  haveI := finite_padicAlgebra w.property
  exact Module.finrank_pos

def chosenRank (w : ModFiber D p) : ℕ := Module.finrank ℚ_[p] (NativeField D p w)

/-- Exact extension degree along ORIGINAL D.V.sectFin. -/
def selectedDegree (w : ModFiber D p) : ℕ := localDegree w.val (D.V.sectFin w.val)

theorem chosenRank_tower (w : ModFiber D p) :
    chosenRank D p w = baseRank D p w * selectedDegree D p w :=
  localDegree_tower p w.val (D.V.sectFin w.val)

local instance selectedAlgebra (w : ModFiber D p) (tail : Tail D p i) :
    Algebra (NativeField D p w) (Block D p i w tail) :=
  ActualSelectedFactorStructure.selectedAlgebra p (places D p i (tuple D p i w tail))
    (ActualInitialThetaGaussianHull.zeroLabel D i)

set_option backward.isDefEq.respectTransparency false in
/-- Absolute dimension of EACH actual original source tensor summand. -/
theorem packetRank_product (w : ModFiber D p) (tail : Tail D p i) :
    Module.finrank ℚ_[p] (Block D p i w tail) =
      ∏ a : Label D i, chosenRank D p (tuple D p i w tail a) := by
  classical
  letI : DecidableEq (Label D i) := fun a b => Classical.propDecidable (a = b)
  change Module.finrank (baseField (.finite p))
    (Tensor D.Kt (.finite p) (places D p i (tuple D p i w tail))) = _
  rw [finrank_tensor_eq_card, Fintype.card_pi]
  simp only [Fintype.card_fin]
  apply Finset.prod_congr rfl
  intro a _
  letI : Algebra ℚ_[p] (completionAt D.Kt (finPart D.Kt (places D p i (tuple D p i w tail) a))) :=
    padicAlgebra (placesOver D p i (tuple D p i w tail) a).out.residueChar_finPart
  exact (completionAlgEquivFactor p (places D p i (tuple D p i w tail) a)
    (placesOver D p i (tuple D p i w tail) a).out).toLinearEquiv.finrank_eq.symm

theorem nativeRank_tower (w : ModFiber D p) (tail : Tail D p i) :
    chosenRank D p w * blockRank D p i w tail =
      Module.finrank ℚ_[p] (Block D p i w tail) := by
  let c := places D p i (tuple D p i w tail)
  let j := ActualInitialThetaGaussianHull.zeroLabel D i
  letI : Algebra ℚ_[p] (SelectedField c j) := ActualSelectedFactorStructure.selectedPadicAlgebra p c j
  letI : Algebra (SelectedField c j) (Block D p i w tail) :=
    ActualSelectedFactorStructure.selectedAlgebra p c j
  letI := ActualSelectedFactorStructure.selectedScalarTower p c j
  letI := finite_padicAlgebra (placesOver D p i (tuple D p i w tail) j).out.residueChar_finPart
  letI := ActualSelectedFactorStructure.selected_finite p c j
  exact Module.finrank_mul_finrank ℚ_[p] (SelectedField c j) (Block D p i w tail)

/-- Exact N_v of the existing original source packet, now exposed as a degree product. -/
theorem normalizationDegree_eq (t : SourceTuple D p i) :
    normalizationDegree D p i t = ∏ a : Label D i, selectedDegree D p (t a) := rfl

theorem tupleDegree_factor (t : SourceTuple D p i) :
    (∏ a : Label D i, chosenRank D p (t a)) =
      normalizationDegree D p i t * ∏ a : Label D i, baseRank D p (t a) := by
  rw [normalizationDegree_eq, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a _
  rw [chosenRank_tower, Nat.mul_comm]

def baseDegreeSum : ℕ := ∑ w : ModFiber D p, baseRank D p w

def commonPower : ℕ :=
  ActualSourceDeterminantWeights.sourceDenominator p (chosen D p i) *
    baseDegreeSum D p ^ (i.val + 1)

/-- Per-original-tuple cancellation, preserving the selected extension degree. -/
theorem weightedRank_cancel (w : ModFiber D p) (tail : Tail D p i) :
    selectedDegree D p w * (weight D p i w tail * blockRank D p i w tail) =
      ActualSourceDeterminantWeights.sourceDenominator p (chosen D p i) *
        ∏ a : Fin (i.val + 1), baseRank D p (tail a) := by
  have ht := nativeRank_tower D p i w tail
  rw [packetRank_product, tupleDegree_factor, Fin.prod_univ_succ] at ht
  have hd := chosenRank_tower D p w
  have hw := weight_clears D p i w tail
  have hf := baseRank_pos D p w
  simp only [tuple, Fin.cases_zero, Fin.cases_succ] at ht
  rw [hd] at ht
  apply Nat.eq_of_mul_eq_mul_left hf
  calc
    _ = weight D p i w tail *
        ((baseRank D p w * selectedDegree D p w) * blockRank D p i w tail) := by ring
    _ = weight D p i w tail *
        (normalizationDegree D p i (tuple D p i w tail) *
          (baseRank D p w * ∏ a : Fin (i.val + 1), baseRank D p (tail a))) := by rw [ht]
    _ = _ := by rw [← mul_assoc, Nat.mul_comm _ (normalizationDegree D p i _), hw]; ring

/-- The source-normalized common power is INDEPENDENT of the selected0 place. -/
theorem nativePower_common (w : ModFiber D p) :
    selectedDegree D p w * nativePower D p i w = commonPower D p i := by
  classical
  unfold nativePower commonPower
  rw [Finset.mul_sum]
  calc
    _ = ∑ tail : Tail D p i,
        ActualSourceDeterminantWeights.sourceDenominator p (chosen D p i) *
          ∏ a : Fin (i.val + 1), baseRank D p (tail a) := by
      apply Finset.sum_congr rfl
      intro tail _
      exact weightedRank_cancel D p i w tail
    _ = ActualSourceDeterminantWeights.sourceDenominator p (chosen D p i) *
        (∑ tail : Tail D p i, ∏ a : Fin (i.val + 1), baseRank D p (tail a)) :=
      (Finset.mul_sum _ _ _).symm
    _ = _ := by
      have hs : (∑ tail : Tail D p i, ∏ a : Fin (i.val + 1), baseRank D p (tail a)) =
          ∏ _a : Fin (i.val + 1), ∑ v : ModFiber D p, baseRank D p v := by
        have hi : @Finset.univ (Tail D p i)
              (ActualSourceDeterminantWeights.packetIndex_fintype (A := Fin (i.val + 1)) (F := ModField D) p) =
            @Finset.univ (Tail D p i) Pi.instFintype := by ext x; simp only [Finset.mem_univ]
        rw [hi]
        exact (Fintype.prod_sum (fun (_a : Fin (i.val + 1)) (v : ModFiber D p) => baseRank D p v)).symm
      rw [hs]
      simp only [baseDegreeSum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- No fractional native tensor power is inferred. -/
theorem selectedDegree_dvd_common (w : ModFiber D p) :
    selectedDegree D p w ∣ commonPower D p i := by
  rw [← nativePower_common D p i w]
  exact dvd_mul_right _ _

end Iut.SourceFaithful.ActualInitialThetaWeightedPower
