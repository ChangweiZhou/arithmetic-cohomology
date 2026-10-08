import RequestProject.Parshin.PrymCorrelatedPacket.RankNormalization
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.PrymCommonCover

/-! The finite group and rank arithmetic are constructed here. Geometric
identification with the maximal mod-two Abel--Jacobi cover, the standard
cohomological dimensions, Farkas--Ludwig's single-root class formula and
ramification census are realization inputs. Picard-class identities do not
construct an integral Hermitian isometry or a one-sided degree bound. -/

abbrev DeckGroup (g : ℕ) := Fin (2 * g) → ZMod 2

def coverDegree (g : ℕ) : ℕ := 4 ^ g
def rootCount (g : ℕ) : ℕ := coverDegree g - 1
def coverGenus (g : ℕ) : ℕ := coverDegree g * (g - 1) + 1

theorem deckGroup_card (g : ℕ) : Fintype.card (DeckGroup g) = coverDegree g := by
  simp only [DeckGroup, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  simp [coverDegree, pow_mul]

theorem rootCount_genus_three : rootCount 3 = 63 := by decide
theorem coverDegree_genus_three : coverDegree 3 = 64 := by decide
theorem coverGenus_genus_three : coverGenus 3 = 129 := by decide

theorem cover_hodge_dimension (g d : ℕ) (hg : 1 ≤ g) (hd : 1 ≤ d) :
    g + (d - 1) * (g - 1) = d * (g - 1) + 1 := by
  calc
    _ = (g - 1 + 1) + (d - 1) * (g - 1) := by rw [Nat.sub_add_cancel hg]
    _ = (d - 1 + 1) * (g - 1) + 1 := by ring
    _ = _ := by rw [Nat.sub_add_cancel hd]

theorem cover_bicanonical_dimension (g d : ℕ) :
    d * (3 * (g - 1)) = 3 * (d * (g - 1)) := by ring

theorem genus_three_dimension_checks :
    3 + 63 * 2 = 129 ∧ 64 * 6 = 384 := by norm_num

theorem rank_normalization_six (g N : ℕ) (hg : 2 ≤ g) (hN : 0 < N) :
    PrymCorrelatedPacket.generalRankWeight g N * (g : ℝ) = 6 / (N : ℝ) :=
  PrymCorrelatedPacket.rank_weight_times_block_exponent g N hg hN

section AdditiveLines
variable {P : Type*} [AddCommGroup P]

/-- Additive notation in a group of algebraic line classes. This does not
forget a metric correction by identifying it with a real degree. -/
def packetLineClass (N : ℕ) (lambdaTwo rootNorm : P) : P :=
  N • lambdaTwo - (6 : ℕ) • rootNorm

def coverDefectClass (d : ℕ) (lambdaOne lambdaCover : P) : P :=
  lambdaCover - d • lambdaOne

/-- The determinant-of-cohomology direct-sum comparison retains both
cohomological degrees in `lambdaOne`. The tensor-class rearrangement works
for every number of roots, not just sixty-three. -/
theorem common_cover_packet_class (N : ℕ) (lambdaOne lambdaTwo rootNorm lambdaCover : P)
    (hCover : lambdaCover = lambdaOne + rootNorm) :
    packetLineClass N lambdaTwo rootNorm =
      N • (lambdaTwo - (6 : ℕ) • lambdaOne) -
        (6 : ℕ) • coverDefectClass (N + 1) lambdaOne lambdaCover := by
  rw [hCover]
  simp only [packetLineClass, coverDefectClass, nsmul_sub, nsmul_add,
    add_nsmul, one_nsmul]
  have hc : N • ((6 : ℕ) • lambdaOne) = (6 : ℕ) • (N • lambdaOne) := by
    simp only [smul_smul, Nat.mul_comm]
  rw [hc]
  abel

end AdditiveLines

/-- Elementary coefficient identities used after the standard partial
compactification Prym class formula. They are not positivity statements. -/
theorem packet_class_coefficients (N r : ℚ) :
    N * 13 - 6 * N = 7 * N ∧ -N + 6 * r = -(N - 6 * r) := by
  constructor <;> ring

theorem boundary_coefficient (g : ℕ) (hg : 2 ≤ g) :
    (rootCount g : ℚ) - 6 * (4 : ℚ) ^ (g - 2) =
      10 * (4 : ℚ) ^ (g - 2) - 1 := by
  have hpow : (4 : ℚ) ^ g = 16 * (4 : ℚ) ^ (g - 2) := by
    have hsum : g = (g - 2) + 2 := by omega
    conv_lhs => rw [hsum]
    rw [pow_add]
    norm_num
    ring
  have hp : 1 ≤ coverDegree g := by
    have hpos : 0 < coverDegree g := by unfold coverDegree; positivity
    exact hpos
  change ((coverDegree g - 1 : ℕ) : ℚ) - 6 * (4 : ℚ) ^ (g - 2) = _
  rw [Nat.cast_sub hp]
  simp only [Nat.cast_one, coverDegree, Nat.cast_pow, Nat.cast_ofNat]
  rw [hpow]
  ring

section RationalPicard
variable {P : Type*} [AddCommGroup P] [Module ℚ P]

/-- Starting from the established bicanonical and norm-Prym class inputs,
the packet has the announced class. The two identities here are classical
geometric class comparisons, not the desired arithmetic upper bound. -/
theorem packet_partial_picard (g : ℕ) (hg : 2 ≤ g) (lambda delta lambdaTwo rootNorm : P)
    (hTwo : lambdaTwo = (13 : ℚ) • lambda - delta)
    (hNorm : rootNorm = (rootCount g : ℚ) • lambda - (4 : ℚ) ^ (g - 2) • delta) :
    (rootCount g : ℚ) • lambdaTwo - (6 : ℚ) • rootNorm =
      (7 * (rootCount g : ℚ)) • lambda -
        (10 * (4 : ℚ) ^ (g - 2) - 1) • delta := by
  rw [hTwo, hNorm]
  calc
    _ = (7 * (rootCount g : ℚ)) • lambda -
      ((rootCount g : ℚ) - 6 * (4 : ℚ) ^ (g - 2)) • delta := by module
    _ = _ := by rw [boundary_coefficient g hg]

theorem genus_three_partial_picard (lambda delta lambdaTwo rootNorm : P)
    (hTwo : lambdaTwo = (13 : ℚ) • lambda - delta)
    (hNorm : rootNorm = (63 : ℚ) • lambda - (4 : ℚ) • delta) :
    (63 : ℚ) • lambdaTwo - (6 : ℚ) • rootNorm =
      (441 : ℚ) • lambda - (39 : ℚ) • delta := by
  rw [hTwo, hNorm]
  module

end RationalPicard

section SingleRootPushforward
variable {P Q : Type*} [AddCommGroup P] [Module ℚ P]
  [AddCommGroup Q] [Module ℚ Q]

/-- Recombine the classical single-root boundary comparison through the
actual additive push-forward operation. The norm-Prym boundary coefficient
is deduced from the degree and ramification census, rather than supplied. -/
theorem norm_prym_class_from_single_root (g : ℕ) (hg : 2 ≤ g)
    (push : P →ₗ[ℚ] Q) (lambdaRoot ramification prymRoot : P) (lambda delta : Q)
    (hSingle : prymRoot = lambdaRoot - (1 / 4 : ℚ) • ramification)
    (hDegree : push lambdaRoot = (rootCount g : ℚ) • lambda)
    (hRamification : push ramification = (4 : ℚ) ^ (g - 1) • delta) :
    push prymRoot = (rootCount g : ℚ) • lambda - (4 : ℚ) ^ (g - 2) • delta := by
  have hp : (1 / 4 : ℚ) * (4 : ℚ) ^ (g - 1) = (4 : ℚ) ^ (g - 2) := by
    have he : g - 1 = (g - 2) + 1 := by omega
    rw [he, pow_add]
    norm_num
    ring
  rw [hSingle, map_sub, map_smul, hDegree, hRamification, smul_smul, hp]

theorem packet_partial_picard_from_single_root (g : ℕ) (hg : 2 ≤ g)
    (push : P →ₗ[ℚ] Q) (lambdaRoot ramification prymRoot : P)
    (lambda delta lambdaTwo : Q)
    (hTwo : lambdaTwo = (13 : ℚ) • lambda - delta)
    (hSingle : prymRoot = lambdaRoot - (1 / 4 : ℚ) • ramification)
    (hDegree : push lambdaRoot = (rootCount g : ℚ) • lambda)
    (hRamification : push ramification = (4 : ℚ) ^ (g - 1) • delta) :
    (rootCount g : ℚ) • lambdaTwo - (6 : ℚ) • push prymRoot =
      (7 * (rootCount g : ℚ)) • lambda -
        (10 * (4 : ℚ) ^ (g - 2) - 1) • delta :=
  packet_partial_picard g hg lambda delta lambdaTwo (push prymRoot) hTwo
    (norm_prym_class_from_single_root g hg push lambdaRoot ramification prymRoot
      lambda delta hSingle hDegree hRamification)

end SingleRootPushforward
end ArithCoh.Parshin.PrymCommonCover
