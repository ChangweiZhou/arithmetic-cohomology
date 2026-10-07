import RequestProject.Parshin.PrymAdelicPacket.FractionalPacket
import Mathlib.Tactic

/-!
An actual arithmetic comparison line and a lossless Petri section ledger.

The smooth genus-three class calculation is 441 lambda = 49 (9 lambda).
The geometric Petri line is det(f_* omega^2) times det(f_* omega)^(-4).
Its canonical determinant section is nonzero for a nonhyperelliptic generic
curve, and its finite order can include an interior hyperelliptic contribution.
See de Jong, On the height of Gross--Schoen cycles in genus three,
Propositions 9.1--9.3 and 9.6: https://arxiv.org/pdf/1711.02990 .
In the geometric adapter, Proposition 9.6 identifies the Petri order with
the hyperelliptic-closure multiplicity plus twice the separating-node cost.

Here all arithmetic lines are actual metrized fractional ideals. Their
comparison line is constructed, and its degree is proved using the existing
product-formula section theorem. The quantity called interiorSectionCost is
the exact residual of the finite section contribution after subtracting a
specified boundary contribution; its identification with a nonnegative
Horikawa index is an external geometric input, not a Lean assertion.

The class statements below are elementary consequences of supplied class
relations. They construct no curve, determinant-of-cohomology sheaf, Deligne
pairing, Mumford isomorphism, or geometric comparison isomorphism. In
particular, the actual comparison line is not asserted to be boundary
supported or to have bounded degree.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField

namespace ArithCoh.Parshin.PrymAdelicPacket

section Classes

variable {G : Type*} [AddCommGroup G]

/-- Numerical class of the determinant-cohomology tensor packet. -/
def packetClass (target : G) (roots : Fin 63 → G) : G :=
  63 • target - 6 • ∑ i, roots i

/-- Numerical class of the ordinary genus-three Petri determinant line. -/
def petriClass (target hodge : G) : G := target - 4 • hodge

theorem class_coefficients : (63 * 13 - 6 * 63 : ℤ) = 441 ∧
    (441 : ℤ) = 49 * 9 := by norm_num

/-- Smooth class relations, if geometrically supplied, give this match. -/
theorem smooth_class_match (target hodge : G) (roots : Fin 63 → G)
    (hTarget : target = 13 • hodge) (hRoots : ∀ i, roots i = hodge) :
    packetClass target roots = 49 • petriClass target hodge := by
  have hs : (∑ i, roots i) = 63 • hodge := by simp [hRoots]
  rw [packetClass, petriClass, hs, hTarget]
  simp only [nsmul_sub, smul_smul]
  abel

/-- Twelfth-power relations suffice even in a class group with torsion.
For the geometry these relations still need determinant Riemann--Roch and
an honest square-trivial root line; a rational Picard-class computation
alone does not supply an isomorphism with the stated tensor power. -/
theorem twelfth_power_class_match (target hodge : G) (roots : Fin 63 → G)
    (hTarget : (12 : ℕ) • target = 156 • hodge)
    (hRoots : ∀ i, (12 : ℕ) • roots i = 12 • hodge) :
    (12 : ℕ) • packetClass target roots =
      (588 : ℕ) • petriClass target hodge := by
  have hs : (12 : ℕ) • (∑ i, roots i) = 756 • hodge := by
    rw [Finset.smul_sum]
    simp only [hRoots, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_smul]
    norm_num
  have ht : (756 : ℕ) • target = 9828 • hodge := by
    calc
      (756 : ℕ) • target = (63 : ℕ) • ((12 : ℕ) • target) := by
        simp only [smul_smul]; norm_num
      _ = 9828 • hodge := by rw [hTarget]; simp only [smul_smul]; norm_num
  have hp : (588 : ℕ) • target = 7644 • hodge := by
    calc
      (588 : ℕ) • target = (49 : ℕ) • ((12 : ℕ) • target) := by
        simp only [smul_smul]; norm_num
      _ = 7644 • hodge := by rw [hTarget]; simp only [smul_smul]; norm_num
  calc
    (12 : ℕ) • packetClass target roots =
        (756 : ℕ) • target - (6 : ℕ) • ((12 : ℕ) • ∑ i, roots i) := by
      simp only [packetClass, nsmul_sub, smul_smul]
      norm_num
    _ = (5292 : ℕ) • hodge := by rw [ht, hs]; simp only [smul_smul]; abel
    _ = (588 : ℕ) • petriClass target hodge := by
      simp only [petriClass, nsmul_sub, smul_smul]
      rw [hp]
      abel

end Classes

section Arithmetic

variable {K : Type*} [Field K] [NumberField K]
open MetrizedFractionalLine

/-- Actual arithmetic quotient H^m tensor (P^(49m)) dual. It retains all
boundary, vertical, integral and metric discrepancies between the lines. -/
def petriComparisonLine (H P : MetrizedFractionalLine K) (m : ℕ) :
    MetrizedFractionalLine K :=
  (H.tensorPower m).tensor ((P.tensorPower (49 * m)).dual)

theorem petriComparisonLine_degree (H P : MetrizedFractionalLine K) (m : ℕ) :
    (petriComparisonLine H P m).degree =
      (m : ℝ) * H.degree - (49 * m : ℝ) * P.degree := by
  simp only [petriComparisonLine, tensor_degree, tensorPower_degree, dual_degree,
    Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- A single nonzero rational section s of P is used at every place. The
specified boundary contribution is not a family of independent local frames. -/
def interiorSectionCost (P : MetrizedFractionalLine K) (s : K)
    (boundary : ℝ) : ℝ := P.finiteSectionDegree s - boundary

/-- The remaining cost includes the archimedean norm of that same section
and the degree of the actual comparison line. -/
def petriRemainingCost (H P : MetrizedFractionalLine K) (m : ℕ)
    (s : K) (boundary : ℝ) : ℝ :=
  (49 * m : ℝ) * (boundary - P.infiniteSectionLogNorm s) +
    (petriComparisonLine H P m).degree

/-- Powered degree decomposition, derived from actual tensor degrees and
the number-field product formula rather than supplied as a ledger axiom. -/
theorem powered_common_section_decomposition (H P : MetrizedFractionalLine K)
    (m : ℕ) {s : K} (hs : s ≠ 0) (boundary : ℝ) :
    (m : ℝ) * H.degree =
      (49 * m : ℝ) * interiorSectionCost P s boundary +
        petriRemainingCost H P m s boundary := by
  rw [petriRemainingCost, petriComparisonLine_degree, interiorSectionCost,
    P.degree_eq_section hs]
  ring

/-- This is the exact extra budget needed for the interior term. An upper
bound on the remaining boundary/metric cost by itself is not this condition. -/
theorem powered_budget_iff_interior (H P : MetrizedFractionalLine K)
    (m : ℕ) {s : K} (hs : s ≠ 0) (boundary budget : ℝ) :
    (m : ℝ) * H.degree ≤ budget ↔
      (49 * m : ℝ) * interiorSectionCost P s boundary ≤
        budget - petriRemainingCost H P m s boundary := by
  rw [powered_common_section_decomposition H P m hs boundary]
  constructor <;> intro h <;> linarith

/-- A nonnegative interior cost gives a lower bound on the full degree,
which is the opposite direction from discarding it in an upper bound. -/
theorem remaining_cost_le_powered_degree (H P : MetrizedFractionalLine K)
    (m : ℕ) {s : K} (hs : s ≠ 0) (boundary : ℝ)
    (hInterior : 0 ≤ interiorSectionCost P s boundary) :
    petriRemainingCost H P m s boundary ≤ (m : ℝ) * H.degree := by
  rw [powered_common_section_decomposition H P m hs boundary]
  have h := mul_nonneg (by positivity : (0 : ℝ) ≤ 49 * m) hInterior
  linarith

/-- Strictly positive interior order strictly exceeds the proposed
remaining cost whenever the compared tensor power is positive. -/
theorem positive_interior_strict (H P : MetrizedFractionalLine K)
    (m : ℕ) (hm : 0 < m) {s : K} (hs : s ≠ 0) (boundary : ℝ)
    (hInterior : 0 < interiorSectionCost P s boundary) :
    petriRemainingCost H P m s boundary < (m : ℝ) * H.degree := by
  rw [powered_common_section_decomposition H P m hs boundary]
  have h := mul_pos (by positivity : (0 : ℝ) < 49 * m) hInterior
  linarith

/-- Discarding the interior term from this exact comparison is valid
precisely when the interior cost is nonpositive. Its geometric positivity
therefore does not justify discarding it in an upper bound. -/
theorem discard_interior_iff (H P : MetrizedFractionalLine K)
    (m : ℕ) (hm : 0 < m) {s : K} (hs : s ≠ 0) (boundary : ℝ) :
    (m : ℝ) * H.degree ≤ petriRemainingCost H P m s boundary ↔
      interiorSectionCost P s boundary ≤ 0 := by
  rw [powered_common_section_decomposition H P m hs boundary]
  have hc : (0 : ℝ) < 49 * m := by positivity
  constructor
  · intro h
    have hp : (49 * m : ℝ) * interiorSectionCost P s boundary ≤ 0 := by
      linarith
    nlinarith
  · intro h
    have hp := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc) h
    linarith

/-- Independent bounds for both costs give a valid corrected upper bound. -/
theorem corrected_powered_budget (H P : MetrizedFractionalLine K)
    (m : ℕ) {s : K} (hs : s ≠ 0) (boundary interiorBudget remainingBudget : ℝ)
    (hInterior : interiorSectionCost P s boundary ≤ interiorBudget)
    (hRemaining : petriRemainingCost H P m s boundary ≤ remainingBudget) :
    (m : ℝ) * H.degree ≤ (49 * m : ℝ) * interiorBudget + remainingBudget := by
  rw [powered_common_section_decomposition H P m hs boundary]
  exact add_le_add
    (mul_le_mul_of_nonneg_left hInterior (by positivity)) hRemaining

end Arithmetic

end ArithCoh.Parshin.PrymAdelicPacket
