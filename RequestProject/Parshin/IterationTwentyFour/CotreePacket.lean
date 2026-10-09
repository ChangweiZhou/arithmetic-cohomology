import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Positive fixed-cardinality monomial packets. Applied to cotrees, these
statements do not require any genus, topology enumeration or symmetry. The
matrix-tree identification with a graph cycle determinant is a separate step. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.IterationTwentyFour
variable {E : Type*} [DecidableEq E]

def packet (bases : Finset (Finset E)) (l : E → ℝ) : ℝ :=
  ∑ S ∈ bases, ∏ e ∈ S, l e

def inclusionMass (bases : Finset (Finset E)) (l : E → ℝ) (e : E) : ℝ :=
  ∑ S ∈ bases, if e ∈ S then ∏ f ∈ S, l f else 0

def inclusionWeight (bases : Finset (Finset E)) (l : E → ℝ) (e : E) : ℝ :=
  inclusionMass bases l e / packet bases l

theorem packet_positive {bases : Finset (Finset E)} (hn : bases.Nonempty)
    {l : E → ℝ} (hl : ∀ e, 0 < l e) : 0 < packet bases l := by
  unfold packet
  exact Finset.sum_pos (fun S _ => Finset.prod_pos (fun e _ => hl e)) hn

theorem inclusionMass_nonneg (bases : Finset (Finset E)) {l : E → ℝ}
    (hl : ∀ e, 0 ≤ l e) (e : E) : 0 ≤ inclusionMass bases l e := by
  apply Finset.sum_nonneg
  intro S hS
  split_ifs
  · exact Finset.prod_nonneg (fun f _ => hl f)
  · exact le_refl _

theorem inclusionMass_le_packet (bases : Finset (Finset E)) {l : E → ℝ}
    (hl : ∀ e, 0 ≤ l e) (e : E) : inclusionMass bases l e ≤ packet bases l := by
  apply Finset.sum_le_sum
  intro S hS
  split_ifs
  · exact le_refl _
  · exact Finset.prod_nonneg (fun f _ => hl f)

theorem inclusionWeight_bounds {bases : Finset (Finset E)} (hn : bases.Nonempty)
    {l : E → ℝ} (hl : ∀ e, 0 < l e) (e : E) :
    0 ≤ inclusionWeight bases l e ∧ inclusionWeight bases l e ≤ 1 := by
  have hp := packet_positive hn hl
  constructor
  · exact div_nonneg (inclusionMass_nonneg bases (fun f => (hl f).le) e) hp.le
  · exact (div_le_one hp).mpr (inclusionMass_le_packet bases (fun f => (hl f).le) e)

theorem packet_scale (bases : Finset (Finset E)) (r : ℕ)
    (hr : ∀ S ∈ bases, S.card = r) (a : ℝ) (l : E → ℝ) :
    packet bases (fun e => a * l e) = a ^ r * packet bases l := by
  unfold packet
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Finset.prod_mul_distrib, Finset.prod_const, hr S hS]

/-- Exact log-log coefficient at a proportional length vector. Bounded
plumbing perturbations and the actual period identification are separate. -/
theorem log_packet_scale {bases : Finset (Finset E)} (hn : bases.Nonempty)
    (r : ℕ) (hr : ∀ S ∈ bases, S.card = r) {a : ℝ} (ha : 0 < a)
    {l : E → ℝ} (hl : ∀ e, 0 < l e) :
    Real.log (packet bases (fun e => a * l e)) =
      (r : ℝ) * Real.log a + Real.log (packet bases l) := by
  rw [packet_scale bases r hr, Real.log_mul (pow_ne_zero _ ha.ne')
    (packet_positive hn hl).ne', Real.log_pow]

theorem packet_mono (bases : Finset (Finset E)) {l k : E → ℝ}
    (hl : ∀ e, 0 ≤ l e) (hle : ∀ e, l e ≤ k e) : packet bases l ≤ packet bases k := by
  apply Finset.sum_le_sum
  intro S _
  exact Finset.prod_le_prod (fun e _ => hl e) (fun e _ => hle e)

/-- Multiplicative stability: a direct proof from the actual positive sum,
without postulating a derivative or integrating an unconstructed function. -/
theorem packet_sandwich (bases : Finset (Finset E)) (r : ℕ)
    (hr : ∀ S ∈ bases, S.card = r) {l k : E → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hl : ∀ e, 0 ≤ l e)
    (hlo : ∀ e, a*l e ≤ k e) (hhi : ∀ e, k e ≤ b*l e) :
    a^r * packet bases l ≤ packet bases k ∧
      packet bases k ≤ b^r * packet bases l := by
  constructor
  · rw [← packet_scale bases r hr]
    exact packet_mono bases (fun e => mul_nonneg ha (hl e)) hlo
  · rw [← packet_scale bases r hr]
    exact packet_mono bases (fun e => le_trans (mul_nonneg ha (hl e)) (hlo e)) hhi

variable [Fintype E]

theorem inclusionMass_sum (bases : Finset (Finset E)) (r : ℕ)
    (hr : ∀ S ∈ bases, S.card = r) (l : E → ℝ) :
    ∑ e, inclusionMass bases l e = (r : ℝ) * packet bases l := by
  unfold inclusionMass packet
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  simp only [Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul, hr S hS]

theorem inclusionWeight_sum {bases : Finset (Finset E)} (hn : bases.Nonempty)
    (r : ℕ) (hr : ∀ S ∈ bases, S.card = r) {l : E → ℝ} (hl : ∀ e, 0 < l e) :
    ∑ e, inclusionWeight bases l e = (r : ℝ) := by
  simp only [inclusionWeight, ← Finset.sum_div, inclusionMass_sum bases r hr]
  exact mul_div_cancel_right₀ _ (packet_positive hn hl).ne'

end ArithCoh.Parshin.IterationTwentyFour
