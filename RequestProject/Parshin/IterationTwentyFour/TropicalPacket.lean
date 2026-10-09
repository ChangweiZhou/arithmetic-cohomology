import RequestProject.Parshin.IterationTwentyFour.CotreePacket
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Exact finite-error tropical bounds for arbitrary monomial packets and
nonnegative integer scales. These imply the max-cotree exponent, without
sampling or guessing a leading polynomial term. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.IterationTwentyFour
variable {E : Type*} [DecidableEq E]

def tropicalDegree (bases : Finset (Finset E)) (a : E → ℕ) : ℕ :=
  bases.sup (fun S => ∑ e ∈ S, a e)

theorem tropical_packet_bounds {bases : Finset (Finset E)} (hn : bases.Nonempty)
    (a : E → ℕ) {L : ℝ} (hL : 1 ≤ L) :
    L ^ tropicalDegree bases a ≤ packet bases (fun e => L ^ a e) ∧
    packet bases (fun e => L ^ a e) ≤ (bases.card : ℝ) * L ^ tropicalDegree bases a := by
  have hpos : 0 ≤ L := by linarith
  have hterm : ∀ S, (∏ e ∈ S, L ^ a e) = L ^ (∑ e ∈ S, a e) :=
    fun S => Finset.prod_pow_eq_pow_sum S a L
  constructor
  · obtain ⟨S,hS,heq⟩ := Finset.exists_mem_eq_sup bases hn (fun S => ∑ e ∈ S, a e)
    unfold tropicalDegree
    rw [heq, ← hterm S]
    change (∏ e ∈ S, L ^ a e) ≤ ∑ T ∈ bases, ∏ e ∈ T, L ^ a e
    exact Finset.single_le_sum (f := fun T => ∏ e ∈ T, L ^ a e) (fun T _ => Finset.prod_nonneg (fun e _ => pow_nonneg hpos (a e))) hS
  · unfold packet
    calc
      (∑ S ∈ bases, ∏ e ∈ S, L ^ a e) ≤ ∑ _S ∈ bases, L ^ tropicalDegree bases a := by
        apply Finset.sum_le_sum; intro S hS
        rw [hterm S]
        exact pow_le_pow_right₀ hL (Finset.le_sup (f := fun T => ∑ e ∈ T, a e) hS)
      _ = (bases.card : ℝ)*L ^ tropicalDegree bases a := by simp

theorem tropical_log_remainder {bases : Finset (Finset E)} (hn : bases.Nonempty)
    (a : E → ℕ) {L : ℝ} (hL : 1 ≤ L) :
    0 ≤ Real.log (packet bases (fun e => L ^ a e)) -
      (tropicalDegree bases a : ℝ)*Real.log L ∧
    Real.log (packet bases (fun e => L ^ a e)) -
      (tropicalDegree bases a : ℝ)*Real.log L ≤ Real.log (bases.card : ℝ) := by
  have hp : 0<L := by linarith
  have hc : 0<(bases.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hn
  have h := tropical_packet_bounds hn a hL
  have hlo := Real.log_le_log (pow_pos hp _) h.1
  have hhi := Real.log_le_log (packet_positive hn (fun e => pow_pos hp _)) h.2
  rw [Real.log_mul hc.ne' (pow_ne_zero _ hp.ne'), Real.log_pow] at hhi
  rw [Real.log_pow] at hlo
  constructor <;> linarith


/-- The actual max-plus exponent, including arbitrary real multiscale rates.
Nonnegative rates are not needed for this finite polynomial statement. -/
def realTropicalDegree (bases : Finset (Finset E)) (hn : bases.Nonempty) (a : E → ℝ) : ℝ :=
  bases.sup' hn (fun S => ∑ e ∈ S, a e)

theorem real_tropical_packet_bounds {bases : Finset (Finset E)} (hn : bases.Nonempty)
    (a : E → ℝ) {L : ℝ} (hL : 1 ≤ L) :
    L ^ realTropicalDegree bases hn a ≤ packet bases (fun e => L ^ a e) ∧
    packet bases (fun e => L ^ a e) ≤ (bases.card : ℝ) * L ^ realTropicalDegree bases hn a := by
  have hp : 0 < L := by linarith
  have hterm : ∀ S, (∏ e ∈ S, L ^ a e) = L ^ (∑ e ∈ S, a e) :=
    fun S => (Real.rpow_sum_of_pos hp a S).symm
  constructor
  · obtain ⟨S,hS,heq⟩ := Finset.exists_mem_eq_sup' hn (fun S => ∑ e ∈ S, a e)
    unfold realTropicalDegree
    rw [heq, ← hterm S]
    change (∏ e ∈ S, L ^ a e) ≤ ∑ T ∈ bases, ∏ e ∈ T, L ^ a e
    exact Finset.single_le_sum (f := fun T => ∏ e ∈ T, L ^ a e)
      (fun T _ => Finset.prod_nonneg (fun e _ => (Real.rpow_pos_of_pos hp (a e)).le)) hS
  · unfold packet
    calc
      (∑ S ∈ bases, ∏ e ∈ S, L ^ a e) ≤ ∑ _S ∈ bases, L ^ realTropicalDegree bases hn a := by
        apply Finset.sum_le_sum; intro S hS
        rw [hterm S]
        exact Real.rpow_le_rpow_of_exponent_le hL
          (Finset.le_sup' (fun T => ∑ e ∈ T, a e) hS)
      _ = (bases.card : ℝ)*L ^ realTropicalDegree bases hn a := by simp

theorem real_tropical_log_remainder {bases : Finset (Finset E)} (hn : bases.Nonempty)
    (a : E → ℝ) {L : ℝ} (hL : 1 ≤ L) :
    0 ≤ Real.log (packet bases (fun e => L ^ a e)) -
      realTropicalDegree bases hn a * Real.log L ∧
    Real.log (packet bases (fun e => L ^ a e)) -
      realTropicalDegree bases hn a * Real.log L ≤ Real.log (bases.card : ℝ) := by
  have hp : 0<L := by linarith
  have hc : 0<(bases.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hn
  have h := real_tropical_packet_bounds hn a hL
  have hlo := Real.log_le_log (Real.rpow_pos_of_pos hp _) h.1
  have hhi := Real.log_le_log (packet_positive hn (fun e => Real.rpow_pos_of_pos hp _)) h.2
  rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos hp _).ne', Real.log_rpow hp] at hhi
  rw [Real.log_rpow hp] at hlo
  constructor <;> linarith

theorem real_tropical_limit {bases : Finset (Finset E)} (hn : bases.Nonempty) (a : E → ℝ) :
    Filter.Tendsto (fun L : ℝ => Real.log (packet bases (fun e => L ^ a e)) / Real.log L)
      Filter.atTop (nhds (realTropicalDegree bases hn a)) := by
  have hb : ∀ᶠ L : ℝ in Filter.atTop,
      0 ≤ Real.log (packet bases (fun e => L ^ a e)) - realTropicalDegree bases hn a * Real.log L := by
    filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with L hL
    exact (real_tropical_log_remainder hn a hL).1
  have hB : ∀ᶠ L : ℝ in Filter.atTop,
      Real.log (packet bases (fun e => L ^ a e)) - realTropicalDegree bases hn a * Real.log L
        ≤ Real.log (bases.card : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with L hL
    exact (real_tropical_log_remainder hn a hL).2
  have hz := tendsto_bdd_div_atTop_nhds_zero hb hB Real.tendsto_log_atTop
  have ht := hz.add_const (realTropicalDegree bases hn a)
  have heq : ∀ᶠ L : ℝ in Filter.atTop,
      (Real.log (packet bases (fun e => L ^ a e)) - realTropicalDegree bases hn a * Real.log L) /
        Real.log L + realTropicalDegree bases hn a =
      Real.log (packet bases (fun e => L ^ a e)) / Real.log L := by
    filter_upwards [Filter.eventually_gt_atTop (1:ℝ)] with L hL
    field_simp [(Real.log_pos hL).ne']
    ring
  simpa using ht.congr' heq

end ArithCoh.Parshin.IterationTwentyFour
