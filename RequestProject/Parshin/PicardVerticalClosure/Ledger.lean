import Mathlib.Tactic
set_option autoImplicit false
namespace ArithCoh.Parshin.PicardVerticalClosure

/-- Order of the explicit rational ninth-power section, from scalar and frame orders.
These are arithmetic inputs, not an asserted geometric Hodge basis. -/
def sectionOrder (discOrder frameOrder threeOrder : ℚ) : ℚ :=
  2*discOrder+9*frameOrder-18*threeOrder

theorem tame_order (k : ℚ) : sectionOrder k (-k/6) 0=k/2 := by
  unfold sectionOrder; ring

theorem wild_order : sectionOrder 0 2 1=0 := by
  norm_num [sectionOrder]

/-- Aggregates arbitrary finite tame order data; normalized fractional orders
are retained before weighting by logarithms of primes. -/
theorem finite_divisor_ledger {ι : Type*} (S : Finset ι) (k : ι→ℚ) (weight : ι→ℝ) :
    (∑ p ∈ S, (sectionOrder (k p) (-(k p)/6) 0 : ℝ)*weight p)=
      3*(∑ p ∈ S, ((k p : ℝ)/6)*weight p) := by
  simp only [tame_order, Rat.cast_div, Rat.cast_ofNat]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  ring
end ArithCoh.Parshin.PicardVerticalClosure
