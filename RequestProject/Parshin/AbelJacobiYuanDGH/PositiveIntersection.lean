module
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.AbelJacobiYuanDGH
open scoped BigOperators

/-- The mixed term in the fibre-power expansion is strictly positive.
Ktop denotes the actual base top-intersection number, not a scalar stand-in
whose b-th power is declared to be the geometric intersection. -/
theorem fibre_power_mixed_term (e Ktop coefficient : ℝ) (m b : ℕ)
    (he : 0 < e) (hK : 0 < Ktop) (hc : 0 < coefficient) :
    0 < coefficient*(e^(m-b)*Ktop) := by positivity

/-- Numerical intersection consumer: the actual intersection expansion, its
nonnegative terms and the mixed-term projection identity are explicit inputs.
This theorem constructs no nef or big adelic line bundle. -/
theorem positive_top_intersection {I : Type*} [Fintype I] [DecidableEq I]
    (terms : I → ℝ) (i : I) (e Ktop coefficient top : ℝ) (m b : ℕ)
    (he : 0 < e) (hK : 0 < Ktop) (hc : 0 < coefficient)
    (_hmb : b ≤ m) (hnonneg : ∀ j, 0 ≤ terms j)
    (hmixed : terms i = coefficient*(e^(m-b)*Ktop))
    (hexpansion : top = ∑ j, terms j) : 0 < top := by
  have hp : 0 < terms i := by
    rw [hmixed]
    exact fibre_power_mixed_term e Ktop coefficient m b he hK hc
  have hle : terms i ≤ ∑ j, terms j :=
    Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
  rw [hexpansion]
  exact lt_of_lt_of_le hp hle

theorem genus_three_mismatch_nonnegative (square N mismatch : ℝ)
    (h : 2*square = 3*N+mismatch) (hm : 0 ≤ mismatch) :
    (3/2)*N ≤ square := by linarith

theorem universal_translation_nonnegative (Theta N square : ℝ)
    (h : square = 128*Theta+384*N) (hT : 0 ≤ Theta) (hN : 0 ≤ N) :
    0 ≤ square := by linarith

end ArithCoh.Parshin.AbelJacobiYuanDGH
