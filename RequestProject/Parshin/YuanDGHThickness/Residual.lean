module
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.YuanDGHThickness

/-- Exact project Noether bookkeeping; no arithmetic Noether theorem is assumed globally. -/
theorem residual_self_intersection (W h D δ c : ℝ)
    (hN : 12*h = W+D+δ-c) :
    W-3*(D+δ) = 4*(3*h-D-δ)+c := by linarith

theorem residual_upper_iff (W h D δ c B : ℝ)
    (hN : 12*h = W+D+δ-c) :
    3*h-D-δ ≤ B ↔ W-3*(D+δ) ≤ 4*B+c := by
  rw [residual_self_intersection W h D δ c hN]
  constructor <;> intro hb <;> linarith

/-- The epsilon term has the positive (unfavorable) sign in the residual. -/
theorem admissible_residual (h Wa E D δ c : ℝ)
    (hN : 12*h = Wa+E+D+δ-c) :
    3*h-D-δ = (Wa-9*h)+E-c := by linarith

theorem lower_sign_target_iff (h Wa E D δ c B : ℝ)
    (hN : 12*h = Wa+E+D+δ-c) :
    3*h-D-δ ≤ B ↔ 9*h-Wa ≥ E-c-B := by
  constructor <;> intro hb <;> linarith

theorem epsilon_cannot_be_dropped :
    ¬ ∀ L E : ℝ, 0 ≤ E → L ≤ 0 → L+E ≤ 0 := by
  intro h
  have := h 0 1 (by norm_num) (by norm_num)
  norm_num at this

/-- Degree/height evaluation of the two line expressions, with their evaluations explicit. -/
theorem noether_line_evaluation (h Wa Xi N : ℝ)
    (hN : N = Wa) (hXi : Xi = 12*h-N) :
    3*h-Xi = Wa-9*h := by linarith

/-- The supplied hyperelliptic Picard relation is used as an input, not reproved here. -/
theorem petri_residual_identity (lam D0 D1 H : ℝ)
    (hH : H = 9*lam-D0-3*D1) :
    3*lam-D0-D1 = (H-2*D0)/3 := by linarith

/-- The same identity in any rational Picard-class module, before taking degrees. -/
theorem rational_picard_residual {P : Type*} [AddCommGroup P] [Module ℚ P]
    (lam D0 D1 H : P)
    (hH : H = (9:ℚ) • lam-D0-(3:ℚ) • D1) :
    (3:ℚ) • lam-D0-D1 = (1/3:ℚ) • (H-(2:ℚ) • D0) := by
  rw [hH]
  module

theorem petri_determinant_exponent : (13:ℤ)-4 = 9 := by norm_num

/-- Six diagonal quadratic eigenvalues in Sym² of a rank-three transition matrix. -/
theorem symSquare_diagonal_product {R : Type*} [CommRing R] (a b c : R) :
    a^2*(a*b)*(a*c)*b^2*(b*c)*c^2 = (a*b*c)^4 := by ring

end ArithCoh.Parshin.YuanDGHThickness
