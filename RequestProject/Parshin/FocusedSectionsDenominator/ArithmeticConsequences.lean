import Mathlib.Tactic
/-! Exact arithmetic consequences and a formal-log interface. The formal log,
cycle descent, and comparison of canonical heights remain geometric inputs. -/
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.FocusedSectionsDenominator.Arithmetic

def pointCount (a : ZMod 5) : ℕ := 1 +
  (Finset.univ.filter fun p : ZMod 5 × ZMod 5 => p.2^2=p.1^3+a*p.1).card

theorem E9_point_count : pointCount 9=8 := by decide +kernel
theorem Eminus48_point_count : pointCount (-48)=2 := by decide +kernel
theorem different_point_counts : pointCount 9 ≠ pointCount (-48) := by
  rw [E9_point_count,Eminus48_point_count]; norm_num

/-- The height leading form of a fixed rational combination is positive
unless both coefficients vanish. It is not a bound for the cycle point. -/
theorem leading_form_positive (a b : ℚ) (hab : a ≠ 0 ∨ b ≠ 0) :
    0 < a^2+3*b^2 := by
  rcases hab with ha | hb
  · have := sq_pos_of_ne_zero ha
    have := sq_nonneg b
    nlinarith
  · have := sq_pos_of_ne_zero hb
    have := sq_nonneg a
    nlinarith

theorem leading_form_zero_iff (a b : ℚ) : a^2+3*b^2=0 ↔ a=0 ∧ b=0 := by
  constructor
  · intro h
    have h1 := sq_nonneg a
    have h2 := sq_nonneg b
    have ha : a^2=0 := by nlinarith
    have hb : b^2=0 := by nlinarith
    exact ⟨sq_eq_zero_iff.mp ha,sq_eq_zero_iff.mp hb⟩
  · rintro ⟨rfl,rfl⟩; norm_num

/-- An additive logarithm with nonzero value detects infinite order. To use
this for R1, one still needs membership in the actual 17-adic formal group
and the analytic logarithm construction. -/
theorem infinite_order_from_log {G F : Type*} [AddCommGroup G] [Field F] [CharZero F]
    (log : G →+ F) (P : G) (hlog : log P ≠ 0) :
    ∀ n : ℕ, n ≠ 0 → n • P ≠ 0 := by
  intro n hn h
  have he := congrArg log h
  rw [map_nsmul,map_zero,nsmul_eq_mul] at he
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr hn) hlog) he

theorem seventeen_denominator_order :
    9184114578=6*17*90040339 ∧ ¬17 ∣ 451080529 ∧ ¬17 ∣ (6*90040339) := by decide +kernel
end ArithCoh.Parshin.FocusedSectionsDenominator.Arithmetic
