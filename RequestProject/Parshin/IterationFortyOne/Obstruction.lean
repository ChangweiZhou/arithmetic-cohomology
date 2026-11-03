import Mathlib.Tactic

/-! XLI's numerical consequences. The actual degree-40 good-reduction model,
Faltings height formula, positivity, and arithmetic Noether formula are not
constructed by these real-variable deductions. -/
set_option autoImplicit false
namespace ArithCoh.Parshin.IterationFortyOne

/-- Signed delta in the metric convention of the supplied note. -/
theorem signed_delta_bound {h e delta logTwoPi : ℝ}
    (hHeight : h < -2597 / 1000) (hLog : logTwoPi < 919 / 500)
    (hNoether : 12 * h = e + delta - 8 * logTwoPi) :
    delta < -823 / 50 - e := by linarith

/-- Every positive multiplier fails once the stated height, discriminant and
positivity estimates are available for the same arithmetic surface. -/
theorem naive_chern_obstruction {h e d : ℝ}
    (hHeight : h < -2597 / 1000) (hDisc : d < 117 / 25)
    (hDiscPos : 0 < d) (hPositive : 0 ≤ e) :
    0 < e + 4 * d ∧ 12 * h - e + 2 * d < 0 ∧
      ∀ A : ℝ, 0 < A → ¬(e + 4 * d ≤ A * (12 * h - e + 2 * d)) := by
  have h1 : 0 < e + 4 * d := by linarith
  have h2 : 12 * h - e + 2 * d < 0 := by linarith
  refine ⟨h1, h2, ?_⟩
  intro A hA hBound
  have hNeg := mul_neg_of_pos_of_neg hA h2
  linarith

/-- Non-strict bound, valid even when both conjectural coefficients vanish. -/
theorem necessary_constant {e delta d c₁ c₂ c₃ : ℝ}
    (hDelta : delta < -823 / 50 - e) (hDisc : d < 117 / 25)
    (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂)
    (hParshin : e ≤ c₁ * delta + 2 * c₂ * d + c₃) :
    (823 / 50) * c₁ - (234 / 25) * c₂ + (1 + c₁) * e ≤ c₃ := by
  have hd := mul_le_mul_of_nonneg_left hDelta.le h₁
  have hk := mul_le_mul_of_nonneg_left hDisc.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h₂)
  nlinarith

/-- The note's strict general bound needs at least one positive coefficient.
Without this condition its stated theorem has a zero-coefficient counterexample. -/
theorem necessary_constant_strict {e delta d c₁ c₂ c₃ : ℝ}
    (hDelta : delta < -823 / 50 - e) (hDisc : d < 117 / 25)
    (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (hActive : 0 < c₁ ∨ 0 < c₂)
    (hParshin : e ≤ c₁ * delta + 2 * c₂ * d + c₃) :
    (823 / 50) * c₁ - (234 / 25) * c₂ + (1 + c₁) * e < c₃ := by
  rcases hActive with h₁p | h₂p
  · have hd := mul_lt_mul_of_pos_left hDelta h₁p
    have hk := mul_le_mul_of_nonneg_left hDisc.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h₂)
    nlinarith
  · have hd := mul_le_mul_of_nonneg_left hDelta.le h₁
    have hk := mul_lt_mul_of_pos_left hDisc (mul_pos (by norm_num : (0 : ℝ) < 2) h₂p)
    nlinarith

/-- XLI's advertised fixed-coefficient conclusion, including the positivity
improvement. No geometric input is hidden in the theorem's parameters. -/
theorem fixed_coefficients_constant {h e delta d logTwoPi c₃ : ℝ}
    (hHeight : h < -2597 / 1000) (hLog : logTwoPi < 919 / 500)
    (hNoether : 12 * h = e + delta - 8 * logTwoPi)
    (hDisc : d < 117 / 25) (hPositive : 0 ≤ e)
    (hParshin : e ≤ 3 * delta + 2 * d + c₃) :
    2001 / 50 + 4 * e < c₃ ∧ 2001 / 50 < c₃ := by
  have hd := signed_delta_bound hHeight hLog hNoether
  have hc := necessary_constant_strict hd hDisc
    (c₁ := 3) (c₂ := 1) (by norm_num) (by norm_num)
    (Or.inl (by norm_num)) (by simpa using hParshin)
  constructor <;> nlinarith

/-- In particular the uncorrected (3,1,0) proposal is incompatible with these
same-model inputs. This does not refute the corrected unrestricted conjecture. -/
theorem uncorrected_coefficients_fail {h e delta d logTwoPi : ℝ}
    (hHeight : h < -2597 / 1000) (hLog : logTwoPi < 919 / 500)
    (hNoether : 12 * h = e + delta - 8 * logTwoPi)
    (hDisc : d < 117 / 25) (hPositive : 0 ≤ e) :
    ¬(e ≤ 3 * delta + 2 * d) := by
  intro hb
  have hc := fixed_coefficients_constant hHeight hLog hNoether hDisc hPositive
    (c₃ := 0) (by simpa using hb)
  linarith [hc.2]

/-- Exact counterexample to the source's unrestricted strictness claim. -/
theorem zero_coefficients_edge_case :
    (0 : ℝ) ≤ 0 * (-17) + 2 * 0 * 1 + 0 ∧
    (-17 : ℝ) < -823 / 50 - 0 ∧ (1 : ℝ) < 117 / 25 ∧
    ¬((823 / 50 : ℝ) * 0 - (234 / 25) * 0 + (1 + 0) * 0 < 0) := by
  norm_num

end ArithCoh.Parshin.IterationFortyOne
