import RequestProject.Parshin.IterationTwentyFive.Banana
import Mathlib.Tactic

/-! Exact j-scale graph coefficients and the conditional metric error budget.
The realization of this graph by the cyclic quartic is not an input discharged here. -/
set_option autoImplicit false
namespace ArithCoh.Parshin.IterationThirtySeven
open ArithCoh.Parshin.IterationTwentyFive

theorem normalized_banana :
    (1 / 4 : ℝ) + 1 / 4 = 1 / 2 ∧
    bananaEpsilon (1 / 4) (1 / 4) = 5 / 18 ∧
    (1 / 4 : ℝ) + 1 / 4 + bananaEpsilon (1 / 4) (1 / 4) = 7 / 9 := by
  norm_num [bananaEpsilon, bananaTau, bananaTheta, bananaResistance]

theorem scaled_banana (t : ℝ) (ht : t ≠ 0) :
    bananaEpsilon (t / 4) (t / 4) = (5 / 18) * t := by
  have h := banana_epsilon_scale (1 / 4) (1 / 4) t ht
  have he := normalized_banana.2.1
  rw [he] at h
  convert h using 1 <;> ring

theorem noether_loglog_cancellation {h W D delta j eh ed c : ℝ}
    (hN : 12 * h = W + D + delta + c)
    (hH : 12 * h = Real.log j - 6 * Real.log (Real.log j) + eh)
    (hDelta : delta = (7 / 9) * Real.log j - 6 * Real.log (Real.log j) + ed) :
    W = (2 / 9) * Real.log j + eh - ed - D - c := by
  linarith

theorem noether_error_bound {h W D delta j eh ed c CH CD Cfinite : ℝ}
    (hN : 12 * h = W + D + delta + c)
    (hH : 12 * h = Real.log j - 6 * Real.log (Real.log j) + eh)
    (hDelta : delta = (7 / 9) * Real.log j - 6 * Real.log (Real.log j) + ed)
    (hh : |eh| ≤ CH) (hd : |ed| ≤ CD) (hfinite : |D| ≤ Cfinite) :
    |W - (2 / 9) * Real.log j| ≤ CH + CD + Cfinite + |c| := by
  rw [noether_loglog_cancellation hN hH hDelta]
  have h1 := abs_sub eh ed
  have h2 := abs_sub (eh - ed) D
  have h3 := abs_sub (eh - ed - D) c
  have heq : (2 / 9) * Real.log j + eh - ed - D - c -
      (2 / 9) * Real.log j = eh - ed - D - c := by ring
  rw [heq]
  linarith

theorem complete_archimedean_cost {h W D delta j eh ed c : ℝ}
    (hN : 12 * h = W + D + delta + c)
    (hH : 12 * h = Real.log j - 6 * Real.log (Real.log j) + eh)
    (hDelta : delta = (7 / 9) * Real.log j - 6 * Real.log (Real.log j) + ed) :
    W - 3 * (D + delta) = (-19 / 9) * Real.log j +
      18 * Real.log (Real.log j) + eh - 4 * ed - 4 * D - c := by
  rw [noether_loglog_cancellation hN hH hDelta, hDelta]
  ring

theorem normalized_ratio : (2 / 9 : ℝ) / (7 / 9) = 2 / 7 := by norm_num

end ArithCoh.Parshin.IterationThirtySeven
