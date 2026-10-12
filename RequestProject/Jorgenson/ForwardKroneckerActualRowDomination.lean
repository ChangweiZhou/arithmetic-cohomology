module

public import RequestProject.Jorgenson.ForwardKroneckerRowIntegral
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Genuine Kronecker row: uniform sum-minus-integral majorant

For m>=1 and p>1/2, define f_{m,p}(x)=(m²+x²)^(-p), using
the positive-base formula (1/(m²+x²))^p.

The row sum and continuum integral are *both* constructed. No
Kronecker finite part, row summability, or uniform majorant is
installed as a hypothesis. The source uses Mathlib's actual integral
comparison and the independently constructed Gamma/Gaussian
integrability bound.

The resulting bound
 |f(0)+2 sum_{n>=1} f(n)- integral_R f| <= m^(-2p)
is strong enough for dominated convergence as p approaches one
from the right: with 3/4<=p<=5/4 the right side is at most m^(-3/2).

The final uniform series-limit and Gamma evaluation remain separate.
This is a source-level Lean candidate; NO Lean compilation performed.
-/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardKronecker

def actualRealRowKernel (m p x : ℝ) : ℝ :=
  (1 / (m ^ 2 + x ^ 2)) ^ p

theorem actualRealRowKernel_nonneg (m p x : ℝ) :
    0 ≤ actualRealRowKernel m p x := by
  unfold actualRealRowKernel
  exact Real.rpow_nonneg (one_div_nonneg.mpr (by positivity)) _

/-- For each genuine positive row, decreasing over x>=0 follows
from monotonicity of x² and the genuine real power. -/
theorem actualRealRowKernel_antitone (m p : ℝ)
    (hm : 0 < m) (hp : 0 ≤ p) :
    AntitoneOn (actualRealRowKernel m p) (Ici 0) := by
  intro x hx y hy hxy
  have hsq : x ^ 2 ≤ y ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hx hy)]
  have hden : m ^ 2 + x ^ 2 ≤ m ^ 2 + y ^ 2 := by linarith
  have hpos : 0 < m ^ 2 + x ^ 2 := by positivity
  have hrec : 1 / (m ^ 2 + y ^ 2) ≤ 1 / (m ^ 2 + x ^ 2) :=
    one_div_le_one_div_of_le hpos hden
  unfold actualRealRowKernel
  exact Real.rpow_le_rpow (one_div_nonneg.mpr hpos.le) hrec hp

/-- Actual finite-row kernel has a uniform integrable majorant:
the m=1 Gamma/Gaussian row already supplies it. -/
theorem actualRealRowKernel_integrable (m p : ℝ)
    (hm : 1 ≤ m) (hp : 1 / 2 < p) :
    Integrable (actualRealRowKernel m p) := by
  have hp0 : 0 ≤ p := by linarith
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hb (x : ℝ) :
      actualRealRowKernel m p x ≤ (1 / (1 + x ^ 2)) ^ p := by
    have hm2 : (1 : ℝ) ≤ m ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hm)
        (add_nonneg hm (by norm_num : (0 : ℝ) ≤ 1))]
    have hden : 1 + x ^ 2 ≤ m ^ 2 + x ^ 2 := by linarith
    have hpos : 0 < 1 + x ^ 2 := by positivity
    have hrec : 1 / (m ^ 2 + x ^ 2) ≤ 1 / (1 + x ^ 2) :=
      one_div_le_one_div_of_le hpos hden
    unfold actualRealRowKernel
    exact Real.rpow_le_rpow (one_div_nonneg.mpr
      (by positivity : 0 ≤ 1 / (m ^ 2 + x ^ 2))) hrec hp0
  apply (reciprocalQuadratic_integrable p hp).mono'
    (by
      have hm : Measurable (actualRealRowKernel m p) := by
        unfold actualRealRowKernel
        fun_prop
      exact hm.aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_of_nonneg (actualRealRowKernel_nonneg m p x),
      Real.norm_of_nonneg (Real.rpow_nonneg
        (one_div_nonneg.mpr (by positivity)) _)]
  exact hb x

theorem actualRealRowKernel_summable (m p : ℝ)
    (hm : 1 ≤ m) (hp : 1 / 2 < p) :
    Summable (fun n : ℕ => actualRealRowKernel m p (n : ℝ)) := by
  have ha := actualRealRowKernel_antitone m p
    (lt_of_lt_of_le zero_lt_one hm) (by linarith : 0 ≤ p)
  exact ha.summable_of_integrableOn_Ioi_zero
    (actualRealRowKernel_integrable m p hm hp).integrableOn
    (fun x hx => actualRealRowKernel_nonneg m p x)

/-- A general *proved* sum-minus-integral inequality. This works
directly with the actual Mathlib half-line integral and tsum. -/
theorem actualMonotoneRowResidual_bound (f : ℝ → ℝ)
    (ha : AntitoneOn f (Ici 0))
    (hi : IntegrableOn f (Ioi 0))
    (hn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x) :
    |f 0 + 2 * (∑' n : ℕ, f (n + 1 : ℕ)) -
      2 * (∫ x : ℝ in Ioi 0, f x)| ≤ f 0 := by
  let T : ℝ := ∑' n : ℕ, f (n + 1 : ℕ)
  let J : ℝ := ∫ x : ℝ in Ioi 0, f x
  have hs := ha.summable_of_integrableOn_Ioi_zero hi hn
  have hlow : T ≤ J := ha.tsum_add_one_le_integral hi hn
  have hhigh : J ≤ f 0 + T := by
    have h := ha.integral_le_tsum hs hn
    have heq : (∑' n : ℕ, f n) = f 0 + T := by
      simpa only [T] using hs.tsum_eq_zero_add
    rw [heq] at h
    exact h
  change |f 0 + 2 * T - 2 * J| ≤ f 0
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- GENUINE row residual domination: no analytic convergence premise
is postulated for the original f_{m,p}. -/
theorem actualRealRowResidual_bound (m p : ℝ)
    (hm : 1 ≤ m) (hp : 1 / 2 < p) :
    |actualRealRowKernel m p 0 +
        2 * (∑' n : ℕ, actualRealRowKernel m p (n + 1 : ℕ)) -
        2 * (∫ x : ℝ in Ioi 0, actualRealRowKernel m p x)| ≤
      (1 / (m ^ 2)) ^ p := by
  have ha := actualRealRowKernel_antitone m p
    (lt_of_lt_of_le zero_lt_one hm) (by linarith : 0 ≤ p)
  have hi := (actualRealRowKernel_integrable m p hm hp).integrableOn
  have h := actualMonotoneRowResidual_bound
    (actualRealRowKernel m p) ha hi
    (fun x hx => actualRealRowKernel_nonneg m p x)
  simpa only [actualRealRowKernel, zero_pow, add_zero] using h

end ArithCoh.Jorgenson.ForwardKronecker
