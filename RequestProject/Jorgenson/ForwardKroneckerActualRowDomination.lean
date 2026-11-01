module

public import RequestProject.Jorgenson.ForwardKroneckerRowIntegral
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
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

The infinite comparison is obtained here from the finite inequalities and
the genuine improper-integral limit. The uniform series-limit and final
spectral normalization remain separate.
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
  exact Real.rpow_le_rpow (by positivity) hrec hp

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
      nlinarith [sq_nonneg (m - 1)]
    have hden : 1 + x ^ 2 ≤ m ^ 2 + x ^ 2 := by linarith
    have hpos : 0 < 1 + x ^ 2 := by positivity
    have hrec : 1 / (m ^ 2 + x ^ 2) ≤ 1 / (1 + x ^ 2) :=
      one_div_le_one_div_of_le hpos hden
    unfold actualRealRowKernel
    exact Real.rpow_le_rpow (by positivity) hrec hp0
  apply (reciprocalQuadratic_integrable p hp).mono'
    (by
      have hm : Measurable (actualRealRowKernel m p) := by
        unfold actualRealRowKernel
        fun_prop
      exact hm.aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_of_nonneg (actualRealRowKernel_nonneg m p x)]
  exact hb x

private theorem monotoneRow_tail_bounds (f : ℝ → ℝ)
    (ha : AntitoneOn f (Ici 0)) (hi : IntegrableOn f (Ioi 0))
    (hn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x) :
    Summable (fun n : ℕ => f (n + 1 : ℕ)) ∧
      (∑' n : ℕ, f (n + 1 : ℕ)) ≤ ∫ x : ℝ in Ioi 0, f x := by
  have hbound (N : ℕ) :
      (∑ n ∈ Finset.range N, f (n + 1 : ℕ)) ≤
        ∫ x : ℝ in Ioi 0, f x := by
    have hfinite : (∑ n ∈ Finset.range N, f (n + 1 : ℕ)) ≤
        ∫ x in (0 : ℝ)..(N : ℝ), f x := by
      simpa only [zero_add] using
        (ha.mono (Icc_subset_Ici_self : Icc (0 : ℝ) (0 + (N : ℝ)) ⊆ Ici 0)).sum_le_integral
    apply hfinite.trans
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
    exact setIntegral_mono_set hi
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact hn x hx)
      (Filter.Eventually.of_forall (fun x hx => hx.1))
  have hs := summable_of_sum_range_le
    (fun n : ℕ => hn (n + 1 : ℕ) (by
      change (0 : ℝ) < ((n + 1 : ℕ) : ℝ)
      positivity)) hbound
  exact ⟨hs, hs.tsum_le_of_sum_range_le hbound⟩

private theorem monotoneRow_integral_le_sum (f : ℝ → ℝ)
    (ha : AntitoneOn f (Ici 0)) (hi : IntegrableOn f (Ioi 0))
    (hs : Summable (fun n : ℕ => f n)) :
    (∫ x : ℝ in Ioi 0, f x) ≤ ∑' n : ℕ, f n := by
  have hint := intervalIntegral_tendsto_integral_Ioi 0 hi
    (tendsto_natCast_atTop_atTop : Filter.Tendsto (fun N : ℕ => (N : ℝ)) Filter.atTop Filter.atTop)
  apply le_of_tendsto_of_tendsto' hint hs.hasSum.tendsto_sum_nat
  intro N
  simpa only [zero_add] using
    (ha.mono (Icc_subset_Ici_self : Icc (0 : ℝ) (0 + (N : ℝ)) ⊆ Ici 0)).integral_le_sum

theorem actualRealRowKernel_summable (m p : ℝ)
    (hm : 1 ≤ m) (hp : 1 / 2 < p) :
    Summable (fun n : ℕ => actualRealRowKernel m p (n : ℝ)) := by
  have ha := actualRealRowKernel_antitone m p
    (lt_of_lt_of_le zero_lt_one hm) (by linarith : 0 ≤ p)
  exact (summable_nat_add_iff 1).mp (monotoneRow_tail_bounds
    (actualRealRowKernel m p) ha
    (actualRealRowKernel_integrable m p hm hp).integrableOn
    (fun x hx => actualRealRowKernel_nonneg m p x)).1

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
  have htail := monotoneRow_tail_bounds f ha hi hn
  have hs : Summable (fun n : ℕ => f n) := (summable_nat_add_iff 1).mp htail.1
  have hlow : T ≤ J := htail.2
  have hhigh : J ≤ f 0 + T := by
    have h := monotoneRow_integral_le_sum f ha hi hs
    have heq : (∑' n : ℕ, f n) = f 0 + T := by
      simpa only [T, Nat.cast_zero] using hs.tsum_eq_zero_add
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
  have hi : IntegrableOn (actualRealRowKernel m p) (Ioi 0) :=
    (actualRealRowKernel_integrable m p hm hp).integrableOn
  have h := actualMonotoneRowResidual_bound
    (actualRealRowKernel m p) ha hi
    (fun x hx => actualRealRowKernel_nonneg m p x)
  simpa only [actualRealRowKernel, show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero] using h

end ArithCoh.Jorgenson.ForwardKronecker
