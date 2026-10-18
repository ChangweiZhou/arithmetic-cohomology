module

public import RequestProject.Archimedean.WentworthReverseFayBanachDivision
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Wentworth Lemma 4.9 — actual locally uniform Fay power-series convergence

Coefficientwise analyticity alone does not give a common convergence
radius for the functions f(t,x), g(t,x) in (4.10)–(4.18).
A genuine Fay/Cauchy estimate has the quantitative form

  ||c_n(t)|| ≤ M / R^n           (|t| ≤ δ),

with M independent of n and t, R>0.

This file derives the TRUE WEIERSTRASS M-TEST, uniform on any closed
product disk |t|≤δ, |x|≤r<R. In particular its finite partial sums
converge simultaneously for all (t,x), and their limit is continuous
if the original analytic coefficients are continuous there.

This closes the functional-analytic convergence step given Cauchy
coefficient bounds; it does NOT claim a geometric normalized Fay
differential family already produces those bounds, nor that
continuity alone implies holomorphicity in two complex variables.
-/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthReverse

open Filter

/-- A single closed polydisk in the (t,x) variables. -/
def fayClosedPolydisk (δ r : ℝ) : Set (ℂ × ℂ) :=
  {p | ‖p.1‖ ≤ δ ∧ ‖p.2‖ ≤ r}

/-- The actual infinite series from a family of Fay coefficients. -/
noncomputable def fayAnalyticCoefficientSum
    (c : ℕ → ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  ∑' n : ℕ, c n p.1 * p.2 ^ n

/-- The Weierstrass majorant, derived rather than postulated as
a separate summability assumption. -/
theorem fay_uniform_geometric_majorant
    (c : ℕ → ℂ → ℂ) (M R δ r : ℝ)
    (hM : 0 ≤ M) (hR : 0 < R)
    (hr : 0 ≤ r) (hrR : r < R)
    (hCauchy : ∀ (n : ℕ) (t : ℂ), ‖t‖ ≤ δ →
      ‖c n t‖ ≤ M * R⁻¹ ^ n) :
    Summable (fun n : ℕ => M * (r / R) ^ n) ∧
      ∀ (n : ℕ) (p : ℂ × ℂ),
        p ∈ fayClosedPolydisk δ r →
        ‖c n p.1 * p.2 ^ n‖ ≤ M * (r / R) ^ n := by
  have hratio0 : 0 ≤ r / R := div_nonneg hr hR.le
  have hratio1 : r / R < 1 :=
    (div_lt_iff₀ hR).mpr (by simpa using hrR)
  have hsum : Summable (fun n : ℕ => M * (r / R) ^ n) :=
    (summable_geometric_of_lt_one hratio0 hratio1).mul_left M
  refine ⟨hsum, ?_⟩
  intro n p hp
  have htz : ‖p.1‖ ≤ δ := hp.1
  have hx : ‖p.2‖ ≤ r := hp.2
  have hfrac : ‖p.2‖ / R ≤ r / R := by
    apply (div_le_div_iff₀ hR hR).mpr
    have hprod : 0 ≤ (r - ‖p.2‖) * R :=
      mul_nonneg (sub_nonneg.mpr hx) hR.le
    nlinarith [hprod]
  calc
    ‖c n p.1 * p.2 ^ n‖ =
        ‖c n p.1‖ * ‖p.2‖ ^ n := by rw [norm_mul, norm_pow]
    _ ≤ (M * R⁻¹ ^ n) * ‖p.2‖ ^ n :=
      mul_le_mul_of_nonneg_right (hCauchy n p.1 htz)
        (pow_nonneg (norm_nonneg _) _)
    _ = M * (‖p.2‖ / R) ^ n := by
      rw [div_eq_mul_inv, mul_pow]
      ring
    _ ≤ M * (r / R) ^ n :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hR.le) hfrac n)
        hM

/-- Uniform convergence of the ACTUAL infinite sum in both
plumbing parameter and local spatial coordinate, on each
strictly smaller closed polydisk. No separate uniform convergence
hypothesis appears. -/
theorem fay_uniform_convergence_on_polydisk
    (c : ℕ → ℂ → ℂ) (M R δ r : ℝ)
    (hM : 0 ≤ M) (hR : 0 < R)
    (hr : 0 ≤ r) (hrR : r < R)
    (hCauchy : ∀ (n : ℕ) (t : ℂ), ‖t‖ ≤ δ →
      ‖c n t‖ ≤ M * R⁻¹ ^ n) :
    TendstoUniformlyOn
      (fun N : ℕ => fun p : ℂ × ℂ =>
        ∑ n ∈ Finset.range N, c n p.1 * p.2 ^ n)
      (fayAnalyticCoefficientSum c)
      atTop (fayClosedPolydisk δ r) := by
  obtain ⟨hsum, hbound⟩ :=
    fay_uniform_geometric_majorant c M R δ r hM hR hr hrR hCauchy
  exact tendstoUniformlyOn_tsum_nat hsum hbound

/-- With continuous Fay coefficient functions, the uniform
series is jointly continuous on the fixed polydisk.

The remaining assertion that this sum is jointly HOLomorphic
requires a genuine Weierstrass theorem in C(K,C) or local
complex differentiability, and is kept separate. -/
theorem fay_coefficient_sum_continuousOn_polydisk
    (c : ℕ → ℂ → ℂ) (M R δ r : ℝ)
    (hM : 0 ≤ M) (hR : 0 < R)
    (hr : 0 ≤ r) (hrR : r < R)
    (hCont : ∀ n, ContinuousOn (c n) (Metric.closedBall 0 δ))
    (hCauchy : ∀ (n : ℕ) (t : ℂ), ‖t‖ ≤ δ →
      ‖c n t‖ ≤ M * R⁻¹ ^ n) :
    ContinuousOn (fayAnalyticCoefficientSum c)
      (fayClosedPolydisk δ r) := by
  obtain ⟨hsum, hbound⟩ :=
    fay_uniform_geometric_majorant c M R δ r hM hR hr hrR hCauchy
  have hterm (n : ℕ) :
      ContinuousOn (fun p : ℂ × ℂ => c n p.1 * p.2 ^ n)
        (fayClosedPolydisk δ r) := by
    have ha : ContinuousOn (fun p : ℂ × ℂ => c n p.1)
        (fayClosedPolydisk δ r) := by
      apply (hCont n).comp continuous_fst.continuousOn
      intro p hp
      have hfirst : ‖p.1‖ ≤ δ := hp.1
      simpa only [Metric.mem_closedBall, dist_zero_right] using hfirst
    exact ha.mul ((continuous_snd.pow n).continuousOn)
  exact continuousOn_tsum hterm hsum hbound

end ArithCoh.Archimedean.WentworthReverse
end
