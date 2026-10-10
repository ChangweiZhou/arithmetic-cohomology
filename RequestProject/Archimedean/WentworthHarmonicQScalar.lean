module

public import RequestProject.Archimedean.WentworthPerturbedGraph
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Tactic

set_option autoImplicit false

/-!
# Wentworth harmonic normalization from an actual exterior boundary perturbation

Let P = |V| + Q on the strictly positive real Fourier coefficients,
where |V| has eigenvalues n = 1,2,... and Q is a bounded, possibly
non-diagonal, real linear boundary perturbation on ℓ².

The actual Fourier harmonic ODE with initial normal derivative P f
has positive-mode solution

   u_n(t) = cosh(n*t) f_n + sinh(n*t)/n (n*f_n + (Q f)_n)
          = exp(n*t) (f_n + k_t(n) (Q f)_n),

where the **derived** scalar multiplier is

   k_t(n) = (1 - exp(-2*n*t)) / (2*n),  n>0;
   k_t(0) = 0.

For t≥0, 0≤k_t(n)≤1/2 for EVERY n, independently of t.
The zero-mode is held fixed. In the next module we construct the
bounded diagonal operator diag(k_t) and derive its norm ≤1/2, giving
a geometric-series inverse whenever the independently supplied Q
has ‖Q‖<2.

This is genuine infinite harmonic Fourier ODE data for a supplied
bounded exterior perturbation Q, *not* a construction of Q from a
Riemann-surface Dirichlet problem. Q is not presumed self-adjoint.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthHarmonicQ

/-- Scalar diagonal factor obtained by normalizing the exact cosh/sinh
harmonic continuation by the growing disk mode exp(n*t). -/
def normalizedWeight (t : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else (1 - Real.exp (-(2 * (n : ℝ) * t))) / (2 * (n : ℝ))

theorem normalizedWeight_zero (t : ℝ) :
    normalizedWeight t 0 = 0 := by
  simp [normalizedWeight]

theorem normalizedWeight_time_zero (n : ℕ) :
    normalizedWeight 0 n = 0 := by
  by_cases hn : n = 0
  · simp [normalizedWeight, hn]
  · simp [normalizedWeight, hn]

/-- The normalized harmonic correction is nonnegative for inward time. -/
theorem normalizedWeight_nonneg (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ normalizedWeight t n := by
  by_cases hn : n = 0
  · simp [normalizedWeight, hn]
  · have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hden : 0 < 2 * (n : ℝ) := by positivity
    have hxt : 0 ≤ 2 * (n : ℝ) * t := by positivity
    have he : Real.exp (-(2 * (n : ℝ) * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr hxt)
    rw [normalizedWeight, if_neg hn]
    exact div_nonneg (sub_nonneg.mpr he) hden.le

/-- The key uniform one-half bound, independent of Fourier cutoff or t. -/
theorem normalizedWeight_le_half (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    normalizedWeight t n ≤ 1 / 2 := by
  by_cases hn : n = 0
  · simp [normalizedWeight, hn]
  · have hnat : (1 : ℝ) ≤ n := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hnpos : 0 < (n : ℝ) := by linarith
    have hden : 0 < 2 * (n : ℝ) := by positivity
    have hexp : 0 ≤ Real.exp (-(2 * (n : ℝ) * t)) :=
      (Real.exp_pos _).le
    rw [normalizedWeight, if_neg hn]
    apply (div_le_iff₀ hden).2
    nlinarith

/-- A stronger collar estimate: k_t(n) ≤ t.  In particular K_t tends
uniformly to zero in operator norm as t↓0, for every fixed bounded Q.
This removes the need for a globally small ‖Q‖ near t=0. -/
theorem normalizedWeight_le_time (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    normalizedWeight t n ≤ t := by
  by_cases hn : n = 0
  · simpa [normalizedWeight, hn] using ht
  · have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hden : 0 < 2 * (n : ℝ) := by positivity
    have he := Real.one_sub_le_exp_neg (2 * (n : ℝ) * t)
    have he' : 1 - Real.exp (-(2 * (n : ℝ) * t)) ≤
        2 * (n : ℝ) * t := by linarith
    rw [normalizedWeight, if_neg hn]
    apply (div_le_iff₀ hden).2
    nlinarith

/-- Exact identity needed to factor the ACTUAL harmonic cosh/sinh solution.
No desired boundary operator equation is inserted as a hypothesis. -/
theorem exp_mul_normalizedWeight (t : ℝ) (n : ℕ) (hn : n ≠ 0) :
    Real.exp ((n : ℝ) * t) * normalizedWeight t n =
      Real.sinh ((n : ℝ) * t) / (n : ℝ) := by
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hE :
      Real.exp ((n : ℝ) * t) * Real.exp (-(2 * (n : ℝ) * t)) =
        Real.exp (-((n : ℝ) * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [normalizedWeight, if_neg hn, Real.sinh_eq]
  field_simp [hnr]
  rw [mul_sub, mul_one]
  rw [show -((n : ℝ) * t * 2) = -(2 * (n : ℝ) * t) by ring, hE]

end ArithCoh.Archimedean.WentworthHarmonicQ

end
