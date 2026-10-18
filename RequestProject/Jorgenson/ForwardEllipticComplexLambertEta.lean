module

public import RequestProject.Jorgenson.ForwardEllipticComplexLambert
public import RequestProject.Jorgenson.ForwardDedekindEtaLogProduct
public import Mathlib.NumberTheory.EulerProduct.ExpLog
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Arbitrary-period elliptic Lambert series and the ACTUAL Dedekind eta

The preceding complex-Lambert source constructed the equality between
the nonreal-q Lambert series and the genuine complex-logarithm product.
Here both sides are shown summable independently so that the real part
can be taken through the infinite sums. We then specialize q to the
original complex period tau=a+i*b, b>0, and connect the logarithms to
Mathlib's ORIGINAL Dedekind eta_q terms, not an eta-valued assumption.

The precise, phase-sensitive target is

  sum_(m>=1) Re[q^m/(m*(1-q^m))]
    = -log |eta(tau)| - pi*b/12.

The 1/m is essential; losing it would change the Kronecker constant.
This is a source-level candidate: no Lean/Lake compilation or CI.
-/

@[expose] public noncomputable section

open Complex
open scoped UpperHalfPlane BigOperators

namespace ArithCoh.Jorgenson.ForwardElliptic

/-- Absolute summability of the literal positive powers of a
genuine complex q of modulus strictly below one. -/
theorem elliptic_nome_powers_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q ^ (n + 1)) := by
  have hr := summable_geometric_of_lt_one (norm_nonneg q) hq
  have hs : Summable (fun n : ℕ => ‖q‖ ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hr
  have hs' : Summable (fun n : ℕ => ‖q ^ (n + 1)‖) := by
    simpa only [norm_pow] using hs
  exact hs'.of_norm

/-- A denominator bound uniform in the phase of q, including
all nonzero powers. -/
theorem elliptic_nome_denominator_lower (q : ℂ)
    (hq : ‖q‖ < 1) (n : ℕ) :
    1 - ‖q‖ ≤ ‖1 - q ^ (n + 1)‖ := by
  have hpow :
      ‖q ^ (n + 1)‖ ≤ ‖q‖ := by
    rw [norm_pow]
    simpa only [pow_one] using
      pow_le_pow_of_le_one (norm_nonneg q) hq.le
        (show 1 ≤ n + 1 by omega)
  have htriangle :
      (1 : ℝ) ≤ ‖1 - q ^ (n + 1)‖ + ‖q ^ (n + 1)‖ := by
    calc
      (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
      _ = ‖(1 - q ^ (n + 1)) + q ^ (n + 1)‖ := by
        congr 1
        ring
      _ ≤ ‖1 - q ^ (n + 1)‖ + ‖q ^ (n + 1)‖ :=
        norm_add_le _ _
  linarith

/-- The genuine complex Lambert summand is bounded by a geometric
term with a q-dependent finite factor. This does NOT assume q real. -/
theorem elliptic_lambert_term_norm_le (q : ℂ)
    (hq : ‖q‖ < 1) (n : ℕ) :
    ‖(q ^ (n + 1) / (1 - q ^ (n + 1))) /
        (((n + 1 : ℕ) : ℂ))‖ ≤
      ‖q‖ ^ (n + 1) / (1 - ‖q‖) := by
  have hden : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have hpow : 0 ≤ ‖q‖ ^ (n + 1) :=
    pow_nonneg (norm_nonneg _) _
  have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  calc
    ‖(q ^ (n + 1) / (1 - q ^ (n + 1))) /
        (((n + 1 : ℕ) : ℂ))‖ =
        (‖q‖ ^ (n + 1) / ‖1 - q ^ (n + 1)‖) /
        ((n + 1 : ℕ) : ℝ) := by
      rw [norm_div, norm_div, norm_pow, Complex.norm_natCast]
    _ ≤ ‖q‖ ^ (n + 1) / ‖1 - q ^ (n + 1)‖ :=
      div_le_self (div_nonneg hpow (norm_nonneg _)) hn
    _ ≤ ‖q‖ ^ (n + 1) / (1 - ‖q‖) :=
      div_le_div_of_nonneg_left hpow hden
        (elliptic_nome_denominator_lower q hq n)

/-- Independent absolute summability of the COMPLEX Lambert column
series, allowing a genuine application of Complex.re_tsum. -/
theorem elliptic_lambert_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      (q ^ (n + 1) / (1 - q ^ (n + 1))) /
        (((n + 1 : ℕ) : ℂ))) := by
  have hr := summable_geometric_of_lt_one (norm_nonneg q) hq
  have hs : Summable (fun n : ℕ => ‖q‖ ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hr
  have hmajor :
      Summable (fun n : ℕ => ‖q‖ ^ (n + 1) / (1 - ‖q‖)) := by
    simpa only [div_eq_mul_inv] using
      hs.mul_right ((1 - ‖q‖)⁻¹)
  have habs : Summable (fun n : ℕ =>
      ‖(q ^ (n + 1) / (1 - q ^ (n + 1))) /
        (((n + 1 : ℕ) : ℂ))‖) :=
    Summable.of_nonneg_of_le
      (fun _ => norm_nonneg _)
      (fun n => elliptic_lambert_term_norm_le q hq n)
      hmajor
  exact habs.of_norm

/-- Real part of the true arbitrary-phase Lambert identity.
No commuting infinite sums without independent absolute
summability: each re_tsum below carries its own witness. -/
theorem elliptic_lambert_real_eq_negative_log_product
    (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ,
      ((q ^ (n + 1) / (1 - q ^ (n + 1))) /
        (((n + 1 : ℕ) : ℂ))).re) =
      -(∑' n : ℕ, Real.log ‖1 - q ^ (n + 1)‖) := by
  have hl := elliptic_lambert_summable q hq
  have hr : Summable (fun n : ℕ => Complex.log (1-q^(n+1))) :=
    (elliptic_nome_powers_summable q hq).clog_one_sub
  have hmain := congrArg Complex.re
    (ellipticLambert_eq_negativeLogProduct q hq)
  rw [Complex.re_tsum hl, Complex.re_tsum hr.neg] at hmain
  simp only [Complex.neg_re, Complex.log_re, tsum_neg] at hmain
  exact hmain

/-- Same upper-half-plane period as the ORIGINAL closed
complex-quotient flat torus, not the square tau=i specialization. -/
def originalEllipticUpperPeriod (a b : ℝ) (hb : 0 < b) : ℍ :=
  ⟨originalEllipticTau a b, by
    rw [originalEllipticTau_im]
    exact hb⟩

/-- Identify Mathlib's actual Dedekind eta factors with the
original Fourier-lattice nome to EVERY positive integer power. -/
theorem originalElliptic_eta_q_eq_nome_pow
    (a b : ℝ) (n : ℕ) :
    ModularForm.eta_q n (originalEllipticTau a b) =
      originalEllipticNome a b ^ (n + 1) := by
  rw [ModularForm.eta_q_eq_pow]
  rfl

/-- Constructed general-tau spectral Lambert constant, evaluated in
terms of the original Dedekind eta function. The factor pi*b/12
comes from the actual q^(1/24) eta prefactor, not a chosen value. -/
theorem originalElliptic_lambert_real_eq_eta (a b : ℝ)
    (hb : 0 < b) :
    (∑' n : ℕ,
      ((originalEllipticNome a b ^ (n + 1) /
        (1 - originalEllipticNome a b ^ (n + 1))) /
        (((n + 1 : ℕ) : ℂ))).re) =
      -Real.log ‖ModularForm.eta (originalEllipticTau a b)‖ -
        Real.pi * b / 12 := by
  have hLam := elliptic_lambert_real_eq_negative_log_product
    (originalEllipticNome a b)
    (originalEllipticNome_norm_lt_one a b hb)
  have hEta := ArithCoh.Jorgenson.ForwardKronecker.eta_log_norm_eq_log_product
    (originalEllipticUpperPeriod a b hb)
  have hProduct :
      Real.log ‖ModularForm.eta (originalEllipticTau a b)‖ =
        -Real.pi * b / 12 +
          (∑' n : ℕ,
            Real.log ‖1-originalEllipticNome a b ^ (n+1)‖) := by
    simpa only [originalEllipticUpperPeriod, UpperHalfPlane.mk_im,
      originalEllipticTau_im,
      originalElliptic_eta_q_eq_nome_pow] using hEta
  rw [hLam]
  linarith

end ArithCoh.Jorgenson.ForwardElliptic
