module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# A genuine one-node genus-one specialization of Jorgenson Theorem 2.4

For T>0 set q=exp(-T/2) and period Ω_T=i T/(4π).
The Tate uniformization E_q = Cˣ/q^Z identifies the periods of
 dz/(2π i z) with 1 and Ω_T.  The latter global geometric fact is
explained in the accompanying mathematics report, but is NOT
constructed as a compact quotient in Lean here.

The theta estimates below use Mathlib's ACTUAL Z-indexed one-variable
Jacobi theta, specifically `norm_jacobiTheta_sub_one_le`; no assumed
theta summability or limiting period theorem is supplied.  This module
imports ONLY Mathlib and has no dependency on the prior forward agent.

These proofs are source-level drafts: this runtime has no Lean compiler.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardTate

open Complex Real

/-- The positive real Tate nome of logarithmic length T. -/
def tateNome (T : ℝ) : ℝ := Real.exp (-T / 2)

/-- One normalized period block: its imaginary part is exactly T/(4π). -/
def tatePeriod (T : ℝ) : ℂ := ⟨0, T / (4 * Real.pi)⟩

/-- The true Jacobi theta sum, not a modeled finite sum. -/
def tateTheta (T : ℝ) : ℂ := jacobiTheta (tatePeriod T)

/-- The normal Fourier-mode ratio, equal to sqrt(|q|) mathematically. -/
def tateRadius (T : ℝ) : ℝ := Real.exp (-T / 4)

/-- An explicit elementary theta-error radius. -/
def tateThetaError (T : ℝ) : ℝ :=
  2 * tateRadius T / (1 - tateRadius T)

/-- Its period has a genuinely positive imaginary part for T>0. -/
theorem tatePeriod_im_pos (T : ℝ) (hT : 0 < T) :
    0 < (tatePeriod T).im := by
  change 0 < T / (4 * Real.pi)
  exact div_pos hT (mul_pos (by norm_num) Real.pi_pos)

/-- Exact positivity and smallness of the Gaussian mode ratio. -/
theorem tateRadius_pos_lt_one (T : ℝ) (hT : 0 < T) :
    0 < tateRadius T ∧ tateRadius T < 1 := by
  constructor
  · exact Real.exp_pos _
  · unfold tateRadius
    rw [Real.exp_lt_one_iff]
    linarith

/-- The known Mathlib theta-series theorem, specialized to Tate periods. -/
theorem tateTheta_sub_one_bound (T : ℝ) (hT : 0 < T) :
    ‖tateTheta T - 1‖ ≤ tateThetaError T := by
  have ht := tatePeriod_im_pos T hT
  have h := norm_jacobiTheta_sub_one_le ht
  have he : Real.exp (-(Real.pi * (tatePeriod T).im)) = tateRadius T := by
    change Real.exp (-(Real.pi * (T / (4 * Real.pi)))) = Real.exp (-T / 4)
    congr 1
    field_simp [Real.pi_ne_zero]
    <;> ring
  simpa [tateTheta, tateThetaError, he, div_eq_mul_inv,
    mul_comm, mul_left_comm, mul_assoc] using h

/-- The Jacobi theta is nonzero once its explicit radius is small. -/
theorem tateTheta_nonzero (T : ℝ) (hT : 0 < T)
    (hr : tateRadius T ≤ (1 / 5 : ℝ)) : tateTheta T ≠ 0 := by
  have hr0 := (tateRadius_pos_lt_one T hT).1
  have hr1 := (tateRadius_pos_lt_one T hT).2
  have hden : 0 < 1 - tateRadius T := sub_pos.mpr hr1
  have he : 2 * tateThetaError T ≤ 1 := by
    unfold tateThetaError
    rw [show 2 * (2 * tateRadius T / (1 - tateRadius T)) =
      4 * tateRadius T / (1 - tateRadius T) by ring]
    apply (div_le_iff₀ hden).mpr
    linarith
  have hb := tateTheta_sub_one_bound T hT
  have hn : 1 - ‖tateTheta T‖ ≤ ‖tateTheta T - (1 : ℂ)‖ := by
    have hreverse := abs_norm_sub_norm_le (tateTheta T) (1 : ℂ)
    have hlow := (abs_le.mp hreverse).1
    norm_num at hlow ⊢
    linarith
  have hpos : 0 < ‖tateTheta T‖ := by
    linarith
  exact norm_pos_iff.mp hpos

/-- A self-contained real logarithm bound near one.  This avoids importing
any of the still-uncompiled genus-two forward modules. -/
theorem log_close_to_one (x eps : ℝ) (heps : 0 ≤ eps)
    (hsmall : 2 * eps ≤ 1) (hnear : |x - 1| ≤ eps) :
    |Real.log x| ≤ 2 * eps := by
  have hparts := abs_le.mp hnear
  have hx : 0 < x := by linarith
  have hxhalf : (1 / 2 : ℝ) ≤ x := by linarith
  have hup := Real.log_le_sub_one_of_pos hx
  have hlow := Real.one_sub_inv_le_log_of_pos hx
  have hfrac : (1 - x) / x ≤ 2 * eps := by
    apply (div_le_iff₀ hx).mpr
    have hm : 0 ≤ eps * (2 * x - 1) := by
      exact mul_nonneg heps (by linarith)
    nlinarith
  have heq : 1 - x⁻¹ = -((1 - x) / x) := by
    field_simp [hx.ne']
    <;> ring
  rw [heq] at hlow
  apply abs_le.mpr
  constructor
  · linarith
  · linarith

/-- The squared zero-characteristic theta norm for the actual period. -/
def tateThetaSquaredNorm (T : ℝ) : ℝ :=
  Real.sqrt (T / (4 * Real.pi)) * ‖tateTheta T‖ ^ 2

/-- The exact identity behind Jorgenson's one-node logarithmic term. -/
theorem tateThetaMetric_exact (T : ℝ) (hT : 0 < T)
    (hz : tateTheta T ≠ 0) :
    -Real.log (tateThetaSquaredNorm T) -
      Real.log ((4 * Real.pi) / T) / 2 =
        -2 * Real.log ‖tateTheta T‖ := by
  have hfour : 0 < 4 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have htime : 0 < T / (4 * Real.pi) := div_pos hT hfour
  have hs : Real.sqrt (T / (4 * Real.pi)) ≠ 0 :=
    (Real.sqrt_pos.mpr htime).ne'
  have hn : ‖tateTheta T‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  unfold tateThetaSquaredNorm
  rw [Real.log_mul hs (pow_ne_zero 2 hn), Real.log_sqrt htime.le,
      Real.log_pow, Real.log_div hT.ne' hfour.ne',
      Real.log_div hfour.ne' hT.ne']
  ring

/-- Quantitative genus-one nonseparating specialization of corrected 2.4.
The right side decays exponentially as T tends to +infinity. -/
theorem tateThetaMetric_one_node_bound
    (T : ℝ) (hT : 0 < T) (hr : tateRadius T ≤ (1 / 5 : ℝ)) :
    |(-Real.log (tateThetaSquaredNorm T) -
        Real.log ((4 * Real.pi) / T) / 2)| ≤
      8 * tateRadius T / (1 - tateRadius T) := by
  have hr0 := (tateRadius_pos_lt_one T hT).1
  have hr1 := (tateRadius_pos_lt_one T hT).2
  have hden : 0 < 1 - tateRadius T := sub_pos.mpr hr1
  have he : 0 ≤ tateThetaError T := by
    exact div_nonneg (mul_nonneg (by norm_num) hr0.le) hden.le
  have hesmall : 2 * tateThetaError T ≤ 1 := by
    unfold tateThetaError
    rw [show 2 * (2 * tateRadius T / (1 - tateRadius T)) =
      4 * tateRadius T / (1 - tateRadius T) by ring]
    apply (div_le_iff₀ hden).mpr
    linarith
  have hbound := tateTheta_sub_one_bound T hT
  have hdelta : |‖tateTheta T‖ - (1 : ℝ)| ≤ tateThetaError T := by
    have h := (abs_norm_sub_norm_le (tateTheta T) (1 : ℂ)).trans hbound
    simpa using h
  have hlog := log_close_to_one ‖tateTheta T‖ (tateThetaError T)
    he hesmall hdelta
  have hz := tateTheta_nonzero T hT hr
  rw [tateThetaMetric_exact T hT hz]
  calc
    |(-2 * Real.log ‖tateTheta T‖)| =
        2 * |Real.log ‖tateTheta T‖| := by
          rw [abs_mul]
          norm_num
    _ ≤ 2 * (2 * tateThetaError T) :=
        mul_le_mul_of_nonneg_left hlog (by norm_num)
    _ = 8 * tateRadius T / (1 - tateRadius T) := by
        unfold tateThetaError
        ring

end ArithCoh.Jorgenson.ForwardTate
