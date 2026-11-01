module

public import RequestProject.Jorgenson.ForwardKroneckerActualRowDomination
public import RequestProject.Jorgenson.ForwardKroneckerGammaFactor
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Continuum integral of the ORIGINAL real Epstein row, arbitrary m and p

The preceding Gamma/Gaussian construction proves the unit-row integral
  integral_R (1+x^2)^(-p) dx = sqrt(pi)*Gamma(p-1/2)/Gamma(p).

For m>0, p>1/2, we now construct the exact scaling x=m*u,
  integral_R (m^2+x^2)^(-p) dx
     = m^(1-2*p)*sqrt(pi)*Gamma(p-1/2)/Gamma(p).

This connects the actual sum-minus-INTEGRAL residual already
constructed at every m,p to the Gamma factor which occurs in the
genuine Epstein row decomposition, without an assumed integral
or Kronecker value. No Lean compilation or CI was run.
-/

@[expose] public noncomputable section

open Set MeasureTheory

namespace ArithCoh.Jorgenson.ForwardKronecker

/-- The literal reciprocal-quadratic row factors under x=m*u. -/
theorem actualRealRowKernel_scaling (m p x : ℝ) (hm : 0 < m) :
    actualRealRowKernel m p x =
      m ^ (-2 * p) * actualRealRowKernel 1 p (x / m) := by
  have hd : m ^ 2 + x ^ 2 ≠ 0 := by
    have h : 0 < m ^ 2 + x ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos hm) (sq_nonneg x)
    exact h.ne'
  have hrec : (1 : ℝ) + (x / m) ^ 2 ≠ 0 := by positivity
  have hfactor : 1 / (m ^ 2 + x ^ 2) =
      (1 / m ^ 2) * (1 / (1 + (x / m) ^ 2)) := by
    field_simp [hm.ne', hd, hrec]
  have hpow : (1 / m ^ 2) ^ p = m ^ (-2 * p) := by
    calc
      (1 / m ^ 2) ^ p = (m ^ 2) ^ (-p) := by
        rw [one_div, Real.rpow_neg_eq_inv_rpow]
      _ = (m ^ (2 : ℝ)) ^ (-p) := by
        rw [Real.rpow_two]
      _ = m ^ (-2 * p) := by
        rw [← Real.rpow_mul hm.le]
        congr 1
        ring
  unfold actualRealRowKernel
  simp only [one_pow]
  rw [hfactor, Real.mul_rpow
    (one_div_nonneg.mpr (sq_nonneg m))
    (one_div_nonneg.mpr (by positivity : 0 ≤ 1 + (x / m) ^ 2))]
  rw [hpow]

/-- The ORIGINAL continuum row is the m=1 Gamma/Gaussian integral
scaled by the actual positive x-coordinate parameter m. -/
theorem actualRealRowKernel_integral_scaled (m p : ℝ)
    (hm : 0 < m) (hp : 1 / 2 < p) :
    (∫ x : ℝ, actualRealRowKernel m p x) =
      m ^ (1 - 2 * p) *
        (Real.sqrt Real.pi * Real.Gamma (p - 1 / 2) / Real.Gamma p) := by
  have hunit :
      (∫ x : ℝ, actualRealRowKernel 1 p x) =
        Real.sqrt Real.pi * Real.Gamma (p - 1 / 2) / Real.Gamma p := by
    have h := reciprocalQuadratic_integral p hp
    simpa only [actualRealRowKernel, one_pow] using h
  simp_rw [actualRealRowKernel_scaling m p _ hm]
  rw [integral_const_mul,
    Measure.integral_comp_div (actualRealRowKernel 1 p) m,
    abs_of_pos hm, smul_eq_mul, hunit]
  have hscale :
      m ^ (-2 * p) * m = m ^ (1 - 2 * p) := by
    calc
      m ^ (-2 * p) * m =
          m ^ (-2 * p) * m ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = m ^ (-2 * p + 1) := by rw [← Real.rpow_add hm]
      _ = m ^ (1 - 2 * p) := by
        congr 1
        ring
  rw [← mul_assoc, hscale]

/-- Exact identification with the factor already differentiated in
ForwardKroneckerGammaFactor. -/
theorem actualRealRowKernel_integral_gammaFactor (m p : ℝ)
    (hm : 0 < m) (hp : 1 / 2 < p) :
    (∫ x : ℝ, actualRealRowKernel m p x) =
      m ^ (1 - 2 * p) * (rowGammaFactor p / 2) := by
  rw [actualRealRowKernel_integral_scaled m p hm hp]
  unfold rowGammaFactor
  ring

/-- Literal evenness of the original reciprocal-quadratic row at
EVERY exponent, not just at the special value p=1. -/
theorem actualRealRowKernel_even (m p : ℝ) :
    (fun x : ℝ => actualRealRowKernel m p x).Even := by
  intro x
  simp [actualRealRowKernel]

/-- The actual positive half-line integral is exactly half of the
previously constructed complete Gamma/Gaussian integral.
The factor two is derived by splitting ℝ into its positive and
negative half-lines, with evenness from the original kernel. -/
theorem actualRealRowKernel_halfIntegral_gammaFactor (m p : ℝ)
    (hm : 1 ≤ m) (hp : 1 / 2 < p) :
    2 * (∫ x : ℝ in Ioi 0, actualRealRowKernel m p x) =
      m ^ (1 - 2 * p) * (rowGammaFactor p / 2) := by
  have hfull := actualRealRowKernel_integral_gammaFactor m p
    (lt_of_lt_of_le zero_lt_one hm) hp
  have hint : Integrable (actualRealRowKernel m p) :=
    actualRealRowKernel_integrable m p hm hp
  have hneg : (∫ x : ℝ in Iic 0, actualRealRowKernel m p x) =
      ∫ x : ℝ in Ioi 0, actualRealRowKernel m p x := by
    calc
      _ = ∫ x : ℝ in Ioi 0, actualRealRowKernel m p (-x) := by
        simpa only [neg_zero] using
          (integral_comp_neg_Ioi 0 (actualRealRowKernel m p)).symm
      _ = _ := setIntegral_congr_fun measurableSet_Ioi
        (fun x hx => actualRealRowKernel_even m p x)
  have heq : 2 * (∫ x : ℝ in Ioi 0, actualRealRowKernel m p x) =
      ∫ x : ℝ, actualRealRowKernel m p x := by
    rw [← integral_add_compl (s := Ioi 0) (by simp) hint,
      compl_Ioi, hneg]
    ring
  exact heq.trans hfull


end ArithCoh.Jorgenson.ForwardKronecker
