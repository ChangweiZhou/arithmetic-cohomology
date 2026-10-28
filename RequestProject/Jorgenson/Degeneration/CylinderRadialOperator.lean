module

public import RequestProject.Jorgenson.Degeneration.HyperbolicCylinder
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Radial scalar Laplacian on the hyperbolic cylinder

For dr² + ℓ² cosh²(r) dθ², a mode of angular frequency k has positive
Laplacian -u'' - tanh(r) u' + k²/(ℓ² cosh²(r)) u. Multiplication by
cosh(r)^(-1/2) conjugates it to -v'' + V v, where

    V = 1/4 + (1/4 + (k/ℓ)²)/cosh²(r).

The conjugation is proved for actual derivatives, rather than formal jets.
The half-integral frequencies give the angular barrier for an anti-periodic
scalar section. These computations do not identify this scalar twisted
operator with the spinor Dolbeault Laplacian; that geometric identification
and the heat-kernel construction remain separate tasks.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.Degeneration.Cylinder

/-- Logarithmic derivative of the Riemannian density cosh(r). -/
def drift (r : ℝ) : ℝ := Real.sinh r / Real.cosh r

theorem drift_deriv (r : ℝ) : HasDerivAt drift (1 / Real.cosh r ^ 2) r := by
  convert (Real.hasDerivAt_sinh r).div (Real.hasDerivAt_cosh r)
    (Real.cosh_pos r).ne' using 1
  field_simp
  nlinarith [cosh_sq_sub_sinh_sq r]

theorem drift_sq (r : ℝ) : drift r ^ 2 = 1 - 1 / Real.cosh r ^ 2 := by
  unfold drift
  field_simp
  nlinarith [cosh_sq_sub_sinh_sq r]

/-- Unitary half-density factor, from Lebesgue to cosh(r) dr. -/
def densityWeight (r : ℝ) : ℝ := Real.exp (-Real.log (Real.cosh r) / 2)

theorem densityWeight_pos (r : ℝ) : 0 < densityWeight r := Real.exp_pos _

theorem densityWeight_deriv (r : ℝ) :
    HasDerivAt densityWeight (-drift r / 2 * densityWeight r) r := by
  convert (((Real.hasDerivAt_cosh r).log (Real.cosh_pos r).ne').neg.div_const 2).exp
    using 1
  simp only [densityWeight, drift, Pi.neg_apply]
  ring

/-- The weight really removes the radial measure density. -/
theorem densityWeight_isometry (r : ℝ) : densityWeight r ^ 2 * Real.cosh r = 1 := by
  have h : densityWeight r ^ 2 = Real.exp (-Real.log (Real.cosh r)) := by
    rw [densityWeight, sq, ← Real.exp_add]
    congr 1
    ring
  rw [h, Real.exp_neg, Real.exp_log (Real.cosh_pos r)]
  exact inv_mul_cancel₀ (Real.cosh_pos r).ne'

/-- First derivative of the weight, as a named function for iterating deriv. -/
def densityWeightD (r : ℝ) : ℝ := -drift r / 2 * densityWeight r

theorem densityWeightD_deriv (r : ℝ) :
    HasDerivAt densityWeightD
      ((drift r ^ 2 / 4 - 1 / (2 * Real.cosh r ^ 2)) * densityWeight r) r := by
  convert (((drift_deriv r).neg.div_const 2).mul (densityWeight_deriv r)) using 1
  simp only [Pi.neg_apply]
  ring

/-- Positive scalar Laplace-Beltrami expression at angular frequency k. -/
def radialOperator (ℓ k : ℝ) (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  -deriv (deriv u) r - drift r * deriv u r + (k / (ℓ * Real.cosh r)) ^ 2 * u r

/-- The separated operator agrees with the divergence-form expression from
f(r) dr dθ, with f = ℓ cosh r. -/
theorem radial_divergence {ℓ : ℝ} (hℓ : ℓ ≠ 0) (k : ℝ) (u : ℝ → ℝ) (r : ℝ)
    (hu : DifferentiableAt ℝ (deriv u) r) :
    radialOperator ℓ k u r =
      -deriv (fun s => warp ℓ s * deriv u s) r / warp ℓ r +
        (k / warp ℓ r) ^ 2 * u r := by
  have hd := ((warp_deriv ℓ r).mul hu.hasDerivAt).deriv
  change deriv (fun s => warp ℓ s * deriv u s) r = _ at hd
  rw [hd]
  unfold radialOperator warp drift
  field_simp
  ring

/-- The conjugated one-dimensional potential. -/
def potential (ℓ k r : ℝ) : ℝ :=
  1 / 4 + (1 / 4 + (k / ℓ) ^ 2) / Real.cosh r ^ 2

/-- Exact conjugation of the differential operator for a twice differentiable
function. All derivatives on the left are Lean's actual `deriv`. -/
theorem radial_conjugation (ℓ k : ℝ) (v v₁ v₂ : ℝ → ℝ)
    (hv : ∀ r, HasDerivAt v (v₁ r) r)
    (hv₁ : ∀ r, HasDerivAt v₁ (v₂ r) r) (r : ℝ) :
    radialOperator ℓ k (fun s => densityWeight s * v s) r =
      densityWeight r * (-v₂ r + potential ℓ k r * v r) := by
  have hfirst : deriv (fun s => densityWeight s * v s) =
      fun s => densityWeightD s * v s + densityWeight s * v₁ s := by
    funext s
    exact ((densityWeight_deriv s).mul (hv s)).deriv
  have hsecond := (((densityWeightD_deriv r).mul (hv r)).add
    ((densityWeight_deriv r).mul (hv₁ r))).deriv
  change deriv (fun s => densityWeightD s * v s + densityWeight s * v₁ s) r = _ at hsecond
  unfold radialOperator
  rw [hfirst, hsecond]
  unfold densityWeightD potential
  have hk : (k / (ℓ * Real.cosh r)) ^ 2 = (k / ℓ) ^ 2 / Real.cosh r ^ 2 := by
    rw [div_mul_eq_div_div, div_pow]
  rw [hk]
  linear_combination densityWeight r * v r / 4 * drift_sq r

/-- Uniform lower potential, independent of circumference and angular mode. -/
theorem potential_ge_quarter (ℓ k r : ℝ) : 1 / 4 ≤ potential ℓ k r := by
  unfold potential
  have h : 0 ≤ (1 / 4 + (k / ℓ) ^ 2) / Real.cosh r ^ 2 := by positivity
  linarith

/-- The half-integral angular modes have no zero frequency. -/
theorem half_integer_sq (n : ℤ) : (1 / 4 : ℝ) ≤ ((n : ℝ) + 1 / 2) ^ 2 := by
  by_cases hn : 0 ≤ n
  · have hn' : (0 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  · have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    nlinarith

/-- Frequencies of θ ↦ exp(2πi(n+α)θ), with θ of period one. -/
def frequency (n : ℤ) (α : ℝ) : ℝ := 2 * Real.pi * ((n : ℝ) + α)

theorem half_frequency_sq (n : ℤ) : Real.pi ^ 2 ≤ frequency n (1 / 2) ^ 2 := by
  have h := mul_le_mul_of_nonneg_left (half_integer_sq n) (sq_nonneg (2 * Real.pi))
  unfold frequency
  nlinarith [h]

/-- Extra barrier for anti-periodic scalar modes, before any spinor identification. -/
theorem half_mode_barrier (ℓ r : ℝ) (n : ℤ) :
    1 / 4 + (1 / 4 + (Real.pi / ℓ) ^ 2) / Real.cosh r ^ 2 ≤
      potential ℓ (frequency n (1 / 2)) r := by
  have h := div_le_div_of_nonneg_right (half_frequency_sq n) (sq_nonneg ℓ)
  rw [← div_pow, ← div_pow] at h
  unfold potential
  gcongr

/-- A potential lower bound on any fixed-width Fermi window. -/
theorem potential_window (ℓ k R r : ℝ) (hr : |r| ≤ R) :
    1 / 4 + (1 / 4 + (k / ℓ) ^ 2) / Real.cosh R ^ 2 ≤ potential ℓ k r := by
  have hc : Real.cosh r ≤ Real.cosh R :=
    Real.cosh_le_cosh.mpr (hr.trans (le_abs_self R))
  unfold potential
  gcongr

/-- Circumference-dependent barrier on a fixed window for every half mode. -/
theorem half_mode_window (ℓ R r : ℝ) (n : ℤ) (hr : |r| ≤ R) :
    1 / 4 + (1 / 4 + (Real.pi / ℓ) ^ 2) / Real.cosh R ^ 2 ≤
      potential ℓ (frequency n (1 / 2)) r :=
  (half_mode_barrier ℓ R n).trans (potential_window ℓ (frequency n (1 / 2)) R r hr)

end ArithCoh.Jorgenson.Degeneration.Cylinder
