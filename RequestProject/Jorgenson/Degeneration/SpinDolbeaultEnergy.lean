module

public import RequestProject.Jorgenson.Degeneration.SpinDolbeaultModes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The energy density of the actual spin Dolbeault mode

In a conformal coordinate with density λ² and spin squared norm H=1/λ,
the squared norm of dbar w is 2/λ². For the convention Δ=2 dbar* dbar,
the energy times coordinate area density is therefore 4H|dbar u|².
We use the literal Wirtinger derivative and prove its exact first-order
square and nonnegativity. No scalar 1/4 bound is transferred to spinors,
and no self-adjoint realization or heat kernel is claimed here.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.Degeneration.Spin

open ArithCoh.Archimedean Cylinder

/-- Actual squared norm of the spin coefficient in its holomorphic frame. -/
theorem modeCoefficient_norm (n : ℤ) (v : ℝ → ℝ) (w : ℂ) :
    ‖modeCoefficient n v w‖ ^ 2 = v w.re ^ 2 := by
  rw [modeCoefficient, norm_mul, angularMode_norm, mul_one]
  simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Coordinate-area energy density, with the d-Laplacian factor 2. -/
def logSpinEnergy (a : ℝ) (n : ℤ) (v : ℝ → ℝ) (w : ℂ) : ℝ :=
  4 * logFrameMetric a w.re * ‖localDbar (modeCoefficient n v) w‖ ^ 2

/-- Exact spin energy as the square of a first-order expression. -/
theorem logSpinEnergy_factor (a : ℝ) (n : ℤ) (v : ℝ → ℝ) (w : ℂ) (v' : ℝ)
    (hv : HasDerivAt v v' w.re) :
    logSpinEnergy a n v w =
      logFrameMetric a w.re * (v' - ((n : ℝ) + 1 / 2) * v w.re) ^ 2 := by
  unfold logSpinEnergy
  linear_combination logFrameMetric a w.re * localDbar_mode_norm n v w v' hv

/-- The actual mass density in coordinate area is λ |v|². -/
theorem logSpinMass (a : ℝ) (n : ℤ) (v : ℝ → ℝ) (w : ℂ) :
    logFrameMetric a w.re * Collar.lam a w.re ^ 2 * ‖modeCoefficient n v w‖ ^ 2 =
      Collar.lam a w.re * v w.re ^ 2 := by
  rw [modeCoefficient_norm, logFrameMetric]
  by_cases h : Collar.lam a w.re = 0
  · simp [h]
  · field_simp

theorem logSpinEnergy_nonneg {a : ℝ} (ha : 0 < a) (n : ℤ)
    (v : ℝ → ℝ) (w : ℂ) (hs : w.re < 0) (hs' : -Real.pi / a < w.re) :
    0 ≤ logSpinEnergy a n v w := by
  have hH : 0 < logFrameMetric a w.re := one_div_pos.mpr (Collar.lam_pos ha hs hs')
  exact mul_nonneg (mul_nonneg (by norm_num) hH.le) (sq_nonneg _)

/-- Finite-strip quadratic-form bound, uniform in the collar length and mode. -/
theorem logSpinEnergy_integral_nonneg {a : ℝ} (ha : 0 < a) (n : ℤ)
    (v : ℝ → ℝ) (p q φ : ℝ) (hpq : p ≤ q)
    (hp : -Real.pi / a < p) (hq : q < 0) :
    0 ≤ ∫ s in p..q, logSpinEnergy a n v ((s : ℂ) + (φ : ℂ) * Complex.I) := by
  apply intervalIntegral.integral_nonneg hpq
  intro s hs
  apply logSpinEnergy_nonneg ha
  · simpa using lt_of_le_of_lt hs.2 hq
  · simpa using lt_of_lt_of_le hp hs.1

end ArithCoh.Jorgenson.Degeneration.Spin
