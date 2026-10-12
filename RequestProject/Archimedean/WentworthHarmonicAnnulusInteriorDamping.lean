module

public import RequestProject.Archimedean.WentworthHarmonicFiniteGalerkin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic

set_option autoImplicit false

/-!
# A genuine positive-width annulus gains Fourier derivatives in its interior

If a harmonic Fourier mode has zero value at the *inner* circle,
its value on an intermediate circle is suppressed, relative to the
outer circle, by exp(-|n| * (outer - middle)).  This is independent
of the inner-to-middle separation.  It is exactly the high-frequency
mechanism missing from the previous O(sqrt(b-a)) L²-only argument for
Dirichlet minimizer traces.

The proof uses the original explicit harmonicModePosition, not a
postulated annulus solution, and retains the outer-circle distance.

This is one analytic producer; the original global harmonic minimizer
must still be attached frequency-by-frequency to the two-circle ODE
and its fixed-outer-circle trace must be bounded by geometric energy.
No full geometric H¹ lift or bosonization determinant is claimed.
No Lean compilation was run.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthHarmonic

/-- A strict positive outer margin exponentially suppresses the
interior hyperbolic-sine ratio.  The inequality is uniform even as
the *inner* interval width tends to zero. -/
theorem sinh_ratio_le_exp_negative_gap
    (x d : ℝ) (hx : 0 ≤ x) (hd : 0 < d) :
    Real.sinh x / Real.sinh (x + d) ≤ Real.exp (-d) := by
  have hIdentity :
      Real.sinh (x + d) =
        Real.exp d * Real.sinh x +
          Real.sinh d * Real.exp (-x) := by
    rw [Real.sinh_add, ← Real.cosh_add_sinh d,
      ← Real.cosh_sub_sinh x]
    ring
  have hSinD : 0 ≤ Real.sinh d :=
    (Real.sinh_nonneg_iff).mpr hd.le
  have hBase : Real.exp d * Real.sinh x ≤
      Real.sinh (x + d) := by
    rw [hIdentity]
    exact le_add_of_nonneg_right
      (mul_nonneg hSinD (Real.exp_pos _).le)
  have hSinPos : 0 < Real.sinh (x + d) :=
    (Real.sinh_pos_iff).mpr (by linarith)
  apply (div_le_iff₀ hSinPos).mpr
  calc
    Real.sinh x =
        (Real.exp (-d) * Real.exp d) * Real.sinh x := by
          rw [← Real.exp_add]
          simp
    _ = Real.exp (-d) * (Real.exp d * Real.sinh x) := by ring
    _ ≤ Real.exp (-d) * Real.sinh (x + d) :=
      mul_le_mul_of_nonneg_left hBase (Real.exp_pos _).le

/-- The genuine explicit positive-frequency harmonic solution with
zero initial value has an EXACT interior/outer value ratio.
No unknown radial derivative appears on the RHS. -/
theorem harmonicModePosition_zero_inner_interpolation
    (omega v t s : ℝ) (hω : 0 < omega) (ht : 0 < t) (hts : t < s) :
    harmonicModePosition omega 0 v t =
      (Real.sinh (omega * t) / Real.sinh (omega * s)) *
        harmonicModePosition omega 0 v s := by
  have hs : 0 < Real.sinh (omega * s) :=
    (Real.sinh_pos_iff).mpr (mul_pos hω (by linarith))
  unfold harmonicModePosition
  simp only [mul_zero, zero_add]
  field_simp [hω.ne', hs.ne']
  ring

/-- Genuine harmonic annulus interior damping. The *fixed outer
margin* s-t, not the shrinking inner width t, governs the estimate. -/
theorem harmonicModePosition_zero_inner_damped
    (omega v t s : ℝ) (hω : 0 < omega) (ht : 0 < t) (hts : t < s) :
    ‖harmonicModePosition omega 0 v t‖ ≤
      Real.exp (-(omega * (s - t))) *
        ‖harmonicModePosition omega 0 v s‖ := by
  have hInner : 0 ≤ omega * t := (mul_pos hω ht).le
  have hGap : 0 < omega * (s - t) :=
    mul_pos hω (sub_pos.mpr hts)
  have hArg : omega * s =
      omega * t + omega * (s - t) := by ring
  have hRatio :
      Real.sinh (omega * t) / Real.sinh (omega * s) ≤
        Real.exp (-(omega * (s - t))) := by
    rw [hArg]
    exact sinh_ratio_le_exp_negative_gap
      (omega * t) (omega * (s - t)) hInner hGap
  have hPositive :
      0 ≤ Real.sinh (omega * t) / Real.sinh (omega * s) := by
    apply div_nonneg
    · exact (Real.sinh_nonneg_iff).mpr hInner
    · exact (Real.sinh_nonneg_iff).mpr
        (mul_nonneg hω.le (by linarith))
  rw [harmonicModePosition_zero_inner_interpolation
    omega v t s hω ht hts, norm_mul,
    Real.norm_eq_abs, abs_of_nonneg hPositive]
  exact mul_le_mul_of_nonneg_right hRatio (norm_nonneg _)

/-- Elementary quantitative exponential smoothing of ONE Fourier
derivative, with the actual geometric collar width in the denominator. -/
theorem frequency_mul_exp_negative_le_inverse_gap
    (omega d : ℝ) (hω : 0 ≤ omega) (hd : 0 < d) :
    omega * Real.exp (-(omega * d)) ≤ 1 / d := by
  have hExp : omega * d ≤ Real.exp (omega * d) := by
    have h := Real.add_one_le_exp (omega * d)
    linarith
  have hExpInv : Real.exp (omega * d) *
      Real.exp (-(omega * d)) = 1 := by
    rw [← Real.exp_add]
    simp
  have hProduct :
      (omega * d) * Real.exp (-(omega * d)) ≤ 1 := by
    calc
      _ ≤ Real.exp (omega * d) * Real.exp (-(omega * d)) :=
        mul_le_mul_of_nonneg_right hExp (Real.exp_pos _).le
      _ = 1 := hExpInv
  apply (le_div_iff₀ hd).mpr
  calc
    (omega * Real.exp (-(omega * d))) * d =
        (omega * d) * Real.exp (-(omega * d)) := by ring
    _ ≤ 1 := hProduct

/-- For ZERO inner Fourier boundary value, the intermediate circle
has first-angular-derivative norm at most 1/(outer-middle width)
times the outer-circle value norm, frequency by frequency. -/
theorem harmonicModePosition_zero_inner_first_derivative_bound
    (omega v t s : ℝ) (hω : 0 < omega) (ht : 0 < t) (hts : t < s) :
    omega * ‖harmonicModePosition omega 0 v t‖ ≤
      (1 / (s - t)) * ‖harmonicModePosition omega 0 v s‖ := by
  have hDecay := harmonicModePosition_zero_inner_damped
    omega v t s hω ht hts
  have hWeight := frequency_mul_exp_negative_le_inverse_gap
    omega (s - t) hω.le (sub_pos.mpr hts)
  calc
    omega * ‖harmonicModePosition omega 0 v t‖ ≤
        omega * (Real.exp (-(omega * (s - t))) *
          ‖harmonicModePosition omega 0 v s‖) :=
      mul_le_mul_of_nonneg_left hDecay hω.le
    _ = (omega * Real.exp (-(omega * (s - t)))) *
          ‖harmonicModePosition omega 0 v s‖ := by ring
    _ ≤ (1 / (s - t)) *
          ‖harmonicModePosition omega 0 v s‖ :=
      mul_le_mul_of_nonneg_right hWeight (norm_nonneg _)

end ArithCoh.Archimedean.WentworthHarmonic
end
