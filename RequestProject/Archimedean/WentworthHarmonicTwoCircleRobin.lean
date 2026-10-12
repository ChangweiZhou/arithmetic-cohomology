module

public import RequestProject.Archimedean.WentworthHarmonicFiniteGalerkin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic

set_option autoImplicit false

/-!
# The actual harmonic scalar ODE eliminates the outer Robin derivative

This is the next mathematical input for realizing the ORIGINAL compact
surface's geometric DtN remainder as a bounded operator on circle L².
The explicit harmonic mode already constructed in the Wentworth finite
Galerkin producer is used verbatim, not replaced with an abstract ODE
solution or a hypothesized resolvent.

For every omega>0 and collar width s>0, with initial value a and
velocity v, its outward Robin remainder q(0) = -v-omega*a satisfies

  sinh(omega*s) q(0) = omega*(exp(-omega*s)*a-u(s)),
  |q(0)| <= (|a|+|u(s)|)/s.

The second formula is a genuine estimate from VALUES at two circles,
not a derivative estimate requiring an a priori outer normal bound.
Only the zero frequency must be handled separately on a compact
exterior; the original DtN zero-flux theorem already supplies this.
-/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthHarmonic

/-- The scalar exterior-oriented log-radius Robin remainder of the
original explicit two-sided harmonic ODE solution. -/
def harmonicModeExteriorRobin (omega a v t : ℝ) : ℝ :=
  -harmonicModeVelocity omega a v t - omega * harmonicModePosition omega a v t

@[simp] theorem harmonicModeExteriorRobin_zero (omega a v : ℝ) :
    harmonicModeExteriorRobin omega a v 0 = -(v + omega * a) := by
  rw [harmonicModeExteriorRobin, harmonicModeVelocity_zero,
    harmonicModePosition_zero]
  ring

/-- Exact two-circle Robin identity with NO division by sinh. This
is valid for every positive frequency; it is the key new way to
replace the missing outer normal estimate with two boundary VALUES. -/
theorem harmonicModeExteriorRobin_mul_sinh
    (omega a v s : ℝ) (homega : omega ≠ 0) :
    Real.sinh (omega * s) * harmonicModeExteriorRobin omega a v 0 =
      omega * (Real.exp (-(omega * s)) * a -
        harmonicModePosition omega a v s) := by
  rw [harmonicModeExteriorRobin_zero]
  unfold harmonicModePosition
  rw [← Real.cosh_sub_sinh]
  field_simp [homega]
  ring

/-- The exact TWO-BASIC-VALUES formula for a harmonic mode. No
second boundary derivative is present on the right. -/
theorem harmonicModeExteriorRobin_twoCircle
    (omega a v s : ℝ) (homega : 0 < omega) (hs : 0 < s) :
    harmonicModeExteriorRobin omega a v 0 =
      (omega / Real.sinh (omega * s)) *
        (Real.exp (-(omega * s)) * a -
          harmonicModePosition omega a v s) := by
  have hS : 0 < Real.sinh (omega * s) :=
    Real.sinh_pos_iff.mpr (mul_pos homega hs)
  have hId := harmonicModeExteriorRobin_mul_sinh
    omega a v s (ne_of_gt homega)
  calc
    harmonicModeExteriorRobin omega a v 0 =
        (omega * (Real.exp (-(omega * s)) * a -
          harmonicModePosition omega a v s)) / Real.sinh (omega * s) := by
      apply (eq_div_iff (ne_of_gt hS)).mpr
      calc
        harmonicModeExteriorRobin omega a v 0 * Real.sinh (omega * s) =
          Real.sinh (omega * s) * harmonicModeExteriorRobin omega a v 0 := mul_comm _ _
        _ = omega * (Real.exp (-(omega * s)) * a -
          harmonicModePosition omega a v s) := hId
    _ = (omega / Real.sinh (omega * s)) *
        (Real.exp (-(omega * s)) * a -
          harmonicModePosition omega a v s) := by ring

/-- UNIFORM width^{-1} Robin bound on the concrete harmonic ODE,
independent of both the frequency omega>0 and initial derivative v.
This is the sharp structure needed for the geometric L² argument. -/
theorem harmonicModeExteriorRobin_abs_le_twoValues
    (omega a v s : ℝ) (homega : 0 < omega) (hs : 0 < s) :
    |harmonicModeExteriorRobin omega a v 0| ≤
      (|a| + |harmonicModePosition omega a v s|) / s := by
  let q := harmonicModeExteriorRobin omega a v 0
  let us := harmonicModePosition omega a v s
  have hx : 0 < omega * s := mul_pos homega hs
  have hSinh : 0 < Real.sinh (omega * s) := Real.sinh_pos_iff.mpr hx
  have hSinhLe : omega * s ≤ Real.sinh (omega * s) :=
    Real.self_le_sinh_iff.mpr hx.le
  have hExp : Real.exp (-(omega * s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.le)
  have hMul : |Real.exp (-(omega * s)) * a| ≤ |a| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hExp (abs_nonneg a))
  have hTri : |Real.exp (-(omega * s)) * a - us| ≤ |a| + |us| := by
    calc
      _ ≤ |Real.exp (-(omega * s)) * a| + |us| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          (abs_add_le (Real.exp (-(omega * s)) * a) (-us))
      _ ≤ |a| + |us| := add_le_add_right hMul _
  have hId : Real.sinh (omega * s) * q =
      omega * (Real.exp (-(omega * s)) * a - us) :=
    harmonicModeExteriorRobin_mul_sinh omega a v s (ne_of_gt homega)
  have hAbsEq : Real.sinh (omega * s) * |q| =
      omega * |Real.exp (-(omega * s)) * a - us| := by
    have h := congrArg abs hId
    simpa only [abs_mul, abs_of_pos hSinh, abs_of_pos homega] using h
  have hNumerator : Real.sinh (omega * s) * |q| ≤
      omega * (|a| + |us|) := by
    calc
      _ = omega * |Real.exp (-(omega * s)) * a - us| := hAbsEq
      _ ≤ omega * (|a| + |us|) := mul_le_mul_of_nonneg_left hTri homega.le
  have hCoef : omega / Real.sinh (omega * s) ≤ 1 / s :=
    (div_le_div_iff₀ hSinh hs).mpr (by simpa only [one_mul] using hSinhLe)
  have hBound : |q| ≤ (omega * (|a| + |us|)) / Real.sinh (omega * s) := by
    apply (le_div_iff₀ hSinh).mpr
    calc
      |q| * Real.sinh (omega * s) =
          Real.sinh (omega * s) * |q| := mul_comm _ _
      _ ≤ omega * (|a| + |us|) := hNumerator
  calc
    |q| ≤ (omega * (|a| + |us|)) / Real.sinh (omega * s) := hBound
    _ = (omega / Real.sinh (omega * s)) * (|a| + |us|) := by ring
    _ ≤ (1 / s) * (|a| + |us|) :=
      mul_le_mul_of_nonneg_right hCoef (add_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = (|a| + |us|) / s := by ring

end ArithCoh.Archimedean.WentworthHarmonic
end
