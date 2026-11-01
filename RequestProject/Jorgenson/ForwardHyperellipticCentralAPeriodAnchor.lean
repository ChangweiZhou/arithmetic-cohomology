module

public import RequestProject.Jorgenson.ForwardHyperellipticAPeriods
public import RequestProject.Jorgenson.ForwardEllipticNormalizationInfinityChart
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Actual hyperelliptic vanishing-cut A-period at the central fibre

The independently constructed branch-cut A-integrand for
  C_t : y²=(x²-t)(1-x²)(4-x²)
is the literal substituted expression

  W(t,theta) =
     1/sqrt((1-t*sin²(theta))*(4-t*sin²(theta))).

At t=0 it is identically 1/2. Its analytic continuation through
the central parameter therefore has the EXACT A-period value i*pi
in the selected branch orientation. Together with the true node
normalization preimages v=±2, this fixes the normalized residue
coefficient +1/(2*pi*i) and its negative.

This does NOT prove continuity as t->0, a B-period logarithmic
asymptotic, global cycle marking, or the proper smooth compact
family. In particular it must not be used as a substitute for
transport of the actual symplectic A/B basis to the compact fibre.

Source-level Lean candidate, not compiled by request.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardHyperelliptic

/-- Direct evaluation of the ORIGINAL vanishing-cut integrand at
the limiting parameter, with no placeholder period constant. -/
theorem centralCycleThetaWeight_at_zero (theta : ℝ) :
    centralCycleThetaWeight 0 theta = 1 / 2 := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  norm_num [centralCycleThetaWeight, ellipticQuarticReal, h4]

/-- Exact half-period magnitude on the central fibre as a literal
interval integral of a constant function. -/
theorem centralCycleMagnitude_at_zero :
    centralCycleMagnitude 0 = Real.pi := by
  unfold centralCycleMagnitude
  simp_rw [centralCycleThetaWeight_at_zero]
  simp only [intervalIntegral.integral_const]
  rw [smul_eq_mul]
  ring

/-- In the true chosen branch orientation of the existing A-integral
producer, the limiting vanishing period is i*pi exactly. -/
theorem centralA0_at_zero :
    centralA0 0 = (Real.pi : ℂ) * Complex.I := by
  simp [centralA0, centralCycleMagnitude_at_zero, mul_comm]

/-- The normalized third-kind residue at the positive node preimage
is exactly 1/(2*pi*i). This uses the computed vanishing period
and the ACTUAL node residue +1/2; no Fay constant is assumed. -/
theorem normalizedCentralThirdKind_plus_residue :
    1 / (2 * centralA0 0) =
      (1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I) := by
  rw [centralA0_at_zero]
  ring

/-- The other node preimage has the opposite residue; their sum
is zero as required for an honest differential of the third kind. -/
theorem normalizedCentralThirdKind_minus_residue :
    -(1 / (2 * centralA0 0)) =
      -(1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I) := by
  rw [normalizedCentralThirdKind_plus_residue, neg_div]

theorem normalizedCentralThirdKind_residues_sum_zero :
    (1 / (2 * centralA0 0) : ℂ) +
      (-(1 / (2 * centralA0 0))) = 0 := by
  ring

end ArithCoh.Jorgenson.ForwardHyperelliptic
