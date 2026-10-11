import RequestProject.Archimedean.ChartCauchyFundamentalIdentity
import Mathlib.Tactic

/-!
# Faltings 1984: unit charge of the local Cauchy pole

This is a small, independent ANALYTIC proof gate. The existing
`complexInv_mul_localDbar_integral` was derived from the actual
rectangle/square-annulus Cauchy calculation, with no fake pole current.
We express it as the distributional charge of the literal field c/z
and prove that its coefficient is forced by ONE nonzero test at the pole.

In the fixed Wirtinger convention dbar = 1/2 (Dx+iDy),
  ∫ (c/z) * dbar φ dA = -π c φ(0).
In particular, c=2 gives -2π φ(0).

This is the fundamental solution for the FIRST-ORDER scalar operator
on a chart. It does not yet identify the logarithmic derivative of the
ACTUAL global scalar Green kernel with c/z, nor does it supply the
normalized scalar Laplacian, regular-part continuity or a geometric
determinant metric. Such an identification is a separate PDE theorem.
-/

set_option autoImplicit false
noncomputable section
open Complex MeasureTheory
open scoped Topology ContDiff

namespace ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean

/-- A literal Cauchy-pole flux functional, without assuming its value. -/
def chartCauchyPoleCharge (c : ℂ) (φ : ℂ → ℂ) : ℂ :=
  ∫ z : ℂ, c * (z⁻¹ * localDbar φ z)

/-- The actual integral calculation fixes the charge of c/z. -/
theorem chartCauchyPoleCharge_eq
    (c : ℂ) {φ : ℂ → ℂ}
    (hc : HasCompactSupport φ) (hφ : ContDiff ℝ 1 φ) :
    chartCauchyPoleCharge c φ = -(Real.pi : ℂ) * c * φ 0 := by
  unfold chartCauchyPoleCharge
  rw [integral_const_mul, complexInv_mul_localDbar_integral hc hφ]
  ring

/-- The normalization c=1 gives exactly the Dirac charge π. -/
theorem chartCauchyPoleCharge_unit
    {φ : ℂ → ℂ} (hc : HasCompactSupport φ) (hφ : ContDiff ℝ 1 φ) :
    chartCauchyPoleCharge 1 φ = -(Real.pi : ℂ) * φ 0 := by
  rw [chartCauchyPoleCharge_eq 1 hc hφ]
  ring

/-- The convention c=2 yields the precise coefficient 2π used in
a two-dimensional logarithmic Green fundamental solution after
the additional differentiation/gradient identification. -/
theorem chartCauchyPoleCharge_two
    {φ : ℂ → ℂ} (hc : HasCompactSupport φ) (hφ : ContDiff ℝ 1 φ) :
    chartCauchyPoleCharge 2 φ = -((2 * Real.pi : ℝ) : ℂ) * φ 0 := by
  rw [chartCauchyPoleCharge_eq 2 hc hφ]
  push_cast
  ring

/-- A normalized point charge on ONE test with nonzero value at the
pole uniquely determines the scalar coefficient of the actual field
c/z. This rules out arbitrary logarithmic-pole coefficients once
the genuine PDE is connected to the local current. -/
theorem chartCauchyPoleCharge_unique_of_test
    (c : ℂ) {φ : ℂ → ℂ}
    (hc : HasCompactSupport φ) (hφ : ContDiff ℝ 1 φ)
    (hzero : φ 0 ≠ 0)
    (hcharge : chartCauchyPoleCharge c φ = -(Real.pi : ℂ) * φ 0) :
    c = 1 := by
  rw [chartCauchyPoleCharge_eq c hc hφ] at hcharge
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hp : (Real.pi : ℂ) * φ 0 ≠ 0 := mul_ne_zero hpi hzero
  have hz : (c - 1) * ((Real.pi : ℂ) * φ 0) = 0 := by
    calc
      _ = - (-(Real.pi : ℂ) * c * φ 0 - (-(Real.pi : ℂ) * φ 0)) := by ring
      _ = 0 := by rw [hcharge]; ring
  rcases mul_eq_zero.mp hz with hc0 | hp0
  · exact sub_eq_zero.mp hc0
  · exact False.elim (hp hp0)

end ArithCoh.Faltings.Calculus
