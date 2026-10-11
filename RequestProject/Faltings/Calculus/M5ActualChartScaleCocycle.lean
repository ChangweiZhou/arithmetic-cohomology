import RequestProject.Faltings.Calculus.M5ActualChartDiagonalGreen
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Faltings 1984, Theorem 1(iii): three-chart Green-frame coherence

The original complex-fibre frame charts and their derivative cocycle are
already constructed in `ComplexFibreFrameCoordinateDerivatives`. This file
uses those EXACT derivatives, not an abstract field of transition factors.

The modulus |(chart_i -> chart_j)'(z)| is positive whenever the actual
chart transition is defined. On a three-chart overlap, it satisfies the
literal multiplicative chain rule. Taking real logarithms yields an
additive 1-cocycle. Consequently, transporting the tangent-fibre Green
log-normalization rho from i to j and j to k produces the same value as
transporting directly from i to k.

This is an actual coordinate-descent compatibility theorem, conditional
on a starting coefficient rho. It does NOT construct rho from the
Green singularity, a metric on omega or a geometric determinant-line
isometry. Those remain the analytic and geometric proof gates of
Faltings 1984 Theorem 1 (printed pp. 392--396).
-/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology

namespace ArithCoh.Faltings.Calculus

open ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (sigma : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (L : C.X.Modules)

local instance actualChartCocyclePointTopology :
    TopologicalSpace (ComplexRationalPoint C sigma) :=
  complexRationalPointTopology C sigma

/-- The norm of the derivative of the ALREADY CONSTRUCTED transition
between original complex-fibre charts. -/
def m5ActualTransitionModulus
    (i j : ComplexFibreLineFrameChartIndex C sigma L) (z : ℂ) : ℝ :=
  ‖deriv (m5ActualCurveTransition C sigma hSmooth L i j) z‖

/-- Nonvanishing of the original chart derivative proves positivity of the
literal modulus; we do not postulate a positive transition factor. -/
theorem m5ActualTransitionModulus_pos
    (i j : ComplexFibreLineFrameChartIndex C sigma L) {z : ℂ}
    (hij : z ∈ (m5ActualCurveTransition C sigma hSmooth L i j).source) :
    0 < m5ActualTransitionModulus C sigma hSmooth L i j z := by
  exact norm_pos_iff.mpr
    (complexFibreFrameTransition_deriv_ne_zero C sigma hSmooth L i j hij)

/-- The complete multiplicative law on a genuine three-chart overlap,
derived from the original independently proved derivative chain rule. -/
theorem m5ActualTransitionModulus_cocycle
    (i j k : ComplexFibreLineFrameChartIndex C sigma L) {z : ℂ}
    (hij : z ∈ (m5ActualCurveTransition C sigma hSmooth L i j).source)
    (hik : z ∈ (m5ActualCurveTransition C sigma hSmooth L i k).source) :
    m5ActualTransitionModulus C sigma hSmooth L i k z =
      m5ActualTransitionModulus C sigma hSmooth L j k
        (m5ActualCurveTransition C sigma hSmooth L i j z) *
      m5ActualTransitionModulus C sigma hSmooth L i j z := by
  have h := congrArg (fun a : ℂ => ‖a‖)
    (complexFibreFrameTransition_deriv_cocycle
      C sigma hSmooth L i j k hij hik)
  simpa only [m5ActualTransitionModulus, m5ActualCurveTransition, norm_mul] using h

/-- On a genuine overlap, the reversed coordinate change has reciprocal
derivative modulus, by the existing original inverse-chart identity. -/
theorem m5ActualTransitionModulus_inverse_product
    (i j : ComplexFibreLineFrameChartIndex C sigma L) {z : ℂ}
    (hij : z ∈ (m5ActualCurveTransition C sigma hSmooth L i j).source) :
    m5ActualTransitionModulus C sigma hSmooth L j i
      (m5ActualCurveTransition C sigma hSmooth L i j z) *
      m5ActualTransitionModulus C sigma hSmooth L i j z = 1 := by
  have h := congrArg (fun a : ℂ => ‖a‖)
    (complexFibreFrameTransition_deriv_inverse_product
      C sigma hSmooth L i j hij)
  simpa only [m5ActualTransitionModulus, m5ActualCurveTransition,
    norm_mul, norm_one] using h

/-- The actual chart derivative also supplies the ADDITIVE logarithmic
cocycle needed for the frame law of the Green residue coefficient. -/
theorem m5ActualTransitionLogCocycle
    (i j k : ComplexFibreLineFrameChartIndex C sigma L) {z : ℂ}
    (hij : z ∈ (m5ActualCurveTransition C sigma hSmooth L i j).source)
    (hik : z ∈ (m5ActualCurveTransition C sigma hSmooth L i k).source) :
    Real.log (m5ActualTransitionModulus C sigma hSmooth L i k z) =
      Real.log (m5ActualTransitionModulus C sigma hSmooth L j k
        (m5ActualCurveTransition C sigma hSmooth L i j z)) +
      Real.log (m5ActualTransitionModulus C sigma hSmooth L i j z) := by
  have ha : m5ActualTransitionModulus C sigma hSmooth L i j z ≠ 0 :=
    ne_of_gt (m5ActualTransitionModulus_pos C sigma hSmooth L i j hij)
  have hc : m5ActualTransitionModulus C sigma hSmooth L i k z ≠ 0 :=
    ne_of_gt (m5ActualTransitionModulus_pos C sigma hSmooth L i k hik)
  have hchain := m5ActualTransitionModulus_cocycle
    C sigma hSmooth L i j k hij hik
  have hb : m5ActualTransitionModulus C sigma hSmooth L j k
      (m5ActualCurveTransition C sigma hSmooth L i j z) ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at hchain
    exact hc hchain
  rw [m5ActualTransitionModulus_cocycle C sigma hSmooth L i j k hij hik]
  exact Real.log_mul hb ha

/-- The candidate logarithmic tangent-frame coefficient in chart j
transported from a coefficient rho in chart i. Its use does not
assert that rho is already an intrinsic Arakelov metric. -/
def m5ActualGreenFrameTransport
    (i j : ComplexFibreLineFrameChartIndex C sigma L) (z : ℂ) (rho : ℝ) : ℝ :=
  rho - Real.log (m5ActualTransitionModulus C sigma hSmooth L i j z)

/-- Three-chart PATH INDEPENDENCE of the actual local Green
frame-transport rule, without an assumed cocycle field. -/
theorem m5ActualGreenFrameTransport_cocycle
    (i j k : ComplexFibreLineFrameChartIndex C sigma L) {z : ℂ}
    (hij : z ∈ (m5ActualCurveTransition C sigma hSmooth L i j).source)
    (hik : z ∈ (m5ActualCurveTransition C sigma hSmooth L i k).source)
    (rho : ℝ) :
    m5ActualGreenFrameTransport C sigma hSmooth L j k
      (m5ActualCurveTransition C sigma hSmooth L i j z)
      (m5ActualGreenFrameTransport C sigma hSmooth L i j z rho) =
    m5ActualGreenFrameTransport C sigma hSmooth L i k z rho := by
  unfold m5ActualGreenFrameTransport
  rw [m5ActualTransitionLogCocycle C sigma hSmooth L i j k hij hik]
  ring

end ArithCoh.Faltings.Calculus
