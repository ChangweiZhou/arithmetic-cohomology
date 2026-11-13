import RequestProject.Faltings.Calculus.M5ActualChartDiagonalGreen
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
Faltings 1984, Theorem 1(iii): Jorgenson--Kramer residual normalization.

Conditional residual-normalization bridge; the legacy Draft module path
is retained for import compatibility. GreenConventionAudit checks this
source together with the shared M5 convention adapter. The leading Green
limit remains an explicit prerequisite; no Green PDE milestone is claimed.

The normalized multiplicative Green coefficient in a local coordinate has a
first-order zero. The canonical cotangent residual norm is its inverse square.
The following draft targets the limit, its realization by the ORIGINAL M5
Green kernel on distinct geometric complex points, and covariance under
ACTUAL complex-fibre chart changes.

This is the Green-to-residual-norm bridge only. Proving the original Green
singularity and realizing the residual norm on the actual omega sheaf / the
insertion quotient are further, independent obligations. No determinant-line
isometry is assumed.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped Topology

namespace ArithCoh.Faltings.Calculus

/-- Conditional: reciprocal Green-distance ratio tends to the residual squared norm.
The Green leading limit is an explicit unproved prerequisite. -/
theorem jkResidualSquaredNorm_of_greenLeading
    {X : Type*} (l : Filter X) (green distance : X → ℝ) (rho : ℝ)
    (hLeading : Tendsto (fun x => green x / distance x) l
      (nhds (Real.exp rho))) :
    Tendsto (fun x => (distance x / green x) ^ 2) l
      (nhds (Real.exp (-2 * rho))) := by
  have hInv := hLeading.inv₀ (ne_of_gt (Real.exp_pos rho))
  have hPow := hInv.pow 2
  have hLimit : ((Real.exp rho)⁻¹) ^ 2 = Real.exp (-2 * rho) := by
    rw [← Real.exp_neg, pow_two, ← Real.exp_add]
    congr 1
    ring
  have hExpr :
      (fun x => ((green x / distance x)⁻¹) ^ 2) =ᶠ[l]
        (fun x => (distance x / green x) ^ 2) := by
    filter_upwards [] with x
    rw [inv_div]
  simpa only [hLimit] using hPow.congr' hExpr

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (sigma : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (L : C.X.Modules)

/-- Conditional: for distinct geometric points, the reciprocal squared Green factor
agrees with the exponent in the Jorgenson--Kramer residual expression.
This does not identify the actual PDE Green kernel. -/
theorem jkResidualSquaredNorm_m5_offDiagonal
    (G : M5ArakelovGreenData C sigma hSmooth L)
    (P Q : ComplexRationalPoint C sigma) (hPQ : P ≠ Q) (d : ℝ) :
    (d / m5OffDiagonalGreenFactor C sigma hSmooth L G P Q) ^ 2 =
      Real.exp (2 * G.green ⟨(P, Q), hPQ⟩) * d ^ 2 := by
  rw [m5OffDiagonalGreenFactor_eq_shared]
  simpa only [m5JKGreenLog,m5GreenExtend,dif_pos hPQ] using
    m5GreenConvention_residual C sigma hSmooth L G P Q hPQ d

local instance jkResidualPointTopology :
    TopologicalSpace (ComplexRationalPoint C sigma) :=
  complexRationalPointTopology C sigma

/-- Conditional: the residual squared norm changes by the square of the modulus
of the derivative of an ACTUAL complex-fibre coordinate transition.
The source Green leading-limit hypothesis is still necessary. -/
theorem jkResidualSquaredNorm_actualChartTransition
    (G : M5ArakelovGreenData C sigma hSmooth L)
    (i j : ComplexFibreLineFrameChartIndex C sigma L) {z : ℂ}
    (hz : z ∈ (m5ActualCurveTransition C sigma hSmooth L i j).source)
    (rho : ℝ)
    (hLeading : Tendsto
      (fun w => m5OffDiagonalGreenFactor C sigma hSmooth L G
        ((complexFibreLineFrameChart C sigma hSmooth L i).symm z)
        ((complexFibreLineFrameChart C sigma hSmooth L i).symm w) /
        ‖w - z‖)
      (𝓝[≠] z) (nhds (Real.exp rho))) :
    Tendsto
      (fun w =>
        (‖m5ActualCurveTransition C sigma hSmooth L i j w -
            m5ActualCurveTransition C sigma hSmooth L i j z‖ /
          m5OffDiagonalGreenFactor C sigma hSmooth L G
            ((complexFibreLineFrameChart C sigma hSmooth L i).symm z)
            ((complexFibreLineFrameChart C sigma hSmooth L i).symm w)) ^ 2)
      (𝓝[≠] z)
      (nhds (‖deriv (m5ActualCurveTransition C sigma hSmooth L i j) z‖ ^ 2 *
        Real.exp (-2 * rho))) := by
  let a := deriv (m5ActualCurveTransition C sigma hSmooth L i j) z
  have ha : 0 < ‖a‖ :=
    norm_pos_iff.mpr
      (complexFibreFrameTransition_deriv_ne_zero C sigma hSmooth L i j hz)
  have hTarget :=
    m5GreenLeadingCoefficient_actualChartTransition C sigma hSmooth L
      G i j hz rho hLeading
  have hResidual := jkResidualSquaredNorm_of_greenLeading (𝓝[≠] z)
    (fun w => m5OffDiagonalGreenFactor C sigma hSmooth L G
      ((complexFibreLineFrameChart C sigma hSmooth L i).symm z)
      ((complexFibreLineFrameChart C sigma hSmooth L i).symm w))
    (fun w => ‖m5ActualCurveTransition C sigma hSmooth L i j w -
      m5ActualCurveTransition C sigma hSmooth L i j z‖)
    (rho - Real.log ‖a‖) hTarget
  have hValue :
      Real.exp (-2 * (rho - Real.log ‖a‖)) =
        ‖a‖ ^ 2 * Real.exp (-2 * rho) := by
    calc
      _ = Real.exp ((Real.log ‖a‖ + Real.log ‖a‖) + (-2 * rho)) := by
        congr 1
        ring
      _ = (Real.exp (Real.log ‖a‖) * Real.exp (Real.log ‖a‖)) *
          Real.exp (-2 * rho) := by rw [Real.exp_add, Real.exp_add]
      _ = ‖a‖ ^ 2 * Real.exp (-2 * rho) := by
        rw [Real.exp_log ha]
        ring
  simpa only [a, hValue] using hResidual

end ArithCoh.Faltings.Calculus
