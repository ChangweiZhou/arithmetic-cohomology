import RequestProject.Faltings.Calculus.GreenDiagonalAsymptotic
import RequestProject.Archimedean.ComplexFibreFrameCoordinateDerivatives
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-!
# Faltings 1984: Green diagonal coefficient under ACTUAL curve chart changes

The previous formalization produced only a finite numerical insertion
factor, with diagonal residue log coefficient rho supplied separately.

This module goes beyond an abstract 'chart unit': the transition map
between the actual `ComplexFibreLineFrameChart` charts has an
independently proven complex derivative, nonzero by the inverse
transition theorem. Using Mathlib's slope limit for that derivative,
we prove the exact change of the Green leading coefficient at a
complex rational point.

The unique analytic input is the existence of ONE finite positive
leading Green coefficient in the starting chart, namely
 G(P,Q)/|z(Q)-z(P)| -> exp(rho_z).
The target-chart limit and its normalization are then THEOREMS, not
additional assumptions. The original M5ArakelovGreenData has not
yet been proved to have the required logarithmic singularity, and
no geometric determinant-line isometry is claimed.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped Topology

namespace ArithCoh.Faltings.Calculus

/-- If f is differentiable at z with nonzero complex derivative, its
first-order coordinate ratio tends to that derivative. We use the
literal punctured-neighborhood limit, not a chosen chart-unit field. -/
theorem coordinateSlope_tendsto_of_hasDerivAt
    (f : ℂ → ℂ) (z a : ℂ) (hf : HasDerivAt f a z) :
    Tendsto (fun w => (f w - f z) / (w - z)) (𝓝[≠] z) (nhds a) := by
  simpa only [slope_fun_def_field] using hf.tendsto_slope

/-- The MODULUS of the same quotient tends to |f'(z)|.
No assumptions concerning Green metrics enter this derivative theorem. -/
theorem coordinateModulusSlope_tendsto
    (f : ℂ → ℂ) (z a : ℂ) (hf : HasDerivAt f a z) :
    Tendsto (fun w => ‖f w - f z‖ / ‖w - z‖)
      (𝓝[≠] z) (nhds ‖a‖) := by
  have h := (coordinateSlope_tendsto_of_hasDerivAt f z a hf).norm
  simpa only [norm_div] using h

/-- A SINGLE source-chart Green leading limit determines its
target-chart leading limit under any noncritical holomorphic
coordinate change. No separate transition scale is postulated.

The denominators here are the actual coordinate distances,
|w-z| and |f(w)-f(z)|; no evaluation of log G(P,P) occurs. -/
theorem greenDiagonalCoefficient_hasDerivAt_change
    (f : ℂ → ℂ) (z a : ℂ) (hf : HasDerivAt f a z) (ha : a ≠ 0)
    (green : ℂ → ℝ) (rho : ℝ)
    (hLeading : Tendsto
      (fun w => green w / ‖w - z‖) (𝓝[≠] z) (nhds (Real.exp rho))) :
    Tendsto (fun w => green w / ‖f w - f z‖) (𝓝[≠] z)
      (nhds (Real.exp (rho - Real.log ‖a‖))) := by
  have hu := coordinateModulusSlope_tendsto f z a hf
  have h0 := greenDiagonalLog_tendsto_change (𝓝[≠] z)
    green (fun w => ‖w - z‖) (fun w => ‖f w - f z‖ / ‖w - z‖)
    rho ‖a‖ (norm_pos_iff.mpr ha) hLeading hu
  have heq :
      (fun w => green w /
        (‖w - z‖ * (‖f w - f z‖ / ‖w - z‖))) =ᶠ[𝓝[≠] z]
        (fun w => green w / ‖f w - f z‖) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hne : w ≠ z := by simpa using hw
    have hn : ‖w - z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
    have hprod :
        ‖w - z‖ * (‖f w - f z‖ / ‖w - z‖) = ‖f w - f z‖ := by
      field_simp [hn]
    rw [hprod]
  exact h0.congr' heq

end ArithCoh.Faltings.Calculus

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology

namespace ArithCoh.Faltings.Calculus

open ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (sigma : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (L : C.X.Modules)

local instance m5GreenChartPointTopology :
    TopologicalSpace (ComplexRationalPoint C sigma) :=
  complexRationalPointTopology C sigma

/-- The ACTUAL analytic transition between frame-subordinate charts.
We introduce no alternative coordinate map. -/
abbrev m5ActualCurveTransition
    (i j : ComplexFibreLineFrameChartIndex C sigma L) : ℂ → ℂ :=
  (complexFibreLineFrameChart C sigma hSmooth L i).symm.trans
    (complexFibreLineFrameChart C sigma hSmooth L j)

/-- Under one genuinely constructed noncritical curve chart transition,
the Green coefficient on the target chart is forced to be the coefficient
on the source chart divided by |f'(z)|.

The starting Green-leading-coefficient existence is explicit input.
The target coefficient is produced, and nonzero f'(z) is independently
proved in ComplexFibreFrameCoordinateDerivatives. -/
theorem m5GreenLeadingCoefficient_actualChartTransition
    (G : M5ArakelovGreenData C sigma hSmooth L)
    (i j : ComplexFibreLineFrameChartIndex C sigma L)
    {z : ℂ}
    (hz : z ∈ (m5ActualCurveTransition C sigma hSmooth L i j).source)
    (rho : ℝ)
    (hLeading : Tendsto
      (fun w => m5OffDiagonalGreenFactor C sigma hSmooth L G
        ((complexFibreLineFrameChart C sigma hSmooth L i).symm z)
        ((complexFibreLineFrameChart C sigma hSmooth L i).symm w) /
        ‖w - z‖)
      (𝓝[≠] z) (nhds (Real.exp rho))) :
    Tendsto
      (fun w => m5OffDiagonalGreenFactor C sigma hSmooth L G
        ((complexFibreLineFrameChart C sigma hSmooth L i).symm z)
        ((complexFibreLineFrameChart C sigma hSmooth L i).symm w) /
          ‖m5ActualCurveTransition C sigma hSmooth L i j w -
            m5ActualCurveTransition C sigma hSmooth L i j z‖)
      (𝓝[≠] z)
      (nhds (Real.exp
        (rho - Real.log ‖deriv (m5ActualCurveTransition C sigma hSmooth L i j) z‖))) := by
  exact greenDiagonalCoefficient_hasDerivAt_change
    (m5ActualCurveTransition C sigma hSmooth L i j) z
    (deriv (m5ActualCurveTransition C sigma hSmooth L i j) z)
    (complexFibreFrameTransition_hasDerivAt C sigma hSmooth L i j hz)
    (complexFibreFrameTransition_deriv_ne_zero C sigma hSmooth L i j hz)
    (fun w => m5OffDiagonalGreenFactor C sigma hSmooth L G
      ((complexFibreLineFrameChart C sigma hSmooth L i).symm z)
      ((complexFibreLineFrameChart C sigma hSmooth L i).symm w))
    rho hLeading

end ArithCoh.Faltings.Calculus
