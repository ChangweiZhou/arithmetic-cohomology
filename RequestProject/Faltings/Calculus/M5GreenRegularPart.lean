import RequestProject.Faltings.Calculus.M5ActualChartScaleCocycle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Faltings 1984, Theorem 1(iii): regular part of the actual Green kernel

The existing M5 spectral package proves symmetry and zero-mean identities,
but does not prove the unit logarithmic pole near P. The previously accepted
diagonal-chart results instead required the first-order coefficient as input.

This file proves the necessary analytic bridge:

  g(P,w) + log |w-z| -> r_z     (in a punctured coordinate disk)
       ==> exp(-g(P,w)) / |w-z| -> exp(-r_z) > 0.

Here g is the EXISTING M5 off-diagonal Green kernel, not an invented kernel;
the diagonal-zero extension is used only to state a total real function and
agrees with g at all sufficiently near distinct points in an actual chart.
We then transport this PRODUCED coefficient through the actual chart
derivatives using the already-checked three-chart infrastructure.

The logarithmic regular-part limit remains an independently required PDE
theorem (not a structure field silently equated with the conclusion).
Neither a metric on the actual fibre O(P)|_P nor a determinant-line isometry
has been constructed. The zero-kernel copy below also documents why the
original M5ArakelovGreenData interface alone cannot imply such a result:
its named fields permit an off-diagonal kernel identically zero, and
therefore the multiplicative factor identically ONE off the diagonal.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology

namespace ArithCoh.Faltings.Calculus

open ArithCoh.Archimedean

/-- Exponentiating a unit logarithmic pole produces a FIRST-ORDER zero.
The input is continuity of the *regular part* of g+log|w-z|, not the
leading-coefficient limit itself. -/
theorem greenExpLeading_of_logRegularPart
    (g : ℂ → ℝ) (z : ℂ) (r : ℝ)
    (hRegular : Tendsto (fun w => g w + Real.log ‖w - z‖)
      (𝓝[≠] z) (nhds r)) :
    Tendsto (fun w => Real.exp (-g w) / ‖w - z‖)
      (𝓝[≠] z) (nhds (Real.exp (-r))) := by
  have hCont : Continuous (fun t : ℝ => Real.exp (-t)) :=
    Real.continuous_exp.comp continuous_neg
  have hExp :
      Tendsto (fun w => Real.exp (-(g w + Real.log ‖w - z‖)))
        (𝓝[≠] z) (nhds (Real.exp (-r))) :=
    (hCont.tendsto r).comp hRegular
  have hEq :
      (fun w => Real.exp (-(g w + Real.log ‖w - z‖))) =ᶠ[𝓝[≠] z]
        (fun w => Real.exp (-g w) / ‖w - z‖) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hne : w ≠ z := by simpa using hw
    have hp : (0 : ℝ) < ‖w - z‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    calc
      Real.exp (-(g w + Real.log ‖w - z‖)) =
          Real.exp (-g w - Real.log ‖w - z‖) := by congr 1; ring
      _ = Real.exp (-g w) / Real.exp (Real.log ‖w - z‖) := by
        rw [Real.exp_sub]
      _ = Real.exp (-g w) / ‖w - z‖ := by rw [Real.exp_log hp]
  exact hExp.congr' hEq

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (sigma : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (L : C.X.Modules)

local instance m5RegularPartPointTopology :
    TopologicalSpace (ComplexRationalPoint C sigma) :=
  complexRationalPointTopology C sigma

/-- The explicit regular part of the PRE-EXISTING M5 Green kernel
at a point P, written in one of the original actual curve charts.
The diagonal-zero extension is immaterial on the punctured disk. -/
def m5GreenChartRegularPart
    (G : M5ArakelovGreenData C sigma hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C sigma L) (z w : ℂ) : ℝ :=
  m5GreenExtend C sigma G.green
    ((complexFibreLineFrameChart C sigma hSmooth L i).symm z)
    ((complexFibreLineFrameChart C sigma hSmooth L i).symm w) +
    Real.log ‖w - z‖

/-- A limit for the regular part of the ACTUAL M5 kernel implies a
finite, strictly positive first-order Green coefficient in the SAME
original complex-curve coordinate. This discharges the previous
leading-coefficient hypothesis, conditional only on logarithmic
regularity. -/
theorem m5GreenLeadingCoefficient_of_regularPart
    (G : M5ArakelovGreenData C sigma hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C sigma L)
    {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart C sigma hSmooth L i).target)
    (r : ℝ)
    (hRegular : Tendsto
      (m5GreenChartRegularPart C sigma hSmooth L G i z)
      (𝓝[≠] z) (nhds r)) :
    Tendsto
      (fun w => m5OffDiagonalGreenFactor C sigma hSmooth L G
        ((complexFibreLineFrameChart C sigma hSmooth L i).symm z)
        ((complexFibreLineFrameChart C sigma hSmooth L i).symm w) /
        ‖w - z‖)
      (𝓝[≠] z) (nhds (Real.exp (-r))) := by
  let phi := complexFibreLineFrameChart C sigma hSmooth L i
  let g : ℂ → ℝ := fun w =>
    m5GreenExtend C sigma G.green (phi.symm z) (phi.symm w)
  have hBase :
      Tendsto (fun w => Real.exp (-g w) / ‖w - z‖)
        (𝓝[≠] z) (nhds (Real.exp (-r))) :=
    greenExpLeading_of_logRegularPart g z r
      (by simpa only [m5GreenChartRegularPart, g, phi] using hRegular)
  have hEq :
      (fun w => Real.exp (-g w) / ‖w - z‖) =ᶠ[𝓝[≠] z]
        (fun w => m5OffDiagonalGreenFactor C sigma hSmooth L G
          (phi.symm z) (phi.symm w) / ‖w - z‖) := by
    filter_upwards [nhdsWithin_le_nhds (phi.open_target.mem_nhds hz),
      self_mem_nhdsWithin] with w hw hwne
    have hwz : w ≠ z := by simpa using hwne
    have hpq : phi.symm z ≠ phi.symm w := by
      intro h
      have he := congrArg (fun p => phi p) h
      rw [phi.right_inv hz, phi.right_inv hw] at he
      exact hwz he.symm
    simp [g, m5GreenExtend, m5OffDiagonalGreenFactor, hpq]
  have hFinal := hBase.congr' hEq
  simpa only [phi] using hFinal

/-- The logarithmic regular part in ONE original chart gives the leading
coefficient in ANOTHER original chart with exactly the derivative norm
required by Faltings's residue normalization. The coordinate transition,
its derivative and its nonvanishing are already independently proved. -/
theorem m5GreenLeadingCoefficient_actualChart_of_regularPart
    (G : M5ArakelovGreenData C sigma hSmooth L)
    (i j : ComplexFibreLineFrameChartIndex C sigma L)
    {z : ℂ}
    (hij : z ∈ (m5ActualCurveTransition C sigma hSmooth L i j).source)
    (r : ℝ)
    (hRegular : Tendsto
      (m5GreenChartRegularPart C sigma hSmooth L G i z)
      (𝓝[≠] z) (nhds r)) :
    Tendsto
      (fun w => m5OffDiagonalGreenFactor C sigma hSmooth L G
        ((complexFibreLineFrameChart C sigma hSmooth L i).symm z)
        ((complexFibreLineFrameChart C sigma hSmooth L i).symm w) /
          ‖m5ActualCurveTransition C sigma hSmooth L i j w -
            m5ActualCurveTransition C sigma hSmooth L i j z‖)
      (𝓝[≠] z)
      (nhds (Real.exp
        (-r - Real.log
          (m5ActualTransitionModulus C sigma hSmooth L i j z)))) := by
  have hz : z ∈ (complexFibreLineFrameChart C sigma hSmooth L i).target := hij.1
  have hLeading :=
    m5GreenLeadingCoefficient_of_regularPart
      C sigma hSmooth L G i hz r hRegular
  simpa only [m5ActualTransitionModulus] using
    (m5GreenLeadingCoefficient_actualChartTransition
      C sigma hSmooth L G i j hij (-r) hLeading)

/-- Countermodel to an INVALID inference from the old M5 data fields:
any admissible measure and metric can be packaged with the ZERO kernel.
Symmetry and mean-zero are retained, but the kernel has no logarithmic
pole. This is not a claim that the zero kernel solves the original PDE. -/
def m5ZeroKernelCopy (G : M5ArakelovGreenData C sigma hSmooth L) :
    M5ArakelovGreenData C sigma hSmooth L where
  vol := G.vol
  volFinite := G.volFinite
  vol_mass_one := G.vol_mass_one
  green := fun _ => 0
  green_symm := by intros; rfl
  green_mean_zero := by
    intro P
    simp [m5GreenExtend]
  metric := G.metric

/-- The countermodel's multiplicative factor is ONE at every pair
of distinct actual complex points, so an alleged simple diagonal zero
cannot be a consequence of the M5 interface alone. -/
theorem m5ZeroKernelCopy_offDiagonal
    (G : M5ArakelovGreenData C sigma hSmooth L)
    (P Q : ComplexRationalPoint C sigma) (hPQ : P ≠ Q) :
    m5OffDiagonalGreenFactor C sigma hSmooth L
      (m5ZeroKernelCopy C sigma hSmooth L G) P Q = 1 := by
  simp [m5OffDiagonalGreenFactor, m5ZeroKernelCopy, hPQ]

end ArithCoh.Faltings.Calculus
