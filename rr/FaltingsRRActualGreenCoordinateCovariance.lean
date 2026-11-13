import FaltingsRRActualGreenWeakUniqueness
import RequestProject.Archimedean.ComplexFibreMultiplicativeGreen
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Actual original Green coordinate covariance, consumed by the intrinsic
omegaAdj residue metric in arithmetic-surface Faltings-RR. No M5/spectral
Green model, target leading coefficient, or metric isometry is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Filter TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open scoped Topology
namespace ArithCoh.Faltings.RiemannRochConstruction

private theorem actualGreenCoefficient_change
    (f : ℂ → ℂ) (z a : ℂ) (hf : HasDerivAt f a z) (ha : a ≠ 0)
    (green : ℂ → ℝ) (rho : ℝ)
    (hLeading : Tendsto (fun w => green w / ‖w-z‖) (𝓝[≠] z) (𝓝 (Real.exp rho))) :
    Tendsto (fun w => green w / ‖f w-f z‖) (𝓝[≠] z)
      (𝓝 (Real.exp (rho-Real.log ‖a‖))) := by
  have hs : Tendsto (fun w => (f w-f z)/(w-z)) (𝓝[≠] z) (𝓝 a) := by
    simpa only [slope_fun_def_field] using hf.tendsto_slope
  have hn : Tendsto (fun w => ‖f w-f z‖/‖w-z‖) (𝓝[≠] z) (𝓝 ‖a‖) := by
    simpa only [norm_div] using hs.norm
  have h := hLeading.div hn (norm_ne_zero_iff.mpr ha)
  have heq : (fun w => (green w/‖w-z‖)/(‖f w-f z‖/‖w-z‖)) =ᶠ[𝓝[≠] z]
      (fun w => green w/‖f w-f z‖) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw' : w ≠ z := by simpa using hw
    exact div_div_div_cancel_right₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw')) _ _
  have hr : Real.exp rho / ‖a‖ = Real.exp (rho-Real.log ‖a‖) := by
    rw [Real.exp_sub,Real.exp_log (norm_pos_iff.mpr ha)]
  rw [hr] at h
  exact h.congr' heq

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local instance : TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
variable (FP : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))
  (q : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)

/-- The source-created Green leading coefficient, in the ORIGINAL
canonical local chart at q. This is a DEFINITION from the actual
normalized logarithmic Green potential's computed regular part. -/
noncomputable def actualGreenCanonicalResidueLog : ℝ :=
  -((complexFibreLogRegularPart C.toProjectiveFlatRelativeCurve σ hSmooth FP A hConnected q).val q).re

/-- An arbitrary other genuine analytic frame chart through the pole.
The only hypothesis is that the chosen point lies in BOTH chart
domains, as witnessed by membership in the transition source.
There is NO hypothesis supplying a target Green residue limit.

The local chart transformation is the one already constructed by
`complexFibreLineFrameChart`. -/
theorem actualGreenResidue_chart_change
    (j : ComplexFibreLineFrameChartIndex C.toProjectiveFlatRelativeCurve σ
      (SheafOfModules.unit C.X.ringCatSheaf))
    (hz :
      complexFibreCutoffLogChartPole C.toProjectiveFlatRelativeCurve σ hSmooth q ∈
        (((complexFibreLineFrameChart C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitFrameChart C.toProjectiveFlatRelativeCurve σ q)).symm.trans (complexFibreLineFrameChart C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j))).source) :
    let O := SheafOfModules.unit C.X.ringCatSheaf
    let i := complexFibreCanonicalUnitFrameChart C.toProjectiveFlatRelativeCurve σ q
    let z := complexFibreCutoffLogChartPole C.toProjectiveFlatRelativeCurve σ hSmooth q
    let f := ((complexFibreLineFrameChart C.toProjectiveFlatRelativeCurve σ hSmooth O i).symm.trans (complexFibreLineFrameChart C.toProjectiveFlatRelativeCurve σ hSmooth O j))
    Tendsto
      (fun w : ℂ =>
        complexFibreMultiplicativeGreen C.toProjectiveFlatRelativeCurve σ hSmooth FP A hConnected
          q ((complexFibreLineFrameChart C.toProjectiveFlatRelativeCurve σ hSmooth O i).symm w) /
          ‖f w - f z‖)
      (𝓝[≠] z)
      (𝓝 (Real.exp
        (actualGreenCanonicalResidueLog C σ hSmooth FP A hConnected q -
          Real.log ‖deriv f z‖))) := by
  dsimp only
  let O := SheafOfModules.unit C.X.ringCatSheaf
  let i := complexFibreCanonicalUnitFrameChart C.toProjectiveFlatRelativeCurve σ q
  let z := complexFibreCutoffLogChartPole C.toProjectiveFlatRelativeCurve σ hSmooth q
  let f := ((complexFibreLineFrameChart C.toProjectiveFlatRelativeCurve σ hSmooth O i).symm.trans (complexFibreLineFrameChart C.toProjectiveFlatRelativeCurve σ hSmooth O j))
  have hderiv : HasDerivAt f (deriv f z) z :=
    complexFibreFrameTransition_hasDerivAt C.toProjectiveFlatRelativeCurve σ hSmooth O i j hz
  have hne : deriv f z ≠ 0 :=
    complexFibreFrameTransition_deriv_ne_zero C.toProjectiveFlatRelativeCurve σ hSmooth O i j hz
  have hLeading :
      Tendsto
        (fun w : ℂ =>
          complexFibreMultiplicativeGreen C.toProjectiveFlatRelativeCurve σ hSmooth FP A hConnected
            q ((complexFibreLineFrameChart C.toProjectiveFlatRelativeCurve σ hSmooth O i).symm w) /
            ‖w - z‖)
        (𝓝[≠] z)
        (𝓝 (Real.exp
          (actualGreenCanonicalResidueLog C σ hSmooth FP A hConnected q))) := by
    simpa only [O, i, z, actualGreenCanonicalResidueLog] using
      (complexFibreMultiplicativeGreen_ratio_limit
        C.toProjectiveFlatRelativeCurve σ hSmooth FP A hConnected q)
  exact actualGreenCoefficient_change
    f z (deriv f z) hderiv hne
    (fun w : ℂ =>
      complexFibreMultiplicativeGreen C.toProjectiveFlatRelativeCurve σ hSmooth FP A hConnected
        q ((complexFibreLineFrameChart C.toProjectiveFlatRelativeCurve σ hSmooth O i).symm w))
    (actualGreenCanonicalResidueLog C σ hSmooth FP A hConnected q)
    hLeading

/-- Required explicit z'=a*z test, for the SAME constructed original Green.
The target regularization coefficient is produced rather than supplied. -/
theorem actualGreenResidue_rescaling (a : ℂ) (ha : a ≠ 0) :
    let i := complexFibreCanonicalUnitFrameChart C.toProjectiveFlatRelativeCurve σ q
    let z := complexFibreCutoffLogChartPole C.toProjectiveFlatRelativeCurve σ hSmooth q
    Tendsto (fun w : ℂ => complexFibreMultiplicativeGreen C.toProjectiveFlatRelativeCurve σ hSmooth FP A hConnected q
      ((complexFibreLineFrameChart C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).symm w) / ‖a*w-a*z‖)
      (𝓝[≠] z) (𝓝 (Real.exp (actualGreenCanonicalResidueLog C σ hSmooth FP A hConnected q-Real.log ‖a‖))) := by
  dsimp only
  apply actualGreenCoefficient_change (fun w => a*w) _ a _ ha
  · exact complexFibreMultiplicativeGreen_ratio_limit C.toProjectiveFlatRelativeCurve σ hSmooth FP A hConnected q
  · simpa only [mul_one] using (hasDerivAt_id (complexFibreCutoffLogChartPole C.toProjectiveFlatRelativeCurve σ hSmooth q)).const_mul a

/-- Cotangent coefficients transform by a^-1; the ACTUAL produced Green
regularization above cancels precisely this scale in the residue norm. -/
theorem actualGreenResidue_rescaling_norm (a c : ℂ) (ha : a ≠ 0) :
    ‖a⁻¹*c‖ * Real.exp (-(actualGreenCanonicalResidueLog C σ hSmooth FP A hConnected q-Real.log ‖a‖)) =
      ‖c‖ * Real.exp (-actualGreenCanonicalResidueLog C σ hSmooth FP A hConnected q) := by
  have hN : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  rw [neg_sub,Real.exp_sub,Real.exp_log (norm_pos_iff.mpr ha),norm_mul,norm_inv,Real.exp_neg]
  field_simp

/-- The intrinsic residue norm cancellation in EVERY genuine original chart
overlap: the derivative and its nonvanishing are produced by that overlap. -/
theorem actualGreenResidue_chart_norm
    (j : ComplexFibreLineFrameChartIndex C.toProjectiveFlatRelativeCurve σ (SheafOfModules.unit C.X.ringCatSheaf))
    (hz : complexFibreCutoffLogChartPole C.toProjectiveFlatRelativeCurve σ hSmooth q ∈
      ((complexFibreLineFrameChart C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)
        (complexFibreCanonicalUnitFrameChart C.toProjectiveFlatRelativeCurve σ q)).symm.trans
       (complexFibreLineFrameChart C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j)).source)
    (c : ℂ) :
    let f := (complexFibreLineFrameChart C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)
        (complexFibreCanonicalUnitFrameChart C.toProjectiveFlatRelativeCurve σ q)).symm.trans
       (complexFibreLineFrameChart C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j)
    let a := deriv f (complexFibreCutoffLogChartPole C.toProjectiveFlatRelativeCurve σ hSmooth q)
    ‖a⁻¹*c‖ * Real.exp (-(actualGreenCanonicalResidueLog C σ hSmooth FP A hConnected q-Real.log ‖a‖)) =
      ‖c‖ * Real.exp (-actualGreenCanonicalResidueLog C σ hSmooth FP A hConnected q) := by
  exact actualGreenResidue_rescaling_norm C σ hSmooth FP A hConnected q _ c
    (complexFibreFrameTransition_deriv_ne_zero C.toProjectiveFlatRelativeCurve σ hSmooth _ _ _ hz)

end ArithCoh.Faltings.RiemannRochConstruction
