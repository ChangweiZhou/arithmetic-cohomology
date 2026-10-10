module

public import RequestProject.Archimedean.ChartHeatLogarithmicConnection
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Actual compact-test integrability of the weighted trace coefficients.
The metric functions only need to be smooth on their chart. Multiplication
by the test function gives global continuous compactly supported densities. -/

@[expose] public noncomputable section

open TopologicalSpace Set MeasureTheory
open scoped ContDiff

namespace ArithCoh.Archimedean

theorem continuousOn_chartHeatMetricJetLaplacian {Ω : Opens ℂ} {f : ℂ → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) : ContinuousOn (chartHeatMetricJetLaplacian f) Ω := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) Ω :=
    hf.fderiv_of_isOpen Ω.isOpen (by simp)
  have hdd : ContinuousOn (fderiv ℝ (fderiv ℝ f)) Ω :=
    hd.continuousOn_fderiv_of_isOpen Ω.isOpen (by simp)
  unfold chartHeatMetricJetLaplacian
  exact ((hdd.clm_apply continuousOn_const).clm_apply continuousOn_const).add
    ((hdd.clm_apply continuousOn_const).clm_apply continuousOn_const)

theorem integrable_chartHeatSupportedProduct {Ω : Opens ℂ} {ρ f : ℂ → ℂ}
    (hρ : Continuous ρ) (hρcompact : HasCompactSupport ρ) (hρΩ : tsupport ρ ⊆ Ω)
    (hf : ContinuousOn f Ω) : Integrable (fun x => ρ x*f x) (volume : Measure ℂ) := by
  have hc : Continuous (fun x => ρ x*f x) :=
    (hρ.continuousOn.mul hf).continuous_of_tsupport_subset Ω.isOpen
      (tsupport_mul_subset_left.trans hρΩ)
  exact hc.integrable_of_hasCompactSupport hρcompact.mul_right

theorem integrable_chartHeatWeightedTraceCoefficients {Ω : Opens ℂ}
    {A H : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    {ρ : ℂ → ℂ} (hρ : Continuous ρ) (hρcompact : HasCompactSupport ρ)
    (hρΩ : tsupport ρ ⊆ Ω) :
    Integrable (fun x => ρ x*(A x : ℂ)) (volume : Measure ℂ) ∧
    Integrable (fun x => ρ x*(chartHeatMetricJetLaplacian (fun y => Real.log (A y)) x : ℂ))
      (volume : Measure ℂ) ∧
    Integrable (fun x => ρ x*(chartHeatMetricJetLaplacian (fun y => Real.log (H y)) x : ℂ))
      (volume : Measure ℂ) ∧
    Integrable (fun x => ρ x*((A x*H x : ℝ) : ℂ)) (volume : Measure ℂ) := by
  have hLA := continuousOn_chartHeatMetricJetLaplacian
    (hA.log (fun z hz => (hApos z hz).ne'))
  have hLH := continuousOn_chartHeatMetricJetLaplacian
    (hH.log (fun z hz => (hHpos z hz).ne'))
  refine ⟨?_,?_,?_,?_⟩
  · exact integrable_chartHeatSupportedProduct hρ hρcompact hρΩ
      (Complex.continuous_ofReal.comp_continuousOn hA.continuousOn)
  · exact integrable_chartHeatSupportedProduct hρ hρcompact hρΩ
      (Complex.continuous_ofReal.comp_continuousOn hLA)
  · exact integrable_chartHeatSupportedProduct hρ hρcompact hρΩ
      (Complex.continuous_ofReal.comp_continuousOn hLH)
  · exact integrable_chartHeatSupportedProduct hρ hρcompact hρΩ
      (Complex.continuous_ofReal.comp_continuousOn (hA.continuousOn.mul hH.continuousOn))

def chartHeatWeightedTraceModel (A H : ℂ → ℝ) (ρ : ℂ → ℂ) (t : ℝ) (x : ℂ) : ℂ :=
  (ρ x*(A x : ℂ))/((Real.pi*t : ℝ) : ℂ) -
    (ρ x*(chartHeatMetricJetLaplacian (fun y => Real.log (A y)) x : ℂ))/((24*Real.pi : ℝ) : ℂ) -
    (ρ x*(chartHeatMetricJetLaplacian (fun y => Real.log (H y)) x : ℂ))/((8*Real.pi : ℝ) : ℂ)

theorem chartHeatWeightedTraceModel_factor (A H : ℂ → ℝ) (ρ : ℂ → ℂ)
    (x : ℂ) {t : ℝ} (hAx : A x ≠ 0) (hHx : H x ≠ 0) (ht : t ≠ 0) :
    chartHeatWeightedTraceModel A H ρ t x =
      (ρ x*((A x*H x : ℝ) : ℂ)) *
        (((Real.pi*t*H x : ℝ) : ℂ)⁻¹ -
          (chartHeatMetricJetLaplacian (fun y => Real.log (A y)) x : ℂ)/
            ((24*Real.pi*A x*H x : ℝ) : ℂ) -
          (chartHeatMetricJetLaplacian (fun y => Real.log (H y)) x : ℂ)/
            ((8*Real.pi*A x*H x : ℝ) : ℂ)) := by
  unfold chartHeatWeightedTraceModel
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hAx,Complex.ofReal_ne_zero.mpr hHx,
    Complex.ofReal_ne_zero.mpr ht,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  <;> ring

end ArithCoh.Archimedean
