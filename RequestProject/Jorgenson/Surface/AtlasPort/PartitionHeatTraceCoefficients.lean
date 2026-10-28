module

public import RequestProject.Jorgenson.Surface.AtlasPort.PartitionDbar
public import RequestProject.Jorgenson.Surface.AtlasPort.SmoothAreaDensity
public import RequestProject.Archimedean.ChartHeatFirstCoefficientEvaluation
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The actual linear partition weights define compact smooth tests on
the original frame charts. Their area and logarithmic heat coefficients
are integrable, and the finite sum retains the exact local constants.
No kernel locality estimate or global trace asymptotic is assumed. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

private theorem partitionTrace_laplacian_continuousOn {Ω : Opens ℂ} {f : ℂ → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) : ContinuousOn (chartHeatMetricJetLaplacian f) Ω := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) Ω :=
    hf.fderiv_of_isOpen Ω.isOpen (by simp)
  have hdd : ContinuousOn (fderiv ℝ (fderiv ℝ f)) Ω :=
    hd.continuousOn_fderiv_of_isOpen Ω.isOpen (by simp)
  unfold chartHeatMetricJetLaplacian
  exact ((hdd.clm_apply continuousOn_const).clm_apply continuousOn_const).add
    ((hdd.clm_apply continuousOn_const).clm_apply continuousOn_const)

private theorem partitionTrace_supportedProduct_integrable {Ω : Opens ℂ}
    (ρ : 𝓓(Ω,ℂ)) {f : ℂ → ℂ} (hf : ContinuousOn f Ω) :
    Integrable (fun z => ρ z * f z) (volume : Measure ℂ) := by
  have hc : Continuous (fun z => ρ z * f z) :=
    (ρ.contDiff.continuous.continuousOn.mul hf).continuous_of_tsupport_subset Ω.isOpen
      (tsupport_mul_subset_left.trans ρ.tsupport_subset)
  exact hc.integrable_of_hasCompactSupport ρ.hasCompactSupport.mul_right

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

local notation "ρ" => complexFibrePartitionComplexWeightTest 𝔛 P

theorem complexFibrePartitionHeatTraceCoefficients_integrable (i : P.frames) :
    Integrable (fun z : ℂ => ρ i z * (A.weight i.val z : ℂ)) ∧
    Integrable (fun z : ℂ => ρ i z *
      (chartHeatMetricJetLaplacian (fun w => Real.log (A.weight i.val w)) z : ℂ)) ∧
    Integrable (fun z : ℂ => ρ i z *
      (chartHeatMetricJetLaplacian (fun w => Real.log (H.weight i.val w)) z : ℂ)) ∧
    Integrable (fun z : ℂ => ρ i z * ((A.weight i.val z * H.weight i.val z : ℝ) : ℂ)) := by
  have hLA := partitionTrace_laplacian_continuousOn (Ω := complexFibreLineFrameTarget 𝔛 i.val)
    ((A.smooth i.val).log (fun z hz => (A.positive i.val z hz).ne'))
  have hLH := partitionTrace_laplacian_continuousOn (Ω := complexFibreLineFrameTarget 𝔛 i.val)
    ((H.smooth i.val).log (fun z hz => (H.positive i.val z hz).ne'))
  refine ⟨?_,?_,?_,?_⟩
  · exact partitionTrace_supportedProduct_integrable (ρ i)
      (Complex.continuous_ofReal.comp_continuousOn (A.smooth i.val).continuousOn)
  · exact partitionTrace_supportedProduct_integrable (ρ i)
      (Complex.continuous_ofReal.comp_continuousOn hLA)
  · exact partitionTrace_supportedProduct_integrable (ρ i)
      (Complex.continuous_ofReal.comp_continuousOn hLH)
  · exact partitionTrace_supportedProduct_integrable (ρ i)
      (Complex.continuous_ofReal.comp_continuousOn
        ((A.smooth i.val).continuousOn.mul (H.smooth i.val).continuousOn))

def complexFibrePartitionHeatAreaIntegral : ℂ :=
  ∑ i : P.frames, ∫ z : ℂ, ρ i z * (A.weight i.val z : ℂ)

def complexFibrePartitionHeatAreaLogIntegral : ℂ :=
  ∑ i : P.frames, ∫ z : ℂ, ρ i z *
    (chartHeatMetricJetLaplacian (fun w => Real.log (A.weight i.val w)) z : ℂ)

def complexFibrePartitionHeatLineLogIntegral : ℂ :=
  ∑ i : P.frames, ∫ z : ℂ, ρ i z *
    (chartHeatMetricJetLaplacian (fun w => Real.log (H.weight i.val w)) z : ℂ)

def complexFibrePartitionHeatTraceModel (i : P.frames) (t : ℝ) (z : ℂ) : ℂ :=
  (ρ i z * (A.weight i.val z : ℂ)) / ((Real.pi*t : ℝ) : ℂ) -
  (ρ i z * (chartHeatMetricJetLaplacian
    (fun w => Real.log (A.weight i.val w)) z : ℂ)) / ((24*Real.pi : ℝ) : ℂ) -
  (ρ i z * (chartHeatMetricJetLaplacian
    (fun w => Real.log (H.weight i.val w)) z : ℂ)) / ((8*Real.pi : ℝ) : ℂ)

theorem complexFibrePartitionHeatTraceModel_integrable (i : P.frames) (t : ℝ) :
    Integrable (complexFibrePartitionHeatTraceModel 𝔛 P A H i t)
      (volume : Measure ℂ) := by
  obtain ⟨hA,hLA,hLH,_⟩ := complexFibrePartitionHeatTraceCoefficients_integrable
    𝔛 P A H i
  exact ((hA.div_const ((Real.pi*t : ℝ) : ℂ)).sub
    (hLA.div_const ((24*Real.pi : ℝ) : ℂ))).sub
    (hLH.div_const ((8*Real.pi : ℝ) : ℂ))

theorem complexFibrePartitionHeatTraceModel_integral_sum (t : ℝ) :
    (∑ i : P.frames, ∫ z : ℂ,
      complexFibrePartitionHeatTraceModel 𝔛 P A H i t z) =
      complexFibrePartitionHeatAreaIntegral 𝔛 P A /
        ((Real.pi*t : ℝ) : ℂ) -
      complexFibrePartitionHeatAreaLogIntegral 𝔛 P A /
        ((24*Real.pi : ℝ) : ℂ) -
      complexFibrePartitionHeatLineLogIntegral 𝔛 P H /
        ((8*Real.pi : ℝ) : ℂ) := by
  have hentry (i : P.frames) :
      (∫ z : ℂ, complexFibrePartitionHeatTraceModel 𝔛 P A H i t z) =
        (∫ z : ℂ, ρ i z * (A.weight i.val z : ℂ)) / ((Real.pi*t : ℝ) : ℂ) -
        (∫ z : ℂ, ρ i z * (chartHeatMetricJetLaplacian
          (fun w => Real.log (A.weight i.val w)) z : ℂ)) / ((24*Real.pi : ℝ) : ℂ) -
        (∫ z : ℂ, ρ i z * (chartHeatMetricJetLaplacian
          (fun w => Real.log (H.weight i.val w)) z : ℂ)) / ((8*Real.pi : ℝ) : ℂ) := by
    obtain ⟨hA,hLA,hLH,_⟩ := complexFibrePartitionHeatTraceCoefficients_integrable
      𝔛 P A H i
    have h1 := hA.div_const ((Real.pi*t : ℝ) : ℂ)
    have h2 := hLA.div_const ((24*Real.pi : ℝ) : ℂ)
    have h3 := hLH.div_const ((8*Real.pi : ℝ) : ℂ)
    unfold complexFibrePartitionHeatTraceModel
    have h12 := integral_sub h1 h2
    have h123 := integral_sub (h1.sub h2) h3
    simp only [Pi.sub_apply] at h12 h123
    rw [h12] at h123
    simpa only [integral_div] using h123
  simp_rw [hentry]
  simp only [Finset.sum_sub_distrib,← Finset.sum_div,
    complexFibrePartitionHeatAreaIntegral,complexFibrePartitionHeatAreaLogIntegral,
    complexFibrePartitionHeatLineLogIntegral]

end ArithCoh.Archimedean.AtlasPort