module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenCorrectedKernelUniformMass
public import RequestProject.Archimedean.ChartHeatTimeHalfPowerIntegral
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenCorrectedForcingBound
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreFrozenCorrectedKernelUniformMass
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreFrozenResidualResolvent

/-! A uniform half-power forcing produces a square-root bound under the
literal actual corrected-kernel convolution. This integral estimate does
not identify a PDE solution or assume a local-to-global kernel comparison. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped Topology

namespace ArithCoh.Archimedean.AtlasPort.UHG.L
variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (ED : FrozenEnvelopeData 𝔛 P A H)

local instance correctedForcingBoundIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "Hcorr" => complexFibreFrozenCorrectedCountedKernel 𝔛 P A H
local notation "τ" => complexFibreFrozenResidualResolventTime 𝔛 P A H ED
local notation "M" => complexFibreFrozenCorrectedKernelMassConstant 𝔛 P A H ED

theorem complexFibreFrozenCorrectedCountedKernel_forcing_halfPower_bound
    (F : ℝ → (P.frames × ℂ) → ℂ) {N t : ℝ} (hN : 0 ≤ N)
    (ht : 0 < t) (htτ : t ≤ τ)
    (hF : ∀ s ∈ Ioo 0 t, ∀ z, ‖F s z‖ ≤ N/Real.sqrt s)
    (x : P.frames × ℂ) :
    ‖∫ s in Ioo 0 t, ∫ z, Hcorr (t-s) x z * F s z ∂μ‖ ≤
      2*M*N*Real.sqrt t := by
  have hspatial (s : ℝ) (hs : s ∈ Ioo 0 t) :
      ‖∫ z, Hcorr (t-s) x z * F s z ∂μ‖ ≤ M*N/Real.sqrt s := by
    have hts : 0 < t-s := sub_pos.mpr hs.2
    have htsτ : t-s ≤ τ := (sub_le_self t hs.1.le).trans htτ
    obtain ⟨hi,hrow⟩ := complexFibreFrozenCorrectedCountedKernel_row_mass_le
      𝔛 P A H ED hts htsτ x
    calc
      _ ≤ ∫ z, ‖Hcorr (t-s) x z‖*(N/Real.sqrt s) ∂μ := by
        apply norm_integral_le_of_norm_le (hi.mul_const (N/Real.sqrt s))
        exact Filter.Eventually.of_forall fun z => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hF s hs z) (norm_nonneg _)
      _ = (∫ z, ‖Hcorr (t-s) x z‖ ∂μ)*(N/Real.sqrt s) := integral_mul_const _ _
      _ ≤ M*(N/Real.sqrt s) := mul_le_mul_of_nonneg_right hrow (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∫ s in Ioo 0 t, (M*N)*(Real.sqrt s)⁻¹ := by
      apply norm_integral_le_of_norm_le ((integrableOn_chartHeatTime_inv_sqrt ht).const_mul _)
      apply ae_restrict_of_forall_mem measurableSet_Ioo
      intro s hs
      simpa only [div_eq_mul_inv] using hspatial s hs
    _ = _ := by rw [integral_const_mul, integral_chartHeatTime_inv_sqrt ht]; ring

end ArithCoh.Archimedean.AtlasPort.UHG.L