module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenVolterraRemainder
public import RequestProject.Archimedean.HeatKernelParametrixSchur

/-! The literal counted Volterra correction acts on the ordinary finite
chart product. Its actual kernel representation and square-root norm bound
retain the finite cardinality factor. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

local instance frozenVolterraCorrectionIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "Q" => complexFibreFrozenCountedChartKernel 𝔛 P A
local notation "E" => complexFibreFrozenResidualCountedChartKernel 𝔛 P A H
local notation "B₀" => complexFibreFrozenChartEnvelopeConstant 𝔛 P A H
local notation "b" => complexFibreFrozenResidualEnvelopeConstant 𝔛 P A H
local notation "τ" => complexFibreFrozenResidualResolventTime 𝔛 P A H

def complexFibreFrozenVolterraCorrectionSchur (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    L2SchurKernel μ μ :=
  measureHeatParametrixSchurKernel μ
    (complexFibreFrozenChartEnvelopeConstant_pos 𝔛 P A H).le
    (complexFibreFrozenResidualEnvelopeConstant_pos 𝔛 P A H).le
    (complexFibreFrozenCounted_envelope 𝔛 P A H)
    (complexFibreFrozenResidualCounted_envelope 𝔛 P A H)
    ht (htτ.trans (complexFibreFrozenResidualResolventTime_le_one 𝔛 P A H))
    ((complexFibreFrozenResidualResolventTime_small 𝔛 P A H t htτ).trans_lt
      (by norm_num))

def complexFibreFrozenVolterraCorrectionArray (t : ℝ) :
    (P.frames → ChartL2) →L[ℂ] (P.frames → ChartL2) := by
  classical
  exact if h : 0 < t ∧ t ≤ τ then
    finiteChartSchurOperator P.frames
      (complexFibreFrozenVolterraCorrectionSchur 𝔛 P A H t h.1 h.2)
  else 0

theorem complexFibreFrozenVolterraCorrectionArray_ae_eq_integral
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ)
    (u : P.frames → ChartL2) (i : P.frames) :
    (complexFibreFrozenVolterraCorrectionArray 𝔛 P A H t u i : ℂ → ℂ) =ᵐ[volume]
      fun x => ∑ j : P.frames, ∫ y : ℂ,
        measureHeatParametrixTail μ Q E 0 t (i,x) (j,y) * u j y := by
  classical
  rw [complexFibreFrozenVolterraCorrectionArray, dif_pos ⟨ht,htτ⟩]
  exact finiteChartSchurOperator_ae_eq_integral P.frames _ u i

theorem complexFibreFrozenVolterraCorrectionArray_norm_le
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    ‖complexFibreFrozenVolterraCorrectionArray 𝔛 P A H t‖ ≤
      ((Fintype.card P.frames : ℝ) * (4*B₀*b)) * Real.sqrt t := by
  classical
  have hB := complexFibreFrozenChartEnvelopeConstant_pos 𝔛 P A H
  have hb := complexFibreFrozenResidualEnvelopeConstant_pos 𝔛 P A H
  have hhalf := complexFibreFrozenResidualResolventTime_small 𝔛 P A H t htτ
  have hsmall : 2*Real.pi*b*Real.sqrt t < 1 := hhalf.trans_lt (by norm_num)
  have hi : (1-2*Real.pi*b*Real.sqrt t)⁻¹ ≤ 2 := by
    apply (inv_le_iff_one_le_mul₀ (sub_pos.mpr hsmall)).2
    linarith
  have hm : (2*B₀*b*Real.sqrt t)*(1-2*Real.pi*b*Real.sqrt t)⁻¹ ≤
      4*B₀*b*Real.sqrt t := by
    calc
      _ ≤ (2*B₀*b*Real.sqrt t)*2 := mul_le_mul_of_nonneg_left hi (by positivity)
      _ = _ := by ring
  rw [complexFibreFrozenVolterraCorrectionArray, dif_pos ⟨ht,htτ⟩]
  have hn := finiteChartSchurOperator_norm_le P.frames
    (complexFibreFrozenVolterraCorrectionSchur 𝔛 P A H t ht htτ)
    (B := 4*B₀*b*Real.sqrt t) (by positivity) hm hm
  convert hn using 1 <;> ring

end ArithCoh.Archimedean.AtlasPort