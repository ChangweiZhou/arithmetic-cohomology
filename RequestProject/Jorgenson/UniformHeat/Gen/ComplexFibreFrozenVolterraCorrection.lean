module

public import RequestProject.Archimedean.ComplexFibreFrozenVolterraRemainder
public import RequestProject.Archimedean.HeatKernelParametrixSchur
public import RequestProject.Archimedean.ComplexFibreFrozenVolterraCorrection
public import RequestProject.Jorgenson.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent

/-! The literal counted Volterra correction acts on the ordinary finite
chart product. Its actual kernel representation and square-root norm bound
retain the finite cardinality factor. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.UHG

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenVolterraCorrectionPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (ED : FrozenEnvelopeData C σ hSmooth L P A H)

local instance frozenVolterraCorrectionIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "Q" => complexFibreFrozenCountedChartKernel C σ hSmooth L P A
local notation "E" => complexFibreFrozenResidualCountedChartKernel C σ hSmooth L P A H
local notation "B₀" => ED.B
local notation "b" => ED.b
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H ED

def complexFibreFrozenVolterraCorrectionSchur (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    L2SchurKernel μ μ :=
  measureHeatParametrixSchurKernel μ
    (ED.B_pos).le
    (ED.b_pos).le
    (ED.envQ)
    (ED.envE)
    ht (htτ.trans (complexFibreFrozenResidualResolventTime_le_one C σ hSmooth L P A H ED))
    ((complexFibreFrozenResidualResolventTime_small C σ hSmooth L P A H ED t htτ).trans_lt
      (by norm_num))

def complexFibreFrozenVolterraCorrectionArray (t : ℝ) :
    (P.frames → ChartL2) →L[ℂ] (P.frames → ChartL2) := by
  classical
  exact if h : 0 < t ∧ t ≤ τ then
    finiteChartSchurOperator P.frames
      (complexFibreFrozenVolterraCorrectionSchur C σ hSmooth L P A H ED t h.1 h.2)
  else 0

theorem complexFibreFrozenVolterraCorrectionArray_norm_le
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    ‖complexFibreFrozenVolterraCorrectionArray C σ hSmooth L P A H ED t‖ ≤
      ((Fintype.card P.frames : ℝ) * (4*B₀*b)) * Real.sqrt t := by
  classical
  have hB := ED.B_pos
  have hb := ED.b_pos
  have hhalf := complexFibreFrozenResidualResolventTime_small C σ hSmooth L P A H ED t htτ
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
    (complexFibreFrozenVolterraCorrectionSchur C σ hSmooth L P A H ED t ht htτ)
    (B := 4*B₀*b*Real.sqrt t) (by positivity) hm hm
  convert hn using 1 <;> ring

end ArithCoh.Archimedean.UHG