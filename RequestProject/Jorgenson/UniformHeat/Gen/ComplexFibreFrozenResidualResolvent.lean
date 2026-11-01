module

public import RequestProject.Archimedean.ComplexFibreFrozenArrayEnvelope
public import RequestProject.Archimedean.HeatKernelResidualSchur
public import RequestProject.Archimedean.FiniteChartSchurSlice
public import RequestProject.Archimedean.HeatKernelResidualSeriesEquation
public import RequestProject.Archimedean.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen.Base

/-! The actual residual resolvent on the original finite chart product. Its
scalar entries are the literal convergent Volterra series of the constructed
residual kernel. Constants and the nonzero time interval come from the actual
metric and partition envelopes. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.UHG

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenResidualResolventPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (ED : FrozenEnvelopeData C σ hSmooth L P A H)

local instance frozenResidualResolventIndexMeasurable : MeasurableSpace P.frames := ⊤

local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "E" => complexFibreFrozenResidualCountedChartKernel C σ hSmooth L P A H

local notation "b" => ED.b

def complexFibreFrozenResidualResolventSchur (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
    (hq : 2 * Real.pi * b * Real.sqrt t < 1) : L2SchurKernel μ μ :=
  measureHeatResidualSchurKernel μ
    (ED.b_pos).le
    (ED.envE) ht ht1 hq

/-- A total chart-product family, defined by its literal scalar kernel on
its proven convergence interval and zero outside that interval. -/
def complexFibreFrozenResidualResolvent (t : ℝ) :
    (P.frames → ChartL2) →L[ℂ] (P.frames → ChartL2) := by
  classical
  exact if h : 0 < t ∧ t ≤ 1 ∧ 2 * Real.pi * b * Real.sqrt t < 1 then
    finiteChartSchurOperator P.frames
      (complexFibreFrozenResidualResolventSchur C σ hSmooth L P A H ED t h.1 h.2.1 h.2.2)
  else 0

theorem complexFibreFrozenResidualResolvent_norm_le
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
    (hq : 2 * Real.pi * b * Real.sqrt t ≤ 1 / 2) :
    ‖complexFibreFrozenResidualResolvent C σ hSmooth L P A H ED t‖ ≤
      ((Fintype.card P.frames : ℝ) * (2 * b)) / Real.sqrt t := by
  classical
  have hq' : 2 * Real.pi * b * Real.sqrt t < 1 := lt_of_le_of_lt hq (by norm_num)
  rw [complexFibreFrozenResidualResolvent, dif_pos ⟨ht, ht1, hq'⟩]
  have hb := ED.b_pos
  have hm := measureHeatResidualSchurKernel_mass_le μ hb.le
    (ED.envE) ht ht1 hq' hq
  have hn := finiteChartSchurOperator_norm_le P.frames
    (complexFibreFrozenResidualResolventSchur C σ hSmooth L P A H ED t ht ht1 hq')
    (B := 2 * b / Real.sqrt t) (by positivity) hm hm
  convert hn using 1 <;> ring

def complexFibreFrozenResidualResolventTime : ℝ :=
  min 1 (((4 * Real.pi * b)⁻¹) ^ 2)

theorem complexFibreFrozenResidualResolventTime_le_one :
    complexFibreFrozenResidualResolventTime C σ hSmooth L P A H ED ≤ 1 := min_le_left _ _

theorem complexFibreFrozenResidualResolventTime_small (t : ℝ)
    (ht : t ≤ complexFibreFrozenResidualResolventTime C σ hSmooth L P A H ED) :
    2 * Real.pi * b * Real.sqrt t ≤ 1 / 2 := by
  have hb := ED.b_pos
  have hp : 0 < 4 * Real.pi * b := by positivity
  have hs : Real.sqrt t ≤ (4 * Real.pi * b)⁻¹ := by
    have hle : t ≤ ((4 * Real.pi * b)⁻¹) ^ 2 := ht.trans (min_le_right _ _)
    simpa only [Real.sqrt_sq (inv_nonneg.mpr hp.le)] using Real.sqrt_le_sqrt hle
  calc
    _ ≤ (2 * Real.pi * b) * (4 * Real.pi * b)⁻¹ :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 1 / 2 := by field_simp [ne_of_gt hb, Real.pi_ne_zero] <;> ring

theorem complexFibreFrozenResidualSeries_equation
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (hq : 2 * Real.pi * b * Real.sqrt t < 1)
    (x y : P.frames × ℂ) :
    complexFibreFrozenResidualSeries C σ hSmooth L P A H t x y +
      measureHeatConvolution μ E (complexFibreFrozenResidualSeries C σ hSmooth L P A H) t x y = E t x y :=
  measureHeatResidualSum_equation μ
    (ED.b_pos).le
    (ED.envE) ht ht1 hq x y

end ArithCoh.Archimedean.UHG