module

public import RequestProject.Archimedean.ComplexFibreFrozenArrayEnvelope
public import RequestProject.Archimedean.HeatKernelResidualSchur
public import RequestProject.Archimedean.FiniteChartSchurSlice
public import RequestProject.Archimedean.HeatKernelResidualSeriesEquation

/-! The actual residual resolvent on the original finite chart product. Its
scalar entries are the literal convergent Volterra series of the constructed
residual kernel. Constants and the nonzero time interval come from the actual
metric and partition envelopes. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenResidualResolventPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local instance frozenResidualResolventIndexMeasurable : MeasurableSpace P.frames := ⊤

local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "E" => complexFibreFrozenResidualCountedChartKernel C σ hSmooth L P A H

def complexFibreFrozenResidualEnvelopeConstant : ℝ :=
  Classical.choose (exists_complexFibreFrozenResidualCountedChartKernel_envelope C σ hSmooth L P A H)

theorem complexFibreFrozenResidualEnvelopeConstant_pos :
    0 < complexFibreFrozenResidualEnvelopeConstant C σ hSmooth L P A H :=
  (Classical.choose_spec (exists_complexFibreFrozenResidualCountedChartKernel_envelope C σ hSmooth L P A H)).1

theorem complexFibreFrozenResidualCounted_envelope :
    MeasureHeatKernelEnvelope μ E
      (heatResidualProfile (complexFibreFrozenResidualEnvelopeConstant C σ hSmooth L P A H) 0) 1 := by
  have hp : heatResidualProfile
      (complexFibreFrozenResidualEnvelopeConstant C σ hSmooth L P A H) 0 =
      (fun t => complexFibreFrozenResidualEnvelopeConstant C σ hSmooth L P A H / Real.sqrt t) := by
    funext t
    simp only [heatResidualProfile, pow_zero, mul_one]
  rw [hp]
  exact (Classical.choose_spec
    (exists_complexFibreFrozenResidualCountedChartKernel_envelope C σ hSmooth L P A H)).2

local notation "b" => complexFibreFrozenResidualEnvelopeConstant C σ hSmooth L P A H

def complexFibreFrozenResidualSeries : ℝ → (P.frames × ℂ) → (P.frames × ℂ) → ℂ :=
  measureHeatResidualSum μ E

def complexFibreFrozenResidualResolventSchur (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
    (hq : 2 * Real.pi * b * Real.sqrt t < 1) : L2SchurKernel μ μ :=
  measureHeatResidualSchurKernel μ
    (complexFibreFrozenResidualEnvelopeConstant_pos C σ hSmooth L P A H).le
    (complexFibreFrozenResidualCounted_envelope C σ hSmooth L P A H) ht ht1 hq

/-- A total chart-product family, defined by its literal scalar kernel on
its proven convergence interval and zero outside that interval. -/
def complexFibreFrozenResidualResolvent (t : ℝ) :
    (P.frames → ChartL2) →L[ℂ] (P.frames → ChartL2) := by
  classical
  exact if h : 0 < t ∧ t ≤ 1 ∧ 2 * Real.pi * b * Real.sqrt t < 1 then
    finiteChartSchurOperator P.frames
      (complexFibreFrozenResidualResolventSchur C σ hSmooth L P A H t h.1 h.2.1 h.2.2)
  else 0

theorem complexFibreFrozenResidualResolvent_ae_eq_integral
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (hq : 2 * Real.pi * b * Real.sqrt t < 1)
    (u : P.frames → ChartL2) (i : P.frames) :
    (complexFibreFrozenResidualResolvent C σ hSmooth L P A H t u i : ℂ → ℂ) =ᵐ[volume]
      fun x => ∑ j : P.frames, ∫ y : ℂ,
        complexFibreFrozenResidualSeries C σ hSmooth L P A H t (i, x) (j, y) * u j y := by
  classical
  rw [complexFibreFrozenResidualResolvent, dif_pos ⟨ht, ht1, hq⟩]
  exact finiteChartSchurOperator_ae_eq_integral P.frames _ u i

theorem complexFibreFrozenResidualResolvent_norm_le
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
    (hq : 2 * Real.pi * b * Real.sqrt t ≤ 1 / 2) :
    ‖complexFibreFrozenResidualResolvent C σ hSmooth L P A H t‖ ≤
      ((Fintype.card P.frames : ℝ) * (2 * b)) / Real.sqrt t := by
  classical
  have hq' : 2 * Real.pi * b * Real.sqrt t < 1 := lt_of_le_of_lt hq (by norm_num)
  rw [complexFibreFrozenResidualResolvent, dif_pos ⟨ht, ht1, hq'⟩]
  have hb := complexFibreFrozenResidualEnvelopeConstant_pos C σ hSmooth L P A H
  have hm := measureHeatResidualSchurKernel_mass_le μ hb.le
    (complexFibreFrozenResidualCounted_envelope C σ hSmooth L P A H) ht ht1 hq' hq
  have hn := finiteChartSchurOperator_norm_le P.frames
    (complexFibreFrozenResidualResolventSchur C σ hSmooth L P A H t ht ht1 hq')
    (B := 2 * b / Real.sqrt t) (by positivity) hm hm
  convert hn using 1 <;> ring

def complexFibreFrozenResidualResolventTime : ℝ :=
  min 1 (((4 * Real.pi * b)⁻¹) ^ 2)

theorem complexFibreFrozenResidualResolventTime_pos :
    0 < complexFibreFrozenResidualResolventTime C σ hSmooth L P A H := by
  have hb := complexFibreFrozenResidualEnvelopeConstant_pos C σ hSmooth L P A H
  unfold complexFibreFrozenResidualResolventTime
  positivity

theorem complexFibreFrozenResidualResolventTime_le_one :
    complexFibreFrozenResidualResolventTime C σ hSmooth L P A H ≤ 1 := min_le_left _ _

theorem complexFibreFrozenResidualResolventTime_small (t : ℝ)
    (ht : t ≤ complexFibreFrozenResidualResolventTime C σ hSmooth L P A H) :
    2 * Real.pi * b * Real.sqrt t ≤ 1 / 2 := by
  have hb := complexFibreFrozenResidualEnvelopeConstant_pos C σ hSmooth L P A H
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
    (complexFibreFrozenResidualEnvelopeConstant_pos C σ hSmooth L P A H).le
    (complexFibreFrozenResidualCounted_envelope C σ hSmooth L P A H) ht ht1 hq x y

end ArithCoh.Archimedean
