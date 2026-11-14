module

public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedHeatSpectralSummability

/-! A concrete inverse-time upper bound for the actual spectral heat sum.
This uses the proved corrected-kernel square bound and the actual spectral
identification. It is an upper estimate, not a heat-trace expansion. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean.AtlasPort

private theorem correctedSquareExpression_le_inverseTime
    {B b t m : ℝ} (hB : 0 ≤ B) (hb : 0 ≤ b) (hm : 0 ≤ m)
    (ht : 0 < t) (ht1 : t ≤ 1)
    (hq : 2 * Real.pi * b * Real.sqrt t ≤ 1/2) :
    ((B/t + (4*B*b / Real.sqrt t) * (1 - 2*Real.pi*b*Real.sqrt t)⁻¹) *
      (B + (2*B*b*Real.sqrt t) * (1 - 2*Real.pi*b*Real.sqrt t)⁻¹)) * m ≤
        ((B + 8*B*b) * (B + 4*B*b) * m) / t := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hs1 : Real.sqrt t ≤ 1 := by
    nlinarith [Real.sq_sqrt ht.le, Real.sqrt_nonneg t]
  have hts : t ≤ Real.sqrt t := by
    nlinarith [Real.sq_sqrt ht.le,
      mul_nonneg hs.le (sub_nonneg.mpr hs1)]
  have hd : 0 < 1 - 2*Real.pi*b*Real.sqrt t := by linarith
  have hd2 : (1 - 2*Real.pi*b*Real.sqrt t)⁻¹ ≤ 2 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/2)
      (show 1/2 ≤ 1 - 2*Real.pi*b*Real.sqrt t by linarith)
    norm_num only [one_div, inv_div, inv_one, mul_one] at h
    exact h
  have hquot : 4*B*b/Real.sqrt t ≤ 4*B*b/t :=
    div_le_div_of_nonneg_left (by positivity) ht hts
  have hsup : B/t + (4*B*b / Real.sqrt t) * (1 - 2*Real.pi*b*Real.sqrt t)⁻¹ ≤
      (B + 8*B*b)/t := by
    calc
      _ ≤ B/t + (4*B*b/t)*2 := add_le_add le_rfl
        (mul_le_mul hquot hd2 (inv_nonneg.mpr hd.le) (by positivity))
      _ = _ := by ring
  have hrow : B + (2*B*b*Real.sqrt t) * (1 - 2*Real.pi*b*Real.sqrt t)⁻¹ ≤
      B + 4*B*b := by
    calc
      _ ≤ B + (2*B*b*1)*2 := add_le_add le_rfl
        (mul_le_mul (mul_le_mul_of_nonneg_left hs1 (show 0 ≤ 2*B*b by positivity)) hd2
          (inv_nonneg.mpr hd.le) (by positivity))
      _ = _ := by ring
  calc
    _ ≤ (((B + 8*B*b)/t) * (B + 4*B*b))*m :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hsup hrow (by positivity) (by positivity)) hm
    _ = _ := by ring

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

local instance spectralGrowthIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "τ" => complexFibreFrozenResidualResolventTime 𝔛 P A H
local notation "B" => complexFibreFrozenChartEnvelopeConstant 𝔛 P A H
local notation "b" => complexFibreFrozenResidualEnvelopeConstant 𝔛 P A H
local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "D" => complexFibreFrozenCountedTargetSupport 𝔛 P

def complexFibreFrozenCorrectedCountedSquareGrowthConstant : ℝ :=
  (B + 8*B*b) * (B + 4*B*b) * (μ).real D

theorem complexFibreFrozenCorrectedCountedSquareBound_le_inverseTime
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) :
    complexFibreFrozenCorrectedCountedSquareBound 𝔛 P A H t ≤
      complexFibreFrozenCorrectedCountedSquareGrowthConstant 𝔛 P A H / t := by
  exact correctedSquareExpression_le_inverseTime
    (complexFibreFrozenChartEnvelopeConstant_pos 𝔛 P A H).le
    (complexFibreFrozenResidualEnvelopeConstant_pos 𝔛 P A H).le
    (measureReal_nonneg) ht
    (htτ.trans (complexFibreFrozenResidualResolventTime_le_one 𝔛 P A H))
    (complexFibreFrozenResidualResolventTime_small 𝔛 P A H t htτ)

def complexFibreIntegratedHeatSpectralGrowthConstant : ℝ :=
  2 * (‖(complexFibreFiniteChartSynthesis 𝔛 P A H).comp
      (finiteChartPlaneL2ToArray P.frames)‖^2 *
    ‖(finiteChartPlaneL2FromArray P.frames).comp
      (complexFibreLineL2FiniteCoordinates 𝔛 P A H)‖^2) *
    complexFibreFrozenCorrectedCountedSquareGrowthConstant 𝔛 P A H

theorem complexFibreIntegratedHeatSpectralGrowthConstant_nonneg :
    0 ≤ complexFibreIntegratedHeatSpectralGrowthConstant 𝔛 P A H := by
  unfold complexFibreIntegratedHeatSpectralGrowthConstant
    complexFibreFrozenCorrectedCountedSquareGrowthConstant
  have hB := (complexFibreFrozenChartEnvelopeConstant_pos 𝔛 P A H).le
  have hb := (complexFibreFrozenResidualEnvelopeConstant_pos 𝔛 P A H).le
  positivity

/-- The actual heat spectral sum is bounded by an explicit constant divided
by time throughout the constructed small-time interval. -/
theorem complexFibreIntegratedHeatReal_spectral_sum_le_inverseTime
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ 2*τ) :
    (∑' i : ComplexFibreIntegratedResolventBasisIndex 𝔛 P A H,
      Real.exp (-t * complexFibreIntegratedResolventBasisLaplacianEigenvalue
        𝔛 P A H i)) ≤
      complexFibreIntegratedHeatSpectralGrowthConstant 𝔛 P A H / t := by
  have hh : 0 < t/2 := div_pos ht (by norm_num)
  have hhτ : t/2 ≤ τ := by linarith
  have htrace := (complexFibreIntegratedHeatReal_spectral_summable_of_halfTime_le
    𝔛 P A H ht hhτ).2
  have hcount := complexFibreFrozenCorrectedCountedSquareBound_le_inverseTime
    𝔛 P A H hh hhτ
  apply htrace.trans
  unfold complexFibreFrozenCorrectedOperatorSquareBound
    complexFibreIntegratedHeatSpectralGrowthConstant
  calc
    _ ≤ (‖(complexFibreFiniteChartSynthesis 𝔛 P A H).comp
        (finiteChartPlaneL2ToArray P.frames)‖^2 *
      ‖(finiteChartPlaneL2FromArray P.frames).comp
        (complexFibreLineL2FiniteCoordinates 𝔛 P A H)‖^2) *
      (complexFibreFrozenCorrectedCountedSquareGrowthConstant 𝔛 P A H / (t/2)) :=
        mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = _ := by ring

end ArithCoh.Archimedean.AtlasPort