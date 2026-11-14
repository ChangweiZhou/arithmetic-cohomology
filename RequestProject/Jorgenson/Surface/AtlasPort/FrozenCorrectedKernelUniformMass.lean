module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenCorrectedCountedSquareSum

/-! Uniform row and column masses of the actual corrected counted kernel.
The constants are derived from the actual Schur construction and its
proved convergence interval, including the cutoff and transport factors. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped Topology

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

local instance correctedKernelUniformMassIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "S" => complexFibreFrozenCorrectedCountedSchur 𝔛 P A H
local notation "Hcorr" => complexFibreFrozenCorrectedCountedKernel 𝔛 P A H
local notation "τ" => complexFibreFrozenResidualResolventTime 𝔛 P A H
local notation "B" => complexFibreFrozenChartEnvelopeConstant 𝔛 P A H
local notation "b" => complexFibreFrozenResidualEnvelopeConstant 𝔛 P A H

def complexFibreFrozenCorrectedKernelMassConstant : ℝ := B + 4*B*b

theorem complexFibreFrozenCorrectedKernelMassConstant_nonneg :
    0 ≤ complexFibreFrozenCorrectedKernelMassConstant 𝔛 P A H := by
  have hB := (complexFibreFrozenChartEnvelopeConstant_pos 𝔛 P A H).le
  have hb := (complexFibreFrozenResidualEnvelopeConstant_pos 𝔛 P A H).le
  unfold complexFibreFrozenCorrectedKernelMassConstant
  positivity

theorem complexFibreFrozenCorrectedCountedSchur_rowConstant_le
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) :
    (S t ht htτ).rowConstant ≤ complexFibreFrozenCorrectedKernelMassConstant 𝔛 P A H := by
  have hB := (complexFibreFrozenChartEnvelopeConstant_pos 𝔛 P A H).le
  have hb := (complexFibreFrozenResidualEnvelopeConstant_pos 𝔛 P A H).le
  have hs : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr
    (htτ.trans (complexFibreFrozenResidualResolventTime_le_one 𝔛 P A H))
  have hq := complexFibreFrozenResidualResolventTime_small 𝔛 P A H t htτ
  have hd : 0 < 1 - 2*Real.pi*b*Real.sqrt t := by linarith
  have hi : (1 - 2*Real.pi*b*Real.sqrt t)⁻¹ ≤ 2 := by
    apply (inv_le_iff_one_le_mul₀ hd).mpr
    linarith
  change B + (2*B*b*Real.sqrt t)*(1-2*Real.pi*b*Real.sqrt t)⁻¹ ≤ B + 4*B*b
  calc
    _ ≤ B + (2*B*b*1)*2 := add_le_add le_rfl
      (mul_le_mul (mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*B*b by positivity)) hi
        (inv_nonneg.mpr hd.le) (by positivity))
    _ = _ := by ring

theorem complexFibreFrozenCorrectedCountedSchur_columnConstant_le
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) :
    (S t ht htτ).columnConstant ≤ complexFibreFrozenCorrectedKernelMassConstant 𝔛 P A H := by
  change (S t ht htτ).rowConstant ≤ _
  exact complexFibreFrozenCorrectedCountedSchur_rowConstant_le 𝔛 P A H ht htτ

theorem complexFibreFrozenCorrectedCountedKernel_row_mass_le
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (x : P.frames × ℂ) :
    Integrable (fun y => ‖Hcorr t x y‖) μ ∧
      (∫ y, ‖Hcorr t x y‖ ∂μ) ≤ complexFibreFrozenCorrectedKernelMassConstant 𝔛 P A H := by
  constructor
  · simpa only [complexFibreFrozenCorrectedCountedSchur_kernel] using (S t ht htτ).row_integrable x
  · have h := ((S t ht htτ).row_bound x).trans
      (complexFibreFrozenCorrectedCountedSchur_rowConstant_le 𝔛 P A H ht htτ)
    simpa only [complexFibreFrozenCorrectedCountedSchur_kernel] using h

theorem complexFibreFrozenCorrectedCountedKernel_column_mass_le
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (y : P.frames × ℂ) :
    Integrable (fun x => ‖Hcorr t x y‖) μ ∧
      (∫ x, ‖Hcorr t x y‖ ∂μ) ≤ complexFibreFrozenCorrectedKernelMassConstant 𝔛 P A H := by
  constructor
  · simpa only [complexFibreFrozenCorrectedCountedSchur_kernel] using (S t ht htτ).column_integrable y
  · have h := ((S t ht htτ).column_bound y).trans
      (complexFibreFrozenCorrectedCountedSchur_columnConstant_le 𝔛 P A H ht htτ)
    simpa only [complexFibreFrozenCorrectedCountedSchur_kernel] using h

end ArithCoh.Archimedean.AtlasPort