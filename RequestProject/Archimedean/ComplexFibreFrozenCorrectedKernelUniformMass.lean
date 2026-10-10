module

public import RequestProject.Archimedean.ComplexFibreFrozenCorrectedCountedSquareSum

/-! Uniform row and column masses of the actual corrected counted kernel.
The constants are derived from the actual Schur construction and its
proved convergence interval, including the cutoff and transport factors. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance correctedKernelUniformMassPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local instance correctedKernelUniformMassIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "S" => complexFibreFrozenCorrectedCountedSchur C σ hSmooth L P A H
local notation "Hcorr" => complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P A H
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H
local notation "B" => complexFibreFrozenChartEnvelopeConstant C σ hSmooth L P A H
local notation "b" => complexFibreFrozenResidualEnvelopeConstant C σ hSmooth L P A H

def complexFibreFrozenCorrectedKernelMassConstant : ℝ := B + 4*B*b

theorem complexFibreFrozenCorrectedKernelMassConstant_nonneg :
    0 ≤ complexFibreFrozenCorrectedKernelMassConstant C σ hSmooth L P A H := by
  have hB := (complexFibreFrozenChartEnvelopeConstant_pos C σ hSmooth L P A H).le
  have hb := (complexFibreFrozenResidualEnvelopeConstant_pos C σ hSmooth L P A H).le
  unfold complexFibreFrozenCorrectedKernelMassConstant
  positivity

theorem complexFibreFrozenCorrectedCountedSchur_rowConstant_le
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) :
    (S t ht htτ).rowConstant ≤ complexFibreFrozenCorrectedKernelMassConstant C σ hSmooth L P A H := by
  have hB := (complexFibreFrozenChartEnvelopeConstant_pos C σ hSmooth L P A H).le
  have hb := (complexFibreFrozenResidualEnvelopeConstant_pos C σ hSmooth L P A H).le
  have hs : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr
    (htτ.trans (complexFibreFrozenResidualResolventTime_le_one C σ hSmooth L P A H))
  have hq := complexFibreFrozenResidualResolventTime_small C σ hSmooth L P A H t htτ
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
    (S t ht htτ).columnConstant ≤ complexFibreFrozenCorrectedKernelMassConstant C σ hSmooth L P A H := by
  change (S t ht htτ).rowConstant ≤ _
  exact complexFibreFrozenCorrectedCountedSchur_rowConstant_le C σ hSmooth L P A H ht htτ

theorem complexFibreFrozenCorrectedCountedKernel_row_mass_le
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (x : P.frames × ℂ) :
    Integrable (fun y => ‖Hcorr t x y‖) μ ∧
      (∫ y, ‖Hcorr t x y‖ ∂μ) ≤ complexFibreFrozenCorrectedKernelMassConstant C σ hSmooth L P A H := by
  constructor
  · simpa only [complexFibreFrozenCorrectedCountedSchur_kernel] using (S t ht htτ).row_integrable x
  · have h := ((S t ht htτ).row_bound x).trans
      (complexFibreFrozenCorrectedCountedSchur_rowConstant_le C σ hSmooth L P A H ht htτ)
    simpa only [complexFibreFrozenCorrectedCountedSchur_kernel] using h

theorem complexFibreFrozenCorrectedCountedKernel_column_mass_le
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (y : P.frames × ℂ) :
    Integrable (fun x => ‖Hcorr t x y‖) μ ∧
      (∫ x, ‖Hcorr t x y‖ ∂μ) ≤ complexFibreFrozenCorrectedKernelMassConstant C σ hSmooth L P A H := by
  constructor
  · simpa only [complexFibreFrozenCorrectedCountedSchur_kernel] using (S t ht htτ).column_integrable y
  · have h := ((S t ht htτ).column_bound y).trans
      (complexFibreFrozenCorrectedCountedSchur_columnConstant_le C σ hSmooth L P A H ht htτ)
    simpa only [complexFibreFrozenCorrectedCountedSchur_kernel] using h

end ArithCoh.Archimedean
