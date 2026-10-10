module

public import RequestProject.Archimedean.ChartSourceFrozenHeatKernelBound
public import RequestProject.Archimedean.ChartHeatGaussianKernelEnvelope
public import RequestProject.Archimedean.HeatKernelSchurOperator

/-! The actual source-frozen cutoff Gaussian acts on plane L2. Its uniform
Schur constant is selected from the metric range on the genuine compact
source support; the row and column estimates use Gaussian mass one. -/

@[expose] public noncomputable section

open Set MeasureTheory TopologicalSpace
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ} (A : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω)
  (hApos : ∀ x ∈ Ω, 0 < A x) (ψ χ : 𝓓(Ω, ℝ))
  (hψ : ∀ x, ‖ψ x‖ ≤ 1) (hχ : ∀ y, ‖χ y‖ ≤ 1)

def chartSourceFrozenSchurConstant : ℝ :=
  (exists_chartSourceFrozenHeatKernel_gaussian_bound A hA hApos ψ χ hψ hχ).choose

theorem chartSourceFrozenSchurConstant_pos :
    0 < chartSourceFrozenSchurConstant A hA hApos ψ χ hψ hχ :=
  (exists_chartSourceFrozenHeatKernel_gaussian_bound A hA hApos ψ χ hψ hχ).choose_spec.1

def chartSourceFrozenGaussianRate : ℝ :=
  (exists_chartSourceFrozenHeatKernel_gaussian_bound A hA hApos ψ χ hψ hχ).choose_spec.2.choose

theorem chartSourceFrozenGaussianRate_pos :
    0 < chartSourceFrozenGaussianRate A hA hApos ψ χ hψ hχ :=
  (exists_chartSourceFrozenHeatKernel_gaussian_bound A hA hApos ψ χ hψ hχ).choose_spec.2.choose_spec.1

theorem chartSourceFrozenHeatKernel_gaussian_bound {t : ℝ} (ht : 0 < t) (x y : ℂ) :
    ‖(chartSourceFrozenHeatKernel A ψ χ t x y : ℂ)‖ ≤
      chartSourceFrozenSchurConstant A hA hApos ψ χ hψ hχ *
        chartFrozenHeatGaussian (chartSourceFrozenGaussianRate A hA hApos ψ χ hψ hχ) t (x - y) :=
  (exists_chartSourceFrozenHeatKernel_gaussian_bound A hA hApos ψ χ hψ hχ).choose_spec.2.choose_spec.2
    t ht x y

include hA in
theorem measurable_chartSourceFrozenHeatKernel_slice {t : ℝ} (ht : 0 < t) :
    Measurable (fun p : ℂ × ℂ => (chartSourceFrozenHeatKernel A ψ χ t p.1 p.2 : ℂ)) := by
  have h := (measurable_chartSourceFrozenHeatKernel_posExtension A hA ψ χ).comp
    (show Measurable (fun p : ℂ × ℂ => (t, p.1, p.2)) from by fun_prop)
  change Measurable (fun p : ℂ × ℂ =>
    if 0 < t then (chartSourceFrozenHeatKernel A ψ χ t p.1 p.2 : ℂ) else 0) at h
  simpa only [if_pos ht] using h

theorem chartSourceFrozenHeatKernel_row_column {t : ℝ} (ht : 0 < t) :
    (∀ x, Integrable (fun y => (chartSourceFrozenHeatKernel A ψ χ t x y : ℂ)) ∧
      (∫ y : ℂ, ‖(chartSourceFrozenHeatKernel A ψ χ t x y : ℂ)‖) ≤
        chartSourceFrozenSchurConstant A hA hApos ψ χ hψ hχ) ∧
    (∀ y, Integrable (fun x => (chartSourceFrozenHeatKernel A ψ χ t x y : ℂ)) ∧
      (∫ x : ℂ, ‖(chartSourceFrozenHeatKernel A ψ χ t x y : ℂ)‖) ≤
        chartSourceFrozenSchurConstant A hA hApos ψ χ hψ hχ) := by
  let B := chartSourceFrozenSchurConstant A hA hApos ψ χ hψ hχ
  let c := chartSourceFrozenGaussianRate A hA hApos ψ χ hψ hχ
  let b := B * c / Real.pi
  have hc : 0 < c := chartSourceFrozenGaussianRate_pos A hA hApos ψ χ hψ hχ
  have hm := measurable_chartSourceFrozenHeatKernel_slice A hA ψ χ ht
  have hmass : (Real.pi / c) * b = B := by
    dsimp [b]
    field_simp [hc.ne', Real.pi_ne_zero] <;> ring
  have hbnd (x y : ℂ) : ‖(chartSourceFrozenHeatKernel A ψ χ t x y : ℂ)‖ ≤
      b / t * Real.exp (-(c / t) * ‖x - y‖ ^ 2) := by
    have h := chartSourceFrozenHeatKernel_gaussian_bound A hA hApos ψ χ hψ hχ ht x y
    change ‖_‖ ≤ B * chartFrozenHeatGaussian c t (x - y) at h
    convert h using 1
    unfold chartFrozenHeatGaussian
    dsimp [b]
    field_simp [ht.ne', Real.pi_ne_zero] <;> ring
  constructor
  · intro x
    have hkm : Measurable (fun y => (chartSourceFrozenHeatKernel A ψ χ t x y : ℂ)) :=
      hm.comp (show Measurable (fun y : ℂ => (x, y)) from by fun_prop)
    have hp (y : ℂ) : ‖(chartSourceFrozenHeatKernel A ψ χ t x y : ℂ)‖ ≤
        b / t * Real.exp (-(c / t) * ‖y - x‖ ^ 2) := by
      simpa only [norm_sub_rev y x] using hbnd x y
    obtain ⟨hi, hb⟩ := integrable_norm_chartHeatGaussianBounded hc ht x hkm hp
    exact ⟨hi, by simpa only [hmass] using hb⟩
  · intro y
    have hkm : Measurable (fun x => (chartSourceFrozenHeatKernel A ψ χ t x y : ℂ)) :=
      hm.comp (show Measurable (fun x : ℂ => (x, y)) from by fun_prop)
    obtain ⟨hi, hb⟩ := integrable_norm_chartHeatGaussianBounded hc ht y hkm (fun x => hbnd x y)
    exact ⟨hi, by simpa only [hmass] using hb⟩

def chartSourceFrozenSchur (t : ℝ) (ht : 0 < t) :
    L2SchurKernel (volume : Measure ℂ) (volume : Measure ℂ) where
  kernel := fun x y => (chartSourceFrozenHeatKernel A ψ χ t x y : ℂ)
  measurable := measurable_chartSourceFrozenHeatKernel_slice A hA ψ χ ht
  rowConstant := chartSourceFrozenSchurConstant A hA hApos ψ χ hψ hχ
  columnConstant := chartSourceFrozenSchurConstant A hA hApos ψ χ hψ hχ
  rowConstant_nonneg := (chartSourceFrozenSchurConstant_pos A hA hApos ψ χ hψ hχ).le
  columnConstant_nonneg := (chartSourceFrozenSchurConstant_pos A hA hApos ψ χ hψ hχ).le
  row_integrable := fun x => ((chartSourceFrozenHeatKernel_row_column A hA hApos ψ χ hψ hχ ht).1 x).1.norm
  column_integrable := fun y => ((chartSourceFrozenHeatKernel_row_column A hA hApos ψ χ hψ hχ ht).2 y).1.norm
  row_bound := fun x => ((chartSourceFrozenHeatKernel_row_column A hA hApos ψ χ hψ hχ ht).1 x).2
  column_bound := fun y => ((chartSourceFrozenHeatKernel_row_column A hA hApos ψ χ hψ hχ ht).2 y).2

@[simp] theorem chartSourceFrozenSchur_kernel (t : ℝ) (ht : 0 < t) :
    (chartSourceFrozenSchur A hA hApos ψ χ hψ hχ t ht).kernel =
      fun x y => (chartSourceFrozenHeatKernel A ψ χ t x y : ℂ) := rfl

@[simp] theorem chartSourceFrozenSchur_rowConstant (t : ℝ) (ht : 0 < t) :
    (chartSourceFrozenSchur A hA hApos ψ χ hψ hχ t ht).rowConstant =
      chartSourceFrozenSchurConstant A hA hApos ψ χ hψ hχ := rfl

@[simp] theorem chartSourceFrozenSchur_columnConstant (t : ℝ) (ht : 0 < t) :
    (chartSourceFrozenSchur A hA hApos ψ χ hψ hχ t ht).columnConstant =
      chartSourceFrozenSchurConstant A hA hApos ψ χ hψ hχ := rfl

def chartSourceFrozenOperator (t : ℝ) (ht : 0 < t) :
    Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ) :=
  (chartSourceFrozenSchur A hA hApos ψ χ hψ hχ t ht).operator

theorem chartSourceFrozenOperator_norm_le (t : ℝ) (ht : 0 < t) :
    ‖chartSourceFrozenOperator A hA hApos ψ χ hψ hχ t ht‖ ≤
      chartSourceFrozenSchurConstant A hA hApos ψ χ hψ hχ := by
  have h := (chartSourceFrozenSchur A hA hApos ψ χ hψ hχ t ht).operator_norm_le
  change ‖chartSourceFrozenOperator A hA hApos ψ χ hψ hχ t ht‖ ≤
    Real.sqrt (chartSourceFrozenSchurConstant A hA hApos ψ χ hψ hχ *
      chartSourceFrozenSchurConstant A hA hApos ψ χ hψ hχ) at h
  rw [Real.sqrt_mul_self (chartSourceFrozenSchurConstant_pos A hA hApos ψ χ hψ hχ).le] at h
  exact h

theorem chartSourceFrozenOperator_ae_eq_integral (t : ℝ) (ht : 0 < t)
    (f : Lp ℂ 2 (volume : Measure ℂ)) :
    (chartSourceFrozenOperator A hA hApos ψ χ hψ hχ t ht f : ℂ → ℂ) =ᵐ[volume]
      fun x => ∫ y : ℂ, (chartSourceFrozenHeatKernel A ψ χ t x y : ℂ) * f y :=
  (chartSourceFrozenSchur A hA hApos ψ χ hψ hχ t ht).coeFn_toL2 f

def chartSourceFrozenOperatorTotal (t : ℝ) :
    Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ) :=
  if ht : 0 < t then chartSourceFrozenOperator A hA hApos ψ χ hψ hχ t ht else 0

@[simp] theorem chartSourceFrozenOperatorTotal_pos {t : ℝ} (ht : 0 < t) :
    chartSourceFrozenOperatorTotal A hA hApos ψ χ hψ hχ t =
      chartSourceFrozenOperator A hA hApos ψ χ hψ hχ t ht := dif_pos ht

end ArithCoh.Archimedean
