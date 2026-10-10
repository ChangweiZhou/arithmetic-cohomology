module

public import RequestProject.Archimedean.ChartCompactResidualKernel
public import RequestProject.Archimedean.ChartHeatGaussianKernelEnvelope
public import RequestProject.Archimedean.HeatKernelSchurOperator

/-! The actual compact residual is a genuine plane L2 Schur kernel. Its
constants are chosen from the derived compact-metric Gaussian bound, and
both row and column masses retain the normalized Gaussian's exact mass. -/

@[expose] public noncomputable section

open Set MeasureTheory TopologicalSpace
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ}
  (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
  (hApos : ∀ x ∈ Ω, 0 < A x) (hHpos : ∀ x ∈ Ω, 0 < H x)
  (θ χ : 𝓓(Ω, ℂ)) (hχ : ∀ y, ‖χ y‖ ≤ 1)

def chartCompactResidualSchurConstant : ℝ :=
  (exists_chartCompactResidualKernel_gaussian_bound A H hA hH hApos hHpos θ χ hχ).choose

theorem chartCompactResidualSchurConstant_pos :
    0 < chartCompactResidualSchurConstant A H hA hH hApos hHpos θ χ hχ :=
  (exists_chartCompactResidualKernel_gaussian_bound A H hA hH hApos hHpos θ χ hχ).choose_spec.1

def chartCompactResidualGaussianRate : ℝ :=
  (exists_chartCompactResidualKernel_gaussian_bound A H hA hH hApos hHpos θ χ hχ).choose_spec.2.choose

theorem chartCompactResidualGaussianRate_pos :
    0 < chartCompactResidualGaussianRate A H hA hH hApos hHpos θ χ hχ :=
  (exists_chartCompactResidualKernel_gaussian_bound A H hA hH hApos hHpos θ χ hχ).choose_spec.2.choose_spec.1

theorem chartCompactResidualKernel_gaussian_bound {t : ℝ} (ht : 0 < t) (x y : ℂ) :
    ‖chartCompactResidualKernel A H hA hH hApos hHpos θ χ t x y‖ ≤
      chartCompactResidualSchurConstant A H hA hH hApos hHpos θ χ hχ *
        (1 + 1 / Real.sqrt t) *
          chartFrozenHeatGaussian
            (chartCompactResidualGaussianRate A H hA hH hApos hHpos θ χ hχ) t (x - y) :=
  (exists_chartCompactResidualKernel_gaussian_bound A H hA hH hApos hHpos θ χ hχ).choose_spec.2.choose_spec.2
    t ht x y

theorem chartCompactResidualKernel_row_column {t : ℝ} (ht : 0 < t) :
    (∀ x, Integrable (fun y => chartCompactResidualKernel A H hA hH hApos hHpos θ χ t x y) ∧
      (∫ y : ℂ, ‖chartCompactResidualKernel A H hA hH hApos hHpos θ χ t x y‖) ≤
        chartCompactResidualSchurConstant A H hA hH hApos hHpos θ χ hχ * (1 + 1 / Real.sqrt t)) ∧
    (∀ y, Integrable (fun x => chartCompactResidualKernel A H hA hH hApos hHpos θ χ t x y) ∧
      (∫ x : ℂ, ‖chartCompactResidualKernel A H hA hH hApos hHpos θ χ t x y‖) ≤
        chartCompactResidualSchurConstant A H hA hH hApos hHpos θ χ hχ * (1 + 1 / Real.sqrt t)) := by
  let B := chartCompactResidualSchurConstant A H hA hH hApos hHpos θ χ hχ
  let c := chartCompactResidualGaussianRate A H hA hH hApos hHpos θ χ hχ
  let b := B * (1 + 1 / Real.sqrt t) * c / Real.pi
  have hc : 0 < c := chartCompactResidualGaussianRate_pos A H hA hH hApos hHpos θ χ hχ
  have hm := measurable_chartCompactResidualKernel A H hA hH hApos hHpos θ χ
  have hmass : (Real.pi / c) * b = B * (1 + 1 / Real.sqrt t) := by
    dsimp [b]
    field_simp [hc.ne', Real.pi_ne_zero] <;> ring
  have hbnd (x y : ℂ) :
      ‖chartCompactResidualKernel A H hA hH hApos hHpos θ χ t x y‖ ≤
        b / t * Real.exp (-(c / t) * ‖x - y‖ ^ 2) := by
    have h := chartCompactResidualKernel_gaussian_bound A H hA hH hApos hHpos θ χ hχ ht x y
    change ‖_‖ ≤ B * (1 + 1 / Real.sqrt t) * chartFrozenHeatGaussian c t (x - y) at h
    convert h using 1
    unfold chartFrozenHeatGaussian
    dsimp [b]
    field_simp [ht.ne', Real.pi_ne_zero] <;> ring
  constructor
  · intro x
    have hkm : Measurable (fun y => chartCompactResidualKernel A H hA hH hApos hHpos θ χ t x y) :=
      hm.comp (show Measurable (fun y : ℂ => (t, x, y)) from by fun_prop)
    have hp (y : ℂ) : ‖chartCompactResidualKernel A H hA hH hApos hHpos θ χ t x y‖ ≤
        b / t * Real.exp (-(c / t) * ‖y - x‖ ^ 2) := by
      simpa only [norm_sub_rev y x] using hbnd x y
    obtain ⟨hi, hb⟩ := integrable_norm_chartHeatGaussianBounded hc ht x hkm hp
    exact ⟨hi, by simpa only [hmass] using hb⟩
  · intro y
    have hkm : Measurable (fun x => chartCompactResidualKernel A H hA hH hApos hHpos θ χ t x y) :=
      hm.comp (show Measurable (fun x : ℂ => (t, x, y)) from by fun_prop)
    obtain ⟨hi, hb⟩ := integrable_norm_chartHeatGaussianBounded hc ht y hkm (fun x => hbnd x y)
    exact ⟨hi, by simpa only [hmass] using hb⟩

def chartCompactResidualSchur (t : ℝ) (ht : 0 < t) :
    L2SchurKernel (volume : Measure ℂ) (volume : Measure ℂ) where
  kernel := chartCompactResidualKernel A H hA hH hApos hHpos θ χ t
  measurable := (measurable_chartCompactResidualKernel A H hA hH hApos hHpos θ χ).comp
    (show Measurable (fun p : ℂ × ℂ => (t, p.1, p.2)) from by fun_prop)
  rowConstant := chartCompactResidualSchurConstant A H hA hH hApos hHpos θ χ hχ * (1 + 1 / Real.sqrt t)
  columnConstant := chartCompactResidualSchurConstant A H hA hH hApos hHpos θ χ hχ * (1 + 1 / Real.sqrt t)
  rowConstant_nonneg := mul_nonneg
    (chartCompactResidualSchurConstant_pos A H hA hH hApos hHpos θ χ hχ).le (by positivity)
  columnConstant_nonneg := mul_nonneg
    (chartCompactResidualSchurConstant_pos A H hA hH hApos hHpos θ χ hχ).le (by positivity)
  row_integrable := fun x =>
    ((chartCompactResidualKernel_row_column A H hA hH hApos hHpos θ χ hχ ht).1 x).1.norm
  column_integrable := fun y =>
    ((chartCompactResidualKernel_row_column A H hA hH hApos hHpos θ χ hχ ht).2 y).1.norm
  row_bound := fun x =>
    ((chartCompactResidualKernel_row_column A H hA hH hApos hHpos θ χ hχ ht).1 x).2
  column_bound := fun y =>
    ((chartCompactResidualKernel_row_column A H hA hH hApos hHpos θ χ hχ ht).2 y).2

@[simp] theorem chartCompactResidualSchur_kernel (t : ℝ) (ht : 0 < t) :
    (chartCompactResidualSchur A H hA hH hApos hHpos θ χ hχ t ht).kernel =
      chartCompactResidualKernel A H hA hH hApos hHpos θ χ t := rfl

@[simp] theorem chartCompactResidualSchur_rowConstant (t : ℝ) (ht : 0 < t) :
    (chartCompactResidualSchur A H hA hH hApos hHpos θ χ hχ t ht).rowConstant =
      chartCompactResidualSchurConstant A H hA hH hApos hHpos θ χ hχ * (1 + 1 / Real.sqrt t) := rfl

@[simp] theorem chartCompactResidualSchur_columnConstant (t : ℝ) (ht : 0 < t) :
    (chartCompactResidualSchur A H hA hH hApos hHpos θ χ hχ t ht).columnConstant =
      chartCompactResidualSchurConstant A H hA hH hApos hHpos θ χ hχ * (1 + 1 / Real.sqrt t) := rfl

def chartCompactResidualOperator (t : ℝ) (ht : 0 < t) :
    Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ) :=
  (chartCompactResidualSchur A H hA hH hApos hHpos θ χ hχ t ht).operator

theorem chartCompactResidualOperator_norm_le (t : ℝ) (ht : 0 < t) :
    ‖chartCompactResidualOperator A H hA hH hApos hHpos θ χ hχ t ht‖ ≤
      chartCompactResidualSchurConstant A H hA hH hApos hHpos θ χ hχ * (1 + 1 / Real.sqrt t) := by
  have h := (chartCompactResidualSchur A H hA hH hApos hHpos θ χ hχ t ht).operator_norm_le
  change ‖chartCompactResidualOperator A H hA hH hApos hHpos θ χ hχ t ht‖ ≤
    Real.sqrt ((chartCompactResidualSchurConstant A H hA hH hApos hHpos θ χ hχ * (1 + 1 / Real.sqrt t)) *
      (chartCompactResidualSchurConstant A H hA hH hApos hHpos θ χ hχ * (1 + 1 / Real.sqrt t))) at h
  rw [Real.sqrt_mul_self (mul_nonneg
    (chartCompactResidualSchurConstant_pos A H hA hH hApos hHpos θ χ hχ).le (by positivity))] at h
  exact h

theorem chartCompactResidualOperator_norm_le_halfPower {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖chartCompactResidualOperator A H hA hH hApos hHpos θ χ hχ t ht‖ ≤
      2 * chartCompactResidualSchurConstant A H hA hH hApos hHpos θ χ hχ / Real.sqrt t := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hs1 : Real.sqrt t ≤ 1 := (Real.sqrt_le_one).2 ht1
  have hi : 1 ≤ 1 / Real.sqrt t := (le_div_iff₀ hs).2 (by simpa using hs1)
  calc
    _ ≤ chartCompactResidualSchurConstant A H hA hH hApos hHpos θ χ hχ * (1 + 1 / Real.sqrt t) :=
      chartCompactResidualOperator_norm_le A H hA hH hApos hHpos θ χ hχ t ht
    _ ≤ chartCompactResidualSchurConstant A H hA hH hApos hHpos θ χ hχ *
        (1 / Real.sqrt t + 1 / Real.sqrt t) :=
      mul_le_mul_of_nonneg_left (add_le_add hi le_rfl)
        (chartCompactResidualSchurConstant_pos A H hA hH hApos hHpos θ χ hχ).le
    _ = _ := by ring

theorem chartCompactResidualOperator_ae_eq_integral (t : ℝ) (ht : 0 < t)
    (f : Lp ℂ 2 (volume : Measure ℂ)) :
    (chartCompactResidualOperator A H hA hH hApos hHpos θ χ hχ t ht f : ℂ → ℂ) =ᵐ[volume]
      fun x => ∫ y : ℂ, chartCompactResidualKernel A H hA hH hApos hHpos θ χ t x y * f y :=
  (chartCompactResidualSchur A H hA hH hApos hHpos θ χ hχ t ht).coeFn_toL2 f

end ArithCoh.Archimedean
