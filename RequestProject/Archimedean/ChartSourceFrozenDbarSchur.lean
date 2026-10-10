module

public import RequestProject.Archimedean.ChartSourceFrozenDbarBound
public import RequestProject.Archimedean.ChartSourceFrozenDbarKernelContinuity
public import RequestProject.Archimedean.ChartHeatGaussianKernelEnvelope
public import RequestProject.Archimedean.HeatKernelSchurOperator

/-! The literal dbar columns define a bounded plane-L2 Schur operator.
The row and column constants are constructed from the actual Gaussian
estimate, preserving its integrable half-power time profile. This source
uses the accepted residual-Schur argument with the actual derivative kernel;
fresh Lean validation is required. -/

@[expose] public noncomputable section

open Set MeasureTheory TopologicalSpace
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ}
  (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
  (hApos : ∀ x ∈ Ω, 0 < A x) (hHpos : ∀ x ∈ Ω, 0 < H x)
  (θ χ : 𝓓(Ω, ℂ)) (hχ : ∀ y, ‖χ y‖ ≤ 1)

def chartSourceFrozenDbarSchurConstant : ℝ :=
  (exists_chartSourceFrozenHeatColumn_dbar_gaussian_bound A H hA hH hApos hHpos θ χ hχ).choose

theorem chartSourceFrozenDbarSchurConstant_pos :
    0 < chartSourceFrozenDbarSchurConstant A H hA hH hApos hHpos θ χ hχ :=
  (exists_chartSourceFrozenHeatColumn_dbar_gaussian_bound A H hA hH hApos hHpos θ χ hχ).choose_spec.1

def chartSourceFrozenDbarGaussianRate : ℝ :=
  (exists_chartSourceFrozenHeatColumn_dbar_gaussian_bound A H hA hH hApos hHpos θ χ hχ).choose_spec.2.choose

theorem chartSourceFrozenDbarGaussianRate_pos :
    0 < chartSourceFrozenDbarGaussianRate A H hA hH hApos hHpos θ χ hχ :=
  (exists_chartSourceFrozenHeatColumn_dbar_gaussian_bound A H hA hH hApos hHpos θ χ hχ).choose_spec.2.choose_spec.1

theorem chartSourceFrozenDbarKernel_gaussian_bound {t : ℝ} (ht : 0 < t) (x y : ℂ) :
    ‖chartSourceFrozenDbarKernel A H θ χ t x y‖ ≤
      chartSourceFrozenDbarSchurConstant A H hA hH hApos hHpos θ χ hχ *
        (1 + 1 / Real.sqrt t) *
          chartFrozenHeatGaussian
            (chartSourceFrozenDbarGaussianRate A H hA hH hApos hHpos θ χ hχ) t (x - y) :=
  (exists_chartSourceFrozenHeatColumn_dbar_gaussian_bound A H hA hH hApos hHpos θ χ hχ).choose_spec.2.choose_spec.2
    t ht x y

private theorem sourceFrozenDbar_row_column_of_gaussian
    (K : ℂ → ℂ → ℂ) {B c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hK : Measurable (fun p : ℂ × ℂ => K p.1 p.2))
    (hbound : ∀ x y, ‖K x y‖ ≤ B * chartFrozenHeatGaussian c t (x - y)) :
    (∀ x, Integrable (K x) ∧ (∫ y : ℂ, ‖K x y‖) ≤ B) ∧
      (∀ y, Integrable (fun x => K x y) ∧ (∫ x : ℂ, ‖K x y‖) ≤ B) := by
  let b := B * c / Real.pi
  have hmass : (Real.pi / c) * b = B := by
    dsimp [b]
    field_simp [hc.ne', Real.pi_ne_zero] <;> ring
  have hbnd (x y : ℂ) : ‖K x y‖ ≤
      b / t * Real.exp (-(c / t) * ‖x - y‖ ^ 2) := by
    convert hbound x y using 1
    unfold chartFrozenHeatGaussian
    dsimp [b]
    field_simp [ht.ne', Real.pi_ne_zero] <;> ring
  constructor
  · intro x
    have hkm : Measurable (K x) := hK.comp (measurable_const.prodMk measurable_id)
    have hp (y : ℂ) : ‖K x y‖ ≤ b / t * Real.exp (-(c / t) * ‖y - x‖ ^ 2) := by
      simpa only [norm_sub_rev y x] using hbnd x y
    obtain ⟨hi, hb⟩ := integrable_norm_chartHeatGaussianBounded hc ht x hkm hp
    exact ⟨hi, by simpa only [hmass] using hb⟩
  · intro y
    have hkm : Measurable (fun x => K x y) := hK.comp (measurable_id.prodMk measurable_const)
    obtain ⟨hi, hb⟩ := integrable_norm_chartHeatGaussianBounded hc ht y hkm (fun x => hbnd x y)
    exact ⟨hi, by simpa only [hmass] using hb⟩

theorem chartSourceFrozenDbarKernel_row_column {t : ℝ} (ht : 0 < t) :
    (∀ x, Integrable (fun y => chartSourceFrozenDbarKernel A H θ χ t x y) ∧
      (∫ y : ℂ, ‖chartSourceFrozenDbarKernel A H θ χ t x y‖) ≤
        chartSourceFrozenDbarSchurConstant A H hA hH hApos hHpos θ χ hχ * (1 + 1 / Real.sqrt t)) ∧
    (∀ y, Integrable (fun x => chartSourceFrozenDbarKernel A H θ χ t x y) ∧
      (∫ x : ℂ, ‖chartSourceFrozenDbarKernel A H θ χ t x y‖) ≤
        chartSourceFrozenDbarSchurConstant A H hA hH hApos hHpos θ χ hχ * (1 + 1 / Real.sqrt t)) := by
  exact sourceFrozenDbar_row_column_of_gaussian (chartSourceFrozenDbarKernel A H θ χ t)
    (chartSourceFrozenDbarGaussianRate_pos A H hA hH hApos hHpos θ χ hχ) ht
    (continuous_chartSourceFrozenDbarKernel_slice A H hA hApos hHpos θ χ ht).measurable
    (chartSourceFrozenDbarKernel_gaussian_bound A H hA hH hApos hHpos θ χ hχ ht)

def chartSourceFrozenDbarSchur (t : ℝ) (ht : 0 < t) :
    L2SchurKernel (volume : Measure ℂ) (volume : Measure ℂ) where
  kernel := chartSourceFrozenDbarKernel A H θ χ t
  measurable := (continuous_chartSourceFrozenDbarKernel_slice A H hA hApos hHpos θ χ ht).measurable
  rowConstant := chartSourceFrozenDbarSchurConstant A H hA hH hApos hHpos θ χ hχ * (1 + 1 / Real.sqrt t)
  columnConstant := chartSourceFrozenDbarSchurConstant A H hA hH hApos hHpos θ χ hχ * (1 + 1 / Real.sqrt t)
  rowConstant_nonneg := mul_nonneg
    (chartSourceFrozenDbarSchurConstant_pos A H hA hH hApos hHpos θ χ hχ).le (by positivity)
  columnConstant_nonneg := mul_nonneg
    (chartSourceFrozenDbarSchurConstant_pos A H hA hH hApos hHpos θ χ hχ).le (by positivity)
  row_integrable := fun x =>
    ((chartSourceFrozenDbarKernel_row_column A H hA hH hApos hHpos θ χ hχ ht).1 x).1.norm
  column_integrable := fun y =>
    ((chartSourceFrozenDbarKernel_row_column A H hA hH hApos hHpos θ χ hχ ht).2 y).1.norm
  row_bound := fun x =>
    ((chartSourceFrozenDbarKernel_row_column A H hA hH hApos hHpos θ χ hχ ht).1 x).2
  column_bound := fun y =>
    ((chartSourceFrozenDbarKernel_row_column A H hA hH hApos hHpos θ χ hχ ht).2 y).2

@[simp] theorem chartSourceFrozenDbarSchur_kernel (t : ℝ) (ht : 0 < t) :
    (chartSourceFrozenDbarSchur A H hA hH hApos hHpos θ χ hχ t ht).kernel =
      chartSourceFrozenDbarKernel A H θ χ t := rfl

@[simp] theorem chartSourceFrozenDbarSchur_rowConstant (t : ℝ) (ht : 0 < t) :
    (chartSourceFrozenDbarSchur A H hA hH hApos hHpos θ χ hχ t ht).rowConstant =
      chartSourceFrozenDbarSchurConstant A H hA hH hApos hHpos θ χ hχ * (1 + 1 / Real.sqrt t) := rfl

@[simp] theorem chartSourceFrozenDbarSchur_columnConstant (t : ℝ) (ht : 0 < t) :
    (chartSourceFrozenDbarSchur A H hA hH hApos hHpos θ χ hχ t ht).columnConstant =
      chartSourceFrozenDbarSchurConstant A H hA hH hApos hHpos θ χ hχ * (1 + 1 / Real.sqrt t) := rfl

def chartSourceFrozenDbarOperator (t : ℝ) (ht : 0 < t) :
    Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ) :=
  (chartSourceFrozenDbarSchur A H hA hH hApos hHpos θ χ hχ t ht).operator

theorem chartSourceFrozenDbarOperator_norm_le (t : ℝ) (ht : 0 < t) :
    ‖chartSourceFrozenDbarOperator A H hA hH hApos hHpos θ χ hχ t ht‖ ≤
      chartSourceFrozenDbarSchurConstant A H hA hH hApos hHpos θ χ hχ * (1 + 1 / Real.sqrt t) := by
  have h := (chartSourceFrozenDbarSchur A H hA hH hApos hHpos θ χ hχ t ht).operator_norm_le
  change ‖chartSourceFrozenDbarOperator A H hA hH hApos hHpos θ χ hχ t ht‖ ≤
    Real.sqrt ((chartSourceFrozenDbarSchurConstant A H hA hH hApos hHpos θ χ hχ * (1 + 1 / Real.sqrt t)) *
      (chartSourceFrozenDbarSchurConstant A H hA hH hApos hHpos θ χ hχ * (1 + 1 / Real.sqrt t))) at h
  rw [Real.sqrt_mul_self (mul_nonneg
    (chartSourceFrozenDbarSchurConstant_pos A H hA hH hApos hHpos θ χ hχ).le (by positivity))] at h
  exact h

theorem chartSourceFrozenDbarOperator_norm_le_halfPower {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖chartSourceFrozenDbarOperator A H hA hH hApos hHpos θ χ hχ t ht‖ ≤
      2 * chartSourceFrozenDbarSchurConstant A H hA hH hApos hHpos θ χ hχ / Real.sqrt t := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hs1 : Real.sqrt t ≤ 1 := (Real.sqrt_le_one).2 ht1
  have hi : 1 ≤ 1 / Real.sqrt t := (le_div_iff₀ hs).2 (by simpa using hs1)
  calc
    _ ≤ chartSourceFrozenDbarSchurConstant A H hA hH hApos hHpos θ χ hχ * (1 + 1 / Real.sqrt t) :=
      chartSourceFrozenDbarOperator_norm_le A H hA hH hApos hHpos θ χ hχ t ht
    _ ≤ chartSourceFrozenDbarSchurConstant A H hA hH hApos hHpos θ χ hχ *
        (1 / Real.sqrt t + 1 / Real.sqrt t) :=
      mul_le_mul_of_nonneg_left (add_le_add hi le_rfl)
        (chartSourceFrozenDbarSchurConstant_pos A H hA hH hApos hHpos θ χ hχ).le
    _ = _ := by ring

theorem chartSourceFrozenDbarOperator_ae_eq_integral (t : ℝ) (ht : 0 < t)
    (f : Lp ℂ 2 (volume : Measure ℂ)) :
    (chartSourceFrozenDbarOperator A H hA hH hApos hHpos θ χ hχ t ht f : ℂ → ℂ) =ᵐ[volume]
      fun x => ∫ y : ℂ, chartSourceFrozenDbarKernel A H θ χ t x y * f y :=
  (chartSourceFrozenDbarSchur A H hA hH hApos hHpos θ χ hχ t ht).coeFn_toL2 f

end ArithCoh.Archimedean
