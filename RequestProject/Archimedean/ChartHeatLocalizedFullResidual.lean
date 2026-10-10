module

public import RequestProject.Archimedean.ChartHeatCutoffCommutatorLocality
public import RequestProject.Archimedean.ChartHeatLocalizedUnitResidual
public import RequestProject.Archimedean.ChartComplexCutoff
public import RequestProject.Archimedean.ChartCompactResidualKernel

/-! The actual differential residual of the localized frozen kernel, and
its exact difference from the localized unit residual. The derivative
cutoff terms are preserved as the literal commutator density. -/

@[expose] public noncomputable section

open TopologicalSpace Set MeasureTheory
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

def chartHeatLocalizedFullResidual {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (t : ℝ) (x y : ℂ) : ℂ :=
  chartCompactResidualKernel A H hA hH hApos hHpos (postcompComplex ψ) (postcompComplex ψ) t x y

def chartHeatLocalizedCutoffCommutator {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (t : ℝ) (x y : ℂ) : ℂ :=
  chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ t x y -
    chartHeatLocalizedUnitResidual A H ψ t x y

theorem chartHeatLocalizedCutoffCommutator_eq_density {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) {t : ℝ} (ht : 0 < t) (x y : ℂ) :
    chartHeatLocalizedCutoffCommutator A H hA hH hApos hHpos ψ t x y =
      (ψ y : ℂ) * chartHeatCutoffCommutatorDensity A H (postcompComplex ψ) t x y := by
  unfold chartHeatLocalizedCutoffCommutator chartHeatLocalizedFullResidual
  rw [chartCompactResidualKernel_pos A H hA hH hApos hHpos _ _ ht]
  simp only [chartHeatLocalizedUnitResidual, if_pos ht, postcompComplex_apply,
    chartHeatCutoffCommutatorDensity]
  push_cast
  ring

theorem measurable_chartHeatLocalizedFullResidual {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) :
    Measurable (fun z : ℝ × ℂ × ℂ =>
      chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ z.1 z.2.1 z.2.2) :=
  measurable_chartCompactResidualKernel A H hA hH hApos hHpos (postcompComplex ψ) (postcompComplex ψ)

theorem measurable_chartHeatLocalizedCutoffCommutator {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) :
    Measurable (fun z : ℝ × ℂ × ℂ =>
      chartHeatLocalizedCutoffCommutator A H hA hH hApos hHpos ψ z.1 z.2.1 z.2.2) :=
  (measurable_chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ).sub
    (measurable_chartHeatLocalizedUnitResidual A H hA hH hApos hHpos ψ)

theorem chartHeatLocalizedCutoffCommutator_nonzero_distance {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) {x₀ : ℂ} {d : ℝ}
    (hflat : ∀ z ∈ Metric.ball x₀ d, ψ z = 1) {t : ℝ} (ht : 0 < t) (x y : ℂ)
    (hne : chartHeatLocalizedCutoffCommutator A H hA hH hApos hHpos ψ t x y ≠ 0) :
    d ≤ ‖x-x₀‖ := by
  rw [chartHeatLocalizedCutoffCommutator_eq_density A H hA hH hApos hHpos ψ ht x y] at hne
  apply chartHeatCutoffCommutatorDensity_nonzero_distance A H hH hApos hHpos
    (postcompComplex ψ) (fun z hz => by simp only [postcompComplex_apply, hflat z hz, Complex.ofReal_one])
    t x y
  exact (mul_ne_zero_iff.mp hne).2

theorem exists_chartHeatLocalizedFullResidualGaussianBound {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1) :
    ∃ c > 0, ∃ C > 0, ∀ t > 0, t ≤ 1 → ∀ x y : ℂ,
      ‖chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ t x y‖ ≤
        (C / Real.sqrt t) / t * Real.exp (-c * ‖x-y‖^2 / t) := by
  obtain ⟨B,hB,c,hc,hbound⟩ := exists_chartCompactResidualKernel_gaussian_bound
    A H hA hH hApos hHpos (postcompComplex ψ) (postcompComplex ψ)
    (fun z => by simpa only [postcompComplex_norm] using hψ z)
  refine ⟨c,hc,2*B*c/Real.pi,by positivity,?_⟩
  intro t ht ht1 x y
  have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsqrt1 : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht1
  have hinv : 1 ≤ 1 / Real.sqrt t := (le_div_iff₀ hsqrt).mpr (by simpa only [one_mul] using hsqrt1)
  have htime : 1 + 1 / Real.sqrt t ≤ 2 / Real.sqrt t := by
    have he : 2 / Real.sqrt t = 1 / Real.sqrt t + 1 / Real.sqrt t := by ring
    rw [he]
    linarith only [hinv]
  calc
    _ ≤ B*(1+1/Real.sqrt t)*chartFrozenHeatGaussian c t (x-y) := hbound t ht x y
    _ ≤ B*(2/Real.sqrt t)*chartFrozenHeatGaussian c t (x-y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htime hB.le)
        (chartFrozenHeatGaussian_nonneg hc ht (x-y))
    _ = _ := by
      unfold chartFrozenHeatGaussian
      have he : -(c/t)*‖x-y‖^2 = -c*‖x-y‖^2/t := by ring
      rw [he]
      ring

end ArithCoh.Archimedean
