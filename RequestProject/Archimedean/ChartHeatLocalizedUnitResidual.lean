module

public import RequestProject.Archimedean.ChartUnitResidualContinuity
public import RequestProject.Archimedean.ChartSourceFrozenHeatKernel

/-! Genuine source/target localization of the original unit residual.
Measurability uses chart smoothness and actual cutoff support, without any
assumption on metric values outside the chart. -/

@[expose] public noncomputable section

open TopologicalSpace Set MeasureTheory
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

def chartHeatLocalizedFirstKernel {Ω : Opens ℂ} (A : ℂ → ℝ)
    (ψ : 𝓓(Ω, ℝ)) (t : ℝ) (x y : ℂ) : ℂ :=
  if 0 < t then (chartSourceFrozenHeatKernel A ψ ψ t x y : ℂ) else 0

def chartHeatLocalizedUnitResidual {Ω : Opens ℂ} (A H : ℂ → ℝ)
    (ψ : 𝓓(Ω, ℝ)) (t : ℝ) (x y : ℂ) : ℂ :=
  if 0 < t then ((ψ x * ψ y : ℝ) : ℂ) *
    (((A y * H y : ℝ) : ℂ) * chartCutoffFrozenHeatResidual A H (fun _ => 1) t x y)
  else 0

theorem measurable_chartHeatLocalizedFirstKernel {Ω : Opens ℂ}
    (A : ℂ → ℝ) (hA : ContinuousOn A Ω) (ψ : 𝓓(Ω, ℝ)) :
    Measurable (fun p : ℝ × ℂ × ℂ => chartHeatLocalizedFirstKernel A ψ p.1 p.2.1 p.2.2) := by
  classical
  let AA := (Ω : Set ℂ).piecewise A (fun _ => 0)
  have hAA : Measurable AA :=
    hA.measurable_piecewise continuous_zero.continuousOn Ω.isOpen.measurableSet
  have hψ : Measurable ψ := ψ.contDiff.continuous.measurable
  have hm : Measurable (fun p : ℝ × ℂ × ℂ => if 0 < p.1 then
      ((ψ p.2.1 * ψ p.2.2 * chartFrozenHeatGaussian (AA p.2.2) p.1 (p.2.1-p.2.2) : ℝ) : ℂ)
      else 0) := by
    have hAy := hAA.comp (show Measurable (fun p : ℝ × ℂ × ℂ => p.2.2) from by fun_prop)
    unfold chartFrozenHeatGaussian
    apply Measurable.ite (measurableSet_lt measurable_const measurable_fst) _ measurable_const
    fun_prop
  convert hm using 1
  funext p
  by_cases ht : 0 < p.1
  · simp only [chartHeatLocalizedFirstKernel, if_pos ht, chartSourceFrozenHeatKernel]
    by_cases hy : p.2.2 ∈ Ω
    · have hAy : AA p.2.2 = A p.2.2 := by
        change (if p.2.2 ∈ Ω then A p.2.2 else 0) = A p.2.2
        exact if_pos hy
      rw [hAy]
    · have hy₀ : ψ p.2.2 = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hy (ψ.tsupport_subset h))
      simp only [hy₀, mul_zero, zero_mul, Complex.ofReal_zero]
  · simp only [chartHeatLocalizedFirstKernel, if_neg ht]

theorem measurable_chartHeatLocalizedUnitResidual {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ x ∈ Ω, 0 < A x) (hHpos : ∀ x ∈ Ω, 0 < H x)
    (ψ : 𝓓(Ω, ℝ)) :
    Measurable (fun p : ℝ × ℂ × ℂ => chartHeatLocalizedUnitResidual A H ψ p.1 p.2.1 p.2.2) := by
  classical
  let S : Set (ℝ × ℂ × ℂ) := Ioi 0 ×ˢ ((Ω : Set ℂ) ×ˢ (Ω : Set ℂ))
  let F : ℝ × ℂ × ℂ → ℂ := fun p => ((A p.2.2 * H p.2.2 : ℝ) : ℂ) *
    chartCutoffFrozenHeatResidual A H (fun _ => 1) p.1 p.2.1 p.2.2
  have hS : MeasurableSet S :=
    measurableSet_Ioi.prod (Ω.isOpen.measurableSet.prod Ω.isOpen.measurableSet)
  have hFm : Measurable (S.piecewise F (fun _ => 0)) :=
    (continuousOn_chartUnitResidualDensity A H hA hH hApos hHpos).measurable_piecewise
      continuous_zero.continuousOn hS
  have hψ : Measurable ψ := ψ.contDiff.continuous.measurable
  have hm : Measurable (fun p : ℝ × ℂ × ℂ =>
      ((ψ p.2.1 * ψ p.2.2 : ℝ) : ℂ) * S.piecewise F (fun _ => 0) p) := by
    exact (show Measurable (fun p : ℝ × ℂ × ℂ => ((ψ p.2.1 * ψ p.2.2 : ℝ) : ℂ)) from by
      fun_prop).mul hFm
  convert hm using 1
  funext p
  by_cases ht : 0 < p.1
  · simp only [chartHeatLocalizedUnitResidual, if_pos ht]
    by_cases hx : p.2.1 ∈ Ω
    · by_cases hy : p.2.2 ∈ Ω
      · have hpS : p ∈ S := ⟨ht, hx, hy⟩
        rw [Set.piecewise_eq_of_mem S F (fun _ => 0) hpS]
      · have hy₀ : ψ p.2.2 = 0 := image_eq_zero_of_notMem_tsupport
          (fun h => hy (ψ.tsupport_subset h))
        simp only [hy₀, mul_zero, Complex.ofReal_zero, zero_mul]
    · have hx₀ : ψ p.2.1 = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hx (ψ.tsupport_subset h))
      simp only [hx₀, zero_mul, Complex.ofReal_zero]
  · have hpS : p ∉ S := fun h => ht h.1
    rw [chartHeatLocalizedUnitResidual, if_neg ht,
      Set.piecewise_eq_of_notMem S F (fun _ => 0) hpS]
    simp only [mul_zero]

end ArithCoh.Archimedean
