module

public import RequestProject.Archimedean.ChartHeatSecondDensityRemainder

/-! The cutoff second-correction error is jointly measurable from genuine
chart smoothness. No measurability of metric values outside the chart is used. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric MeasureTheory
open scoped ContDiff

namespace ArithCoh.Archimedean

def chartHeatSecondCutoffError (A H : ℂ → ℝ) (x : ℂ) (ε : ℝ)
    (γ : (ℝ × ℝ) × (ℂ × ℂ) → ℂ) (z : (ℝ × ℝ) × (ℂ × ℂ)) : ℂ :=
  if z.1.2 < z.1.1 then γ z *
    (chartHeatSecondRescaledMetricDensity A H x ε (1-z.1.1) (z.1.1-z.1.2) z.1.2 z.2.1 z.2.2 -
      chartHeatSecondFrozenMetricDensity A H x (1-z.1.1) (z.1.1-z.1.2) z.1.2 z.2.1 z.2.2)
  else 0

theorem chartHeatSecondUnitProductMeasure_ae_times :
    ∀ᵐ z : (ℝ × ℝ) × (ℂ × ℂ) ∂chartHeatSecondUnitProductMeasure,
      z.1.1 ∈ Ioo (0 : ℝ) 1 ∧ z.1.2 ∈ Ioo (0 : ℝ) 1 := by
  have h : ∀ᵐ v : ℝ × ℝ ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod
      (volume.restrict (Ioo (0 : ℝ) 1)), v.1 ∈ Ioo (0 : ℝ) 1 ∧ v.2 ∈ Ioo (0 : ℝ) 1 := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  exact Measure.quasiMeasurePreserving_fst.ae h

theorem measurable_chartHeatSecondFrozenMetricDensity (A H : ℂ → ℝ) (x : ℂ) :
    Measurable (fun z : (ℝ × ℝ) × (ℂ × ℂ) =>
      chartHeatSecondFrozenMetricDensity A H x (1-z.1.1) (z.1.1-z.1.2) z.1.2 z.2.1 z.2.2) := by
  unfold chartHeatSecondFrozenMetricDensity chartHeatSecondFrozenNumerator
    chartHeatSecondLinearAmplitude chartHeatSecondGaussianEnergy
  fun_prop

theorem aestronglyMeasurable_chartHeatSecondCutoffError
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hA : ContinuousOn A Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hHpos : ∀ z ∈ Ω, 0 < H z)
    {x : ℂ} (hx : x ∈ Ω) (ε : ℝ) {γ : (ℝ × ℝ) × (ℂ × ℂ) → ℂ}
    (hγ : AEStronglyMeasurable γ chartHeatSecondUnitProductMeasure)
    (hsupport : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) s, ∀ p q : ℂ,
      γ ((s,r),(p,q)) ≠ 0 → x + ε • p ∈ Ω ∧ x + ε • q ∈ Ω) :
    AEStronglyMeasurable (chartHeatSecondCutoffError A H x ε γ)
      chartHeatSecondUnitProductMeasure := by
  classical
  let AA := (Ω : Set ℂ).piecewise A (fun _ => 0)
  let DD := (Ω : Set ℂ).piecewise (chartHeatLogMetricDerivative H) (fun _ => 0)
  have hAA : Measurable AA :=
    hA.measurable_piecewise continuous_zero.continuousOn Ω.isOpen.measurableSet
  have hDc : ContinuousOn (chartHeatLogMetricDerivative H) Ω := fun z hz =>
    (contDiffAt_chartHeatLogMetricDerivative
      (hH.contDiffAt (Ω.isOpen.mem_nhds hz)) (hHpos z hz).ne').continuousAt.continuousWithinAt
  have hDD : Measurable DD :=
    hDc.measurable_piecewise continuous_zero.continuousOn Ω.isOpen.measurableSet
  let B : ℝ × ℂ × ℂ → ℂ := fun z =>
    (((AA (x + ε • z.2.1) - AA (x + ε • z.2.2)) / ε : ℝ) : ℂ) *
        ((-(1 / z.1) + AA (x + ε • z.2.2) * (‖z.2.1-z.2.2‖ ^ 2 / z.1 ^ 2) : ℝ) : ℂ) +
      ((AA (x + ε • z.2.2) * (1 / z.1) : ℝ) : ℂ) * DD (x + ε • z.2.1) * (z.2.1-z.2.2)
  have hB : Measurable B := by
    dsimp only [B]
    fun_prop
  let N : (ℝ × ℝ) × (ℂ × ℂ) → ℂ := fun z =>
    (((Real.pi ^ 3 * H x * (1-z.1.1) * (z.1.1-z.1.2) * z.1.2)⁻¹ : ℝ) : ℂ) *
      (B (z.1.1-z.1.2,z.2.1,z.2.2) * B (z.1.2,z.2.2,0) *
        (Real.exp (-(AA (x + ε • z.2.1) * (‖z.2.1‖ ^ 2 / (1-z.1.1)) +
          AA (x + ε • z.2.2) * (‖z.2.1-z.2.2‖ ^ 2 / (z.1.1-z.1.2)) +
          A x * (‖z.2.2‖ ^ 2 / z.1.2))) : ℂ))
  have hN : Measurable N := by
    dsimp only [N]
    fun_prop
  let F : (ℝ × ℝ) × (ℂ × ℂ) → ℂ := fun z =>
    chartHeatSecondFrozenMetricDensity A H x (1-z.1.1) (z.1.1-z.1.2) z.1.2 z.2.1 z.2.2
  have hF : Measurable F := measurable_chartHeatSecondFrozenMetricDensity A H x
  have hmask : Measurable (fun z : (ℝ × ℝ) × (ℂ × ℂ) =>
      if z.1.2 < z.1.1 then N z - F z else 0) :=
    Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (hN.sub hF) measurable_const
  apply (hγ.mul hmask.aestronglyMeasurable).congr
  filter_upwards [chartHeatSecondUnitProductMeasure_ae_times] with z hz
  rcases z with ⟨⟨s,r⟩,⟨p,q⟩⟩
  change γ ((s,r),(p,q)) *
      (if r < s then N ((s,r),(p,q)) - F ((s,r),(p,q)) else 0) =
    chartHeatSecondCutoffError A H x ε γ ((s,r),(p,q))
  by_cases hrs : r < s
  · simp only [chartHeatSecondCutoffError, if_pos hrs]
    by_cases hzero : γ ((s,r),(p,q)) = 0
    · simp only [hzero, zero_mul]
    · obtain ⟨hpΩ, hqΩ⟩ := hsupport s hz.1 r ⟨hz.2.1,hrs⟩ p q hzero
      have hAp : AA (x + ε • p) = A (x + ε • p) := Set.piecewise_eq_of_mem _ _ _ hpΩ
      have hAq : AA (x + ε • q) = A (x + ε • q) := Set.piecewise_eq_of_mem _ _ _ hqΩ
      have hAx : AA x = A x := Set.piecewise_eq_of_mem _ _ _ hx
      have hDp : DD (x + ε • p) = chartHeatLogMetricDerivative H (x + ε • p) :=
        Set.piecewise_eq_of_mem _ _ _ hpΩ
      have hDq : DD (x + ε • q) = chartHeatLogMetricDerivative H (x + ε • q) :=
        Set.piecewise_eq_of_mem _ _ _ hqΩ
      dsimp only [N, B, F, chartHeatSecondRescaledMetricDensity,
        chartHeatSecondRescaledNumerator, chartHeatSecondRescaledAmplitude,
        chartHeatSecondMetricExponential]
      simp only [smul_zero, add_zero, hAp, hAq, hAx, hDp, hDq]
  · simp only [chartHeatSecondCutoffError, if_neg hrs, mul_zero]

end ArithCoh.Archimedean
