module

public import RequestProject.Archimedean.ChartHeatSecondFrozenJetBounds
public import RequestProject.Archimedean.ChartHeatGaussianKernelEnvelope

/-! Actual row, column, and supremum envelopes for the frozen second-
correction metric kernels, uniform over each compact diagonal disk. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric MeasureTheory
open scoped ContDiff

namespace ArithCoh.Archimedean

theorem measurable_chartHeatSecondFrozenKernel (A H : ℂ → ℝ) (x : ℂ) :
    Measurable (fun q : ℝ × ℂ × ℂ => chartHeatSecondFrozenKernel A H x q.1 q.2.1 q.2.2) := by
  unfold chartHeatSecondFrozenKernel
  fun_prop

theorem measurable_chartHeatSecondFrozenResidualJet (A H : ℂ → ℝ) (x : ℂ) :
    Measurable (fun q : ℝ × ℂ × ℂ => chartHeatSecondFrozenResidualJet A H x q.1 q.2.1 q.2.2) := by
  unfold chartHeatSecondFrozenResidualJet
  fun_prop

theorem exists_chartHeatSecondFrozenEnvelopes
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hApos : ∀ z ∈ Ω, 0 < A z)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ B ≥ 0, ∃ C ≥ 0, ∀ x ∈ closedBall z₀ R, ∀ T : ℝ,
      MeasureHeatKernelEnvelope (volume : Measure ℂ) (chartHeatSecondFrozenKernel A H x)
          (fun _ => B) T ∧
        MeasureHeatKernelEnvelope (volume : Measure ℂ) (chartHeatSecondFrozenResidualJet A H x)
          (fun t => C / Real.sqrt t) T := by
  obtain ⟨c, hc, B, hB, C, hC, hb⟩ :=
    exists_chartHeatSecondFrozenJetGaussianBounds hA hH hApos hHpos hKΩ
  let κ := 1 + Real.pi / c
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  refine ⟨κ * B, mul_nonneg hκ hB, κ * C, mul_nonneg hκ hC, ?_⟩
  intro x hx T
  have hQ := chartHeatGaussianPlaneKernelEnvelope (T := T) hc
    (measurable_chartHeatSecondFrozenKernel A H x)
    (fun t ht htT => hB)
    (fun t ht htT p q => (hb x hx t ht p q).1)
  have hJ := chartHeatGaussianPlaneKernelEnvelope (T := T) hc
    (measurable_chartHeatSecondFrozenResidualJet A H x)
    (show ∀ t, 0 < t → t ≤ T → 0 ≤ C / Real.sqrt t from
      fun t ht htT => div_nonneg hC (Real.sqrt_nonneg _))
    (show ∀ t, 0 < t → t ≤ T → ∀ p q,
        ‖chartHeatSecondFrozenResidualJet A H x t p q‖ ≤
          (C / Real.sqrt t) / t * Real.exp (-c * ‖p - q‖ ^ 2 / t) from by
      intro t ht htT p q
      calc
        _ ≤ C / (t * Real.sqrt t) * Real.exp (-c * ‖p - q‖ ^ 2 / t) :=
          (hb x hx t ht p q).2
        _ = _ := by rw [div_div, mul_comm (Real.sqrt t) t])
  refine ⟨hQ, ?_⟩
  simpa only [κ, div_eq_mul_inv, mul_assoc] using hJ

end ArithCoh.Archimedean
