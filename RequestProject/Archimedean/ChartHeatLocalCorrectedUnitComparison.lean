module

public import RequestProject.Archimedean.ChartHeatLocalFullVolterraTail
public import RequestProject.Archimedean.ChartHeatNestedDiskCutoffCommutatorComparison
public import RequestProject.Archimedean.ChartHeatDiskUnitKernelIdentification
public import RequestProject.Archimedean.ChartHeatPositiveMetricBounds

/-! The actual infinite local Volterra kernel, normalized to the original
weighted measure, differs from the computed retained unit expression by
O(sqrt(t)). Both the infinite tail and the cutoff errors are derived. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric MeasureTheory
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

def chartHeatLocalCorrectedDiagonal {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (t : ℝ) (x : ℂ) : ℂ :=
  (((A x * H x : ℝ) : ℂ)⁻¹) *
    measureHeatCorrectedKernel (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
      (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ) t x x

theorem exists_chartHeatLocalCorrectedUnitComparison {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1)
    {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {d : ℝ} (hd : 0 < d)
    (hflat : ∀ x ∈ K, ∀ z ∈ ball x d, ψ z = 1) :
    ∃ τ > 0, τ ≤ 1 ∧ ∃ C ≥ 0, ∀ x ∈ K, ∀ t > 0, t ≤ τ →
      ‖chartHeatLocalCorrectedDiagonal A H hA hH hApos hHpos ψ t x -
        chartHeatRetainedUnitDiagonal A H ψ t x‖ ≤ C * Real.sqrt t := by
  obtain ⟨τ,hτ,hτ1,M,hM,htail⟩ :=
    exists_chartHeatLocalFullVolterraTailBound A H hA hH hApos hHpos ψ hψ
  obtain ⟨N,hN,hcompare⟩ :=
    exists_chartHeatRetainedFullUnitComparisonBound A H hA hH hApos hHpos ψ hψ hd
  obtain ⟨a,ha,b,hab,hweights⟩ := exists_positive_chart_weight_bounds
    (hA.continuousOn.mul hH.continuousOn)
    (fun x hx => mul_pos (hApos x hx) (hHpos x hx)) hK hKΩ
  refine ⟨τ,hτ,hτ1,(M+N)/a,by positivity,?_⟩
  intro x hx t ht htτ
  have ht1 : t ≤ 1 := htτ.trans hτ1
  have hψx : ψ x = 1 := hflat x hx x (mem_ball_self hd)
  have hw : ‖(((A x*H x : ℝ) : ℂ)⁻¹)‖ ≤ a⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (hApos x (hKΩ hx)) (hHpos x (hKΩ hx)))]
    simpa only [one_div] using one_div_le_one_div_of_le ha (hweights x hx).1
  have hraw := (norm_sub_le_norm_sub_add_norm_sub
    (measureHeatCorrectedKernel (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
      (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ) t x x)
    (chartHeatLocalizedFirstKernel A ψ t x x -
      measureHeatConvolution (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
        (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ) t x x +
      measureHeatConvolution (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
        (measureHeatConvolution (volume : Measure ℂ)
          (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ)
          (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ)) t x x)
    (chartHeatLocalizedFirstKernel A ψ t x x -
      measureHeatConvolution (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
        (chartHeatLocalizedUnitResidual A H ψ) t x x +
      measureHeatConvolution (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
        (measureHeatConvolution (volume : Measure ℂ)
          (chartHeatLocalizedUnitResidual A H ψ) (chartHeatLocalizedUnitResidual A H ψ)) t x x)).trans
      (add_le_add (htail t ht htτ x x).2 (hcompare x (hflat x hx) t ht ht1))
  rw [chartHeatRetainedUnitDiagonal_eq_localized_convolutions A H hA hH hApos hHpos
    ψ hψ (hKΩ hx) hψx ht ht1]
  unfold chartHeatLocalCorrectedDiagonal
  rw [← mul_sub, norm_mul]
  calc
    _ ≤ a⁻¹ * (M*Real.sqrt t + N*Real.sqrt t) :=
      mul_le_mul hw hraw (norm_nonneg _) (inv_nonneg.mpr ha.le)
    _ = ((M+N)/a)*Real.sqrt t := by ring

end ArithCoh.Archimedean
