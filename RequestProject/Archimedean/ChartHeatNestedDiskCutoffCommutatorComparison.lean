module

public import RequestProject.Archimedean.ChartHeatFirstCutoffCommutatorComparison
public import RequestProject.Archimedean.ChartHeatSecondCutoffCommutatorComparison
public import RequestProject.Archimedean.ChartHeatNestedDiskCutoff

/-! Uniform genuine first and second cutoff-commutator comparisons for a
constructed cutoff on a nested inner disk. The common separation radius is
retained so the same cutoff can be used in the unit-correction asymptotics. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric MeasureTheory
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

theorem chartHeatCutoff_eq_one_on_ball_of_separation (ψ : ℂ → ℝ)
    {x : ℂ} {d : ℝ} (hsep : ∀ z : ℂ, ψ z ≠ 1 → d ≤ ‖z-x‖) :
    ∀ z ∈ ball x d, ψ z = 1 := by
  intro z hz
  by_contra hne
  have hnear : ‖z-x‖ < d := by simpa only [mem_ball,dist_eq_norm] using hz
  exact (not_le_of_gt hnear) (hsep z hne)

theorem exists_chartHeatNestedDiskCutoffCommutatorComparison
    (A H : ℂ → ℝ) (z₀ : ℂ) {r R : ℝ}
    (hA : ContDiffOn ℝ ∞ A (ball z₀ R)) (hH : ContDiffOn ℝ ∞ H (ball z₀ R))
    (hApos : ∀ z ∈ ball z₀ R, 0 < A z) (hHpos : ∀ z ∈ ball z₀ R, 0 < H z)
    (hgap : r < R) :
    ∃ d > 0, ∃ ψ : 𝓓((⟨ball z₀ R,isOpen_ball⟩ : Opens ℂ),ℝ),
      (∀ z : ℂ, ‖ψ z‖ ≤ 1) ∧
      (∀ x ∈ closedBall z₀ r, ψ x = 1) ∧
      (∀ z : ℂ, ψ z ≠ 0 → z ∈ closedBall z₀ R) ∧
      (∀ x ∈ closedBall z₀ r, ∀ z : ℂ, ψ z ≠ 1 → d ≤ ‖z-x‖) ∧
      ∃ C ≥ 0, ∀ x ∈ closedBall z₀ r, ∀ t > 0, t ≤ 1 →
        ‖measureHeatConvolution (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
            (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ) t x x -
          measureHeatConvolution (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
            (chartHeatLocalizedUnitResidual A H ψ) t x x‖ +
        ‖measureHeatConvolution (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
            (measureHeatConvolution (volume : Measure ℂ)
              (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ)
              (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ)) t x x -
          measureHeatConvolution (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
            (measureHeatConvolution (volume : Measure ℂ)
              (chartHeatLocalizedUnitResidual A H ψ) (chartHeatLocalizedUnitResidual A H ψ)) t x x‖ ≤
          C*Real.sqrt t := by
  obtain ⟨d,hd,ψ,hψ,hψsupport,hsep⟩ := exists_chartHeatNestedDiskCutoff z₀ hgap
  have hflat (x : ℂ) (hx : x ∈ closedBall z₀ r) : ∀ z ∈ ball x d, ψ z = 1 :=
    chartHeatCutoff_eq_one_on_ball_of_separation ψ (hsep x hx)
  have hψone (x : ℂ) (hx : x ∈ closedBall z₀ r) : ψ x = 1 :=
    hflat x hx x (mem_ball_self hd)
  obtain ⟨C₁,hC₁,hfirst⟩ :=
    exists_chartHeatFirstCutoffCommutatorComparisonBound A H hA hH hApos hHpos ψ hψ hd
  obtain ⟨C₂,hC₂,hsecond⟩ :=
    exists_chartHeatSecondCutoffCommutatorComparisonBound A H hA hH hApos hHpos ψ hψ hd
  refine ⟨d,hd,ψ,hψ,hψone,hψsupport,hsep,C₁+C₂,add_nonneg hC₁ hC₂,?_⟩
  intro x hx t ht ht1
  calc
    _ ≤ C₁*Real.sqrt t+C₂*Real.sqrt t :=
      add_le_add (hfirst x (hflat x hx) t ht ht1) (hsecond x (hflat x hx) t ht ht1)
    _ = _ := by ring

theorem exists_chartHeatRetainedFullUnitComparisonBound {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1) {d : ℝ} (hd : 0 < d) :
    ∃ C ≥ 0, ∀ x : ℂ, (∀ z ∈ ball x d, ψ z = 1) → ∀ t > 0, t ≤ 1 →
      ‖(chartHeatLocalizedFirstKernel A ψ t x x -
          measureHeatConvolution (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
            (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ) t x x +
          measureHeatConvolution (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
            (measureHeatConvolution (volume : Measure ℂ)
              (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ)
              (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ)) t x x) -
        (chartHeatLocalizedFirstKernel A ψ t x x -
          measureHeatConvolution (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
            (chartHeatLocalizedUnitResidual A H ψ) t x x +
          measureHeatConvolution (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
            (measureHeatConvolution (volume : Measure ℂ)
              (chartHeatLocalizedUnitResidual A H ψ) (chartHeatLocalizedUnitResidual A H ψ)) t x x)‖ ≤
        C*Real.sqrt t := by
  obtain ⟨C₁,hC₁,hfirst⟩ :=
    exists_chartHeatFirstCutoffCommutatorComparisonBound A H hA hH hApos hHpos ψ hψ hd
  obtain ⟨C₂,hC₂,hsecond⟩ :=
    exists_chartHeatSecondCutoffCommutatorComparisonBound A H hA hH hApos hHpos ψ hψ hd
  refine ⟨C₁+C₂,add_nonneg hC₁ hC₂,?_⟩
  intro x hflat t ht ht1
  have hnorm (a b c d e : ℂ) : ‖(a-b+c)-(a-d+e)‖ ≤ ‖b-d‖+‖c-e‖ := by
    have he : (a-b+c)-(a-d+e) = -(b-d)+(c-e) := by ring
    rw [he]
    exact (norm_add_le _ _).trans_eq (by rw [norm_neg])
  calc
    _ ≤ _ := hnorm _ _ _ _ _
    _ ≤ C₁*Real.sqrt t+C₂*Real.sqrt t :=
      add_le_add (hfirst x hflat t ht ht1) (hsecond x hflat t ht ht1)
    _ = _ := by ring

end ArithCoh.Archimedean
