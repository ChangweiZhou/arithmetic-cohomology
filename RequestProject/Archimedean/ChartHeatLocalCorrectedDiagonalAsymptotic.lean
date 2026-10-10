module

public import RequestProject.Archimedean.ChartHeatLocalCorrectedUnitComparison
public import RequestProject.Archimedean.ChartHeatSelectedCutoffUnitAsymptotic
public import RequestProject.Archimedean.ChartHeatLogarithmicConnection

/-! The full, convergent local Volterra kernel has the computed logarithmic
curvature coefficient. The cutoff, convergence time, and uniform error bound
are constructed from the smooth positive metric on a larger disk. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric MeasureTheory
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

def chartHeatDiskCorrectedDiagonal {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    {z₀ : ℂ} {R : ℝ} (hKΩ : closedBall z₀ R ⊆ Ω)
    (ψ : 𝓓((⟨ball z₀ R,isOpen_ball⟩ : Opens ℂ),ℝ)) (t : ℝ) (x : ℂ) : ℂ :=
  chartHeatLocalCorrectedDiagonal A H
    (hA.mono (ball_subset_closedBall.trans hKΩ))
    (hH.mono (ball_subset_closedBall.trans hKΩ))
    (fun z hz => hApos z (hKΩ (ball_subset_closedBall hz)))
    (fun z hz => hHpos z (hKΩ (ball_subset_closedBall hz))) ψ t x

theorem exists_chartHeatLocalCorrectedDiagonalAsymptotic
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hApos : ∀ z ∈ Ω, 0 < A z)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {r R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) (hgap : r < R) :
    ∃ ψ : 𝓓((⟨ball z₀ R,isOpen_ball⟩ : Opens ℂ),ℝ),
      (∀ z : ℂ, ‖ψ z‖ ≤ 1) ∧ (∀ x ∈ closedBall z₀ r, ψ x = 1) ∧
      ∃ τ > 0, τ ≤ 1 ∧ ∃ C ≥ 0,
        ∀ x ∈ closedBall z₀ r, ∀ t > 0, t ≤ τ →
          ‖chartHeatDiskCorrectedDiagonal A H hA hH hApos hHpos hKΩ ψ t x -
            (((Real.pi*t*H x : ℝ) : ℂ)⁻¹ -
              (chartHeatMetricJetLaplacian (fun y => Real.log (A y)) x : ℂ) /
                ((24*Real.pi*A x*H x : ℝ) : ℂ) -
              (chartHeatMetricJetLaplacian (fun y => Real.log (H y)) x : ℂ) /
                ((8*Real.pi*A x*H x : ℝ) : ℂ))‖ ≤ C*Real.sqrt t := by
  have hAr : ContDiffOn ℝ ∞ A (ball z₀ R) :=
    hA.mono (ball_subset_closedBall.trans hKΩ)
  have hHr : ContDiffOn ℝ ∞ H (ball z₀ R) :=
    hH.mono (ball_subset_closedBall.trans hKΩ)
  have hAposr : ∀ z ∈ ball z₀ R, 0 < A z :=
    fun z hz => hApos z (hKΩ (ball_subset_closedBall hz))
  have hHposr : ∀ z ∈ ball z₀ R, 0 < H z :=
    fun z hz => hHpos z (hKΩ (ball_subset_closedBall hz))
  obtain ⟨d,hd,ψ,hψ,hψone,hsupport,hsep,B,hB,hcomparisons⟩ :=
    exists_chartHeatNestedDiskCutoffCommutatorComparison A H z₀ hAr hHr hAposr hHposr hgap
  have hinner : closedBall z₀ r ⊆ ball z₀ R := by
    intro x hx
    exact lt_of_le_of_lt (show dist x z₀ ≤ r from hx) hgap
  have hflat : ∀ x ∈ closedBall z₀ r, ∀ z ∈ ball x d, ψ z = 1 :=
    fun x hx => chartHeatCutoff_eq_one_on_ball_of_separation ψ (hsep x hx)
  obtain ⟨τ,hτ,hτ1,C₁,hC₁,hcorrected⟩ :=
    exists_chartHeatLocalCorrectedUnitComparison A H hAr hHr hAposr hHposr ψ hψ
      (isCompact_closedBall z₀ r) hinner hd hflat
  obtain ⟨C₂,hC₂,hunit⟩ := exists_chartHeatSelectedCutoffUnitAsymptotic
    hA hH hApos hHpos hKΩ hgap.le hd ψ ψ.contDiff.continuous.measurable hψ hsupport hsep
  refine ⟨ψ,hψ,hψone,τ,hτ,hτ1,C₁+C₂,add_nonneg hC₁ hC₂,?_⟩
  intro x hx t ht htτ
  have ht1 : t ≤ 1 := htτ.trans hτ1
  have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hsqrt1 : Real.sqrt t ≤ 1 := Real.sqrt_le_one.2 ht1
  have hxR : x ∈ closedBall z₀ R := le_trans hx hgap.le
  have hb := hunit x hx (Real.sqrt t) hsqrt hsqrt1
  rw [Real.sq_sqrt ht.le,
    chartHeatDiagonalCorrectionConstant_eq_logarithmic_traces
      hA hH hApos hHpos hKΩ hxR] at hb
  have hb' : ‖chartHeatRetainedUnitDiagonal A H ψ t x -
      (((Real.pi*t*H x : ℝ) : ℂ)⁻¹ -
        (chartHeatMetricJetLaplacian (fun y => Real.log (A y)) x : ℂ) /
          ((24*Real.pi*A x*H x : ℝ) : ℂ) -
        (chartHeatMetricJetLaplacian (fun y => Real.log (H y)) x : ℂ) /
          ((8*Real.pi*A x*H x : ℝ) : ℂ))‖ ≤ C₂*Real.sqrt t := by
    simpa only [sub_eq_add_neg,neg_div,add_assoc] using hb
  calc
    _ ≤ ‖chartHeatDiskCorrectedDiagonal A H hA hH hApos hHpos hKΩ ψ t x -
          chartHeatRetainedUnitDiagonal A H ψ t x‖ +
        ‖chartHeatRetainedUnitDiagonal A H ψ t x -
          (((Real.pi*t*H x : ℝ) : ℂ)⁻¹ -
            (chartHeatMetricJetLaplacian (fun y => Real.log (A y)) x : ℂ) /
              ((24*Real.pi*A x*H x : ℝ) : ℂ) -
            (chartHeatMetricJetLaplacian (fun y => Real.log (H y)) x : ℂ) /
              ((8*Real.pi*A x*H x : ℝ) : ℂ))‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C₁*Real.sqrt t+C₂*Real.sqrt t :=
      add_le_add (hcorrected x hx t ht htτ) hb'
    _ = _ := by ring

end ArithCoh.Archimedean
