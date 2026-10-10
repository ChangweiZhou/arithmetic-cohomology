module

public import RequestProject.Archimedean.ChartHeatLocalCorrectedDiagonalAsymptotic
public import RequestProject.Archimedean.ChartHeatLocalWeightedTraceIntegrability
public import RequestProject.Archimedean.ChartHeatWeightedTraceCoefficients

/-! The literal weighted local trace of the actual full Volterra diagonal.
The cutoff is the same as in the pointwise expansion. The time interval is
restricted to the common pointwise and series-integrability interval.
No global heat-kernel or operator-trace identification is asserted. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric MeasureTheory
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

def chartHeatDiskWeightedTrace {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    {z₀ : ℂ} {R : ℝ} (hKΩ : closedBall z₀ R ⊆ Ω)
    (ψ : 𝓓((⟨ball z₀ R,isOpen_ball⟩ : Opens ℂ),ℝ)) (ρ : ℂ → ℂ) (t : ℝ) : ℂ :=
  ∫ x : ℂ, ρ x*((A x*H x : ℝ) : ℂ)*
    chartHeatDiskCorrectedDiagonal A H hA hH hApos hHpos hKΩ ψ t x

theorem exists_chartHeatLocalWeightedTraceAsymptotic
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hApos : ∀ z ∈ Ω, 0 < A z)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {r R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) (hgap : r < R) :
    ∃ ψ : 𝓓((⟨ball z₀ R,isOpen_ball⟩ : Opens ℂ),ℝ),
      (∀ z : ℂ, ‖ψ z‖ ≤ 1) ∧ (∀ x ∈ closedBall z₀ r, ψ x = 1) ∧
      ∃ τ > 0, τ ≤ 1 ∧
        ∀ ρ : 𝓓((⟨ball z₀ r,isOpen_ball⟩ : Opens ℂ),ℂ), ∃ C ≥ 0,
          ∀ t > 0, t ≤ τ →
            Integrable (fun x : ℂ => ρ x*((A x*H x : ℝ) : ℂ)*
              chartHeatDiskCorrectedDiagonal A H hA hH hApos hHpos hKΩ ψ t x)
              (volume : Measure ℂ) ∧
            ‖chartHeatDiskWeightedTrace A H hA hH hApos hHpos hKΩ ψ ρ t -
              ((∫ x : ℂ, ρ x*(A x : ℂ))/((Real.pi*t : ℝ) : ℂ) -
                (∫ x : ℂ, ρ x*(chartHeatMetricJetLaplacian (fun y => Real.log (A y)) x : ℂ))/
                  ((24*Real.pi : ℝ) : ℂ) -
                (∫ x : ℂ, ρ x*(chartHeatMetricJetLaplacian (fun y => Real.log (H y)) x : ℂ))/
                  ((8*Real.pi : ℝ) : ℂ))‖ ≤ C*Real.sqrt t := by
  obtain ⟨ψ,hψ,hψone,τ₁,hτ₁,hτ₁1,B,hB,hpointwise⟩ :=
    exists_chartHeatLocalCorrectedDiagonalAsymptotic hA hH hApos hHpos hKΩ hgap
  have hAr : ContDiffOn ℝ ∞ A (ball z₀ R) := hA.mono (ball_subset_closedBall.trans hKΩ)
  have hHr : ContDiffOn ℝ ∞ H (ball z₀ R) := hH.mono (ball_subset_closedBall.trans hKΩ)
  have hAposr : ∀ z ∈ ball z₀ R, 0 < A z :=
    fun z hz => hApos z (hKΩ (ball_subset_closedBall hz))
  have hHposr : ∀ z ∈ ball z₀ R, 0 < H z :=
    fun z hz => hHpos z (hKΩ (ball_subset_closedBall hz))
  obtain ⟨τ₂,hτ₂,hτ₂1,htrace⟩ :=
    exists_chartHeatLocalWeightedTraceIntegrability A H hAr hHr hAposr hHposr ψ hψ
  refine ⟨ψ,hψ,hψone,min τ₁ τ₂,lt_min hτ₁ hτ₂,(min_le_left _ _).trans hτ₁1,?_⟩
  intro ρ
  have hρR : Function.support (ρ : ℂ → ℂ) ⊆ ball z₀ R := by
    intro x hx
    have hxinner := ρ.tsupport_subset (subset_closure hx)
    exact lt_trans (show dist x z₀ < r from hxinner) hgap
  have hρΩ : tsupport (ρ : ℂ → ℂ) ⊆ Ω := by
    intro x hx
    have hxinner : x ∈ closedBall z₀ r := ball_subset_closedBall (ρ.tsupport_subset hx)
    exact hKΩ (le_trans hxinner hgap.le)
  obtain ⟨hiA,hiLA,hiLH,hiW⟩ := integrable_chartHeatWeightedTraceCoefficients
    hA hH hApos hHpos ρ.contDiff.continuous ρ.hasCompactSupport hρΩ
  let L := ∫ x : ℂ, ‖ρ x*((A x*H x : ℝ) : ℂ)‖
  have hL : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  refine ⟨B*L,mul_nonneg hB hL,?_⟩
  intro t ht htτ
  let D : ℂ → ℂ := fun x => ρ x*((A x*H x : ℝ) : ℂ)*
    chartHeatDiskCorrectedDiagonal A H hA hH hApos hHpos hKΩ ψ t x
  obtain ⟨hmD,hiD⟩ := htrace ρ ρ.contDiff.continuous ρ.hasCompactSupport hρR t ht
    (htτ.trans (min_le_right _ _))
  have hiD' : Integrable D (volume : Measure ℂ) := hiD
  have hi1 := hiA.div_const ((Real.pi*t : ℝ) : ℂ)
  have hi2 := hiLA.div_const ((24*Real.pi : ℝ) : ℂ)
  have hi3 := hiLH.div_const ((8*Real.pi : ℝ) : ℂ)
  have himodel : Integrable (chartHeatWeightedTraceModel A H ρ t) (volume : Measure ℂ) :=
    (hi1.sub hi2).sub hi3
  have hmodelint : (∫ x : ℂ, chartHeatWeightedTraceModel A H ρ t x) =
      (∫ x : ℂ, ρ x*(A x : ℂ))/((Real.pi*t : ℝ) : ℂ) -
        (∫ x : ℂ, ρ x*(chartHeatMetricJetLaplacian (fun y => Real.log (A y)) x : ℂ))/
          ((24*Real.pi : ℝ) : ℂ) -
        (∫ x : ℂ, ρ x*(chartHeatMetricJetLaplacian (fun y => Real.log (H y)) x : ℂ))/
          ((8*Real.pi : ℝ) : ℂ) := by
    unfold chartHeatWeightedTraceModel
    have h12 := integral_sub hi1 hi2
    have h123 := integral_sub (hi1.sub hi2) hi3
    simp only [Pi.sub_apply] at h12 h123
    rw [h12] at h123
    simpa only [integral_div] using h123
  have hb : ∀ x : ℂ, ‖D x-chartHeatWeightedTraceModel A H ρ t x‖ ≤
      (B*Real.sqrt t)*‖ρ x*((A x*H x : ℝ) : ℂ)‖ := by
    intro x
    by_cases hzero : ρ x = 0
    · simp only [D,chartHeatWeightedTraceModel,hzero,zero_mul,zero_div,
        sub_self,norm_zero,mul_zero,le_refl]
    · have hx : x ∈ closedBall z₀ r :=
        ball_subset_closedBall (ρ.tsupport_subset (subset_closure hzero))
      have hxΩ := hKΩ (le_trans hx hgap.le)
      have hpoint := hpointwise x hx t ht (htτ.trans (min_le_left _ _))
      dsimp only [D]
      rw [chartHeatWeightedTraceModel_factor A H ρ x
        (hApos x hxΩ).ne' (hHpos x hxΩ).ne' ht.ne',← mul_sub,norm_mul]
      calc
        _ ≤ ‖ρ x*((A x*H x : ℝ) : ℂ)‖*(B*Real.sqrt t) :=
          mul_le_mul_of_nonneg_left hpoint (norm_nonneg _)
        _ = _ := mul_comm _ _
  have himajorant := hiW.norm.const_mul (B*Real.sqrt t)
  refine ⟨hiD',?_⟩
  change ‖(∫ x : ℂ, D x)-_‖ ≤ _
  rw [← hmodelint,← integral_sub hiD' himodel]
  calc
    _ ≤ ∫ x : ℂ, ‖D x-chartHeatWeightedTraceModel A H ρ t x‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℂ, (B*Real.sqrt t)*‖ρ x*((A x*H x : ℝ) : ℂ)‖ :=
      integral_mono_ae (hiD'.sub himodel).norm himajorant (Filter.Eventually.of_forall hb)
    _ = (B*Real.sqrt t)*L := integral_const_mul _ _
    _ = _ := by ring

end ArithCoh.Archimedean
