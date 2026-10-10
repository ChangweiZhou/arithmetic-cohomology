module

public import RequestProject.Archimedean.ChartHeatLocalResidualComparisonBounds
public import RequestProject.Archimedean.HeatKernelResidualSeparatedBound

/-! The local cutoff parametrix has initial multiplier psi squared. The
literal multiplier defect (1-psi squared) Phi is bounded by an integrable
half-power profile when its source lies in a disk where psi is one. All
constants and the convergence window come from the actual local residual.
This estimate does not assume a global heat-kernel locality theorem. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric MeasureTheory
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

def chartHeatLocalVolterraMultiplierDefect {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (t : ℝ) (x y : ℂ) : ℂ :=
  (1-(ψ x : ℂ)^2)*measureHeatResidualSum volume
    (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ) t x y

theorem chartHeatLocalVolterraMultiplierDefect_zero_of_eq_one {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (t : ℝ) {x : ℂ} (hx : ψ x = 1) (y : ℂ) :
    chartHeatLocalVolterraMultiplierDefect A H hA hH hApos hHpos ψ t x y = 0 := by
  simp only [chartHeatLocalVolterraMultiplierDefect, hx, Complex.ofReal_one, one_pow, sub_self, zero_mul]

theorem exists_chartHeatLocalVolterraMultiplierDefectBound {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1) {d : ℝ} (hd : 0 < d) :
    ∃ τ > 0, τ ≤ 1 ∧ ∃ K ≥ 0, ∀ y : ℂ,
      (∀ z ∈ ball y d, ψ z = 1) → ∀ t > 0, t ≤ τ → ∀ x : ℂ,
        ‖chartHeatLocalVolterraMultiplierDefect A H hA hH hApos hHpos ψ t x y‖ ≤
          K/Real.sqrt t := by
  obtain ⟨B,hB,C,hC,hQ,hU,hE,hJ⟩ :=
    exists_chartHeatLocalResidualComparisonEnvelopes A H hA hH hApos hHpos ψ hψ
  obtain ⟨c,hc,G,hG,hGaussian⟩ :=
    exists_chartHeatLocalizedFullResidualGaussianBound A H hA hH hApos hHpos ψ hψ
  let E := chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ
  have hEnv : MeasureHeatKernelEnvelope (volume : Measure ℂ) E (heatResidualProfile C 0) 1 := by
    change MeasureHeatKernelEnvelope (volume : Measure ℂ)
      (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ)
      (heatResidualProfile C 0) 1
    have hp : heatResidualProfile C 0 = fun t => C / Real.sqrt t := by
      funext t
      simp only [heatResidualProfile, pow_zero, mul_one]
    rw [hp]
    exact hE
  let N := G/(c*(d/2)^2)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hsep : ∀ s > 0, s ≤ 1 → ∀ x y : ℂ,
      d/2 ≤ ‖x-y‖ → ‖E s x y‖ ≤ N/Real.sqrt s := by
    intro s hs hs1 x y hxy
    exact heatResidualGaussian_separated_bound hc hG.le (half_pos hd) hGaussian hs hs1 hxy
  let a := 4*Real.pi*(C+1)
  have ha : 0 < a := by dsimp [a]; positivity
  let τ := min 1 ((a⁻¹)^2)
  have hτ : 0 < τ := lt_min zero_lt_one (sq_pos_of_pos (inv_pos.mpr ha))
  let K := 2*(N + 2*N*C*Real.pi + 8*Real.pi^2*C^3)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨τ,hτ,min_le_left _ _,K,hK,?_⟩
  intro y hflat t ht htτ x
  have ht1 : t ≤ 1 := htτ.trans (min_le_left _ _)
  have hsqrt : Real.sqrt t ≤ a⁻¹ :=
    (Real.sqrt_le_iff).2 ⟨(inv_pos.mpr ha).le,htτ.trans (min_le_right _ _)⟩
  have hhalf : 2*Real.pi*C*Real.sqrt t ≤ 1/2 := by
    calc
      _ ≤ (2*Real.pi*C)*a⁻¹ := mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = (2*Real.pi*C)/a := by rw [div_eq_mul_inv]
      _ ≤ 1/2 := by
        apply (div_le_iff₀ ha).2
        dsimp [a]
        nlinarith [Real.pi_pos]
  by_cases hx : ψ x = 1
  · rw [chartHeatLocalVolterraMultiplierDefect_zero_of_eq_one A H hA hH hApos hHpos ψ t hx y,
      norm_zero]
    positivity
  · have hxy : d ≤ ‖x-y‖ := by
      by_contra hdist
      have hball : x ∈ ball y d := by
        simpa only [mem_ball, dist_eq_norm] using lt_of_not_ge hdist
      exact hx (hflat x hball)
    have hsum := norm_measureHeatResidualSum_separated_halfPower_le
      hC hN hd hEnv hsep ht ht1 ht1 hhalf hxy
    have hψx : ‖(ψ x : ℂ)‖ ≤ 1 := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hψ x
    have hsquare : ‖(ψ x : ℂ)^2‖ ≤ 1 := by
      rw [norm_pow]
      nlinarith [norm_nonneg (ψ x : ℂ)]
    have hfactor : ‖(1 : ℂ)-(ψ x : ℂ)^2‖ ≤ 2 := by
      have hn := norm_sub_le (1 : ℂ) ((ψ x : ℂ)^2)
      simp only [norm_one] at hn
      linarith
    change ‖((1 : ℂ)-(ψ x : ℂ)^2)*measureHeatResidualSum volume E t x y‖ ≤ _
    rw [norm_mul]
    calc
      _ ≤ 2*((N + 2*N*C*Real.pi + 8*Real.pi^2*C^3)/Real.sqrt t) :=
        mul_le_mul hfactor hsum (norm_nonneg _) (by norm_num)
      _ = K/Real.sqrt t := by dsimp [K]; ring

end ArithCoh.Archimedean
