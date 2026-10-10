module

public import RequestProject.Archimedean.ChartFrozenCompactScalarDerivative
public import RequestProject.Archimedean.ChartCompactSourceFrozenInitial

/-! New original-metric scalar time derivative, 2026-10-10.
The global coefficient used in differentiation is constructed from the true
positive chart metric on the genuine compact source support. No extension,
derivative formula or interchange is supplied as a hypothesis. -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

/-- Positive-time differentiation of the actual compact-source Gaussian
pairing, with the original metric only smooth on its original chart. -/
theorem chartCompactSourceFrozenScalarIntegral_hasDerivAt
    {Ω : Opens ℂ} {A : ℂ → ℝ} {f w : ℂ → ℂ}
    (hA : ContDiffOn ℝ ∞ A Ω) (hApos : ∀ x ∈ Ω, 0 < A x)
    (hf : ContDiffOn ℝ ∞ f Ω) (hw : Continuous w) (hwc : HasCompactSupport w)
    (χ : 𝓓(Ω, ℂ)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (chartFrozenCompactScalarIntegral A w (fun y => χ y * f y))
      (∫ p : ℂ × ℂ, (w p.1 * (χ p.2 * f p.2)) *
        ((chartFrozenHeatGaussian (A p.2) t (p.1-p.2) *
          (-1/t + A p.2 * ‖p.1-p.2‖^2/t^2) : ℝ) : ℂ)) t := by
  obtain ⟨F, hFd, hF, _, α, hα, β, hb⟩ :=
    exists_chartCompactPositiveMetricExtension hA hApos
      χ.hasCompactSupport χ.tsupport_subset
  have hgc : HasCompactSupport (fun y => χ y * f y) := χ.hasCompactSupport.mul_right
  have hd := chartFrozenCompactScalarIntegral_hasDerivAt hFd.continuous hw
    (chartCutoffSection_contDiff χ hf).continuous hwc hgc ht
  have he (y : ℂ) (hy : χ y ≠ 0) : F y = A y :=
    hF y (subset_tsupport _ (Function.mem_support.mpr hy))
  have hfun : chartFrozenCompactScalarIntegral F w (fun y => χ y * f y) =
      chartFrozenCompactScalarIntegral A w (fun y => χ y * f y) := by
    funext τ
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun p => by
      dsimp only
      by_cases hy : χ p.2 = 0
      · simp only [hy, zero_mul, mul_zero]
      · rw [he p.2 hy]
  have hvalue :
      (∫ p : ℂ × ℂ, (w p.1 * (χ p.2 * f p.2)) *
        ((chartFrozenHeatGaussian (F p.2) t (p.1-p.2) *
          (-1/t + F p.2 * ‖p.1-p.2‖^2/t^2) : ℝ) : ℂ)) =
      (∫ p : ℂ × ℂ, (w p.1 * (χ p.2 * f p.2)) *
        ((chartFrozenHeatGaussian (A p.2) t (p.1-p.2) *
          (-1/t + A p.2 * ‖p.1-p.2‖^2/t^2) : ℝ) : ℂ)) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun p => by
      dsimp only
      by_cases hy : χ p.2 = 0
      · simp only [hy, zero_mul, mul_zero]
      · rw [he p.2 hy]
  rw [hfun, hvalue] at hd
  exact hd

end ArithCoh.Archimedean
