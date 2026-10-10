module

public import RequestProject.Archimedean.ChartCompactSourceFrozenScalarDerivative
public import RequestProject.Archimedean.ChartFrozenColumnWeakEquation

/-! New actual weighted compact-column consumer, 2026-10-10.
The time derivative is derived from the literal original source-frozen
Gaussian integral and then identified with the genuine compact time column.
The fixed test occupies the conjugate-linear first slot. -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ}

/-- Explicit Gaussian coefficient of the actual compact time column. -/
theorem chartSourceFrozenTimeDerivativeTest_eq_gaussian
    (A H : ℂ → ℝ) (hApos : ∀ x ∈ Ω, 0 < A x) (hHpos : ∀ x ∈ Ω, 0 < H x)
    (θ χ : 𝓓(Ω, ℂ)) {t : ℝ} (ht : 0 < t) (x y : ℂ) :
    chartSourceFrozenTimeDerivativeTest A H θ χ t y x =
      χ y * θ x * ((chartFrozenHeatGaussian (A y) t (x-y) *
        (-1/t + A y * ‖x-y‖^2/t^2) : ℝ) : ℂ) := by
  rw [chartSourceFrozenTimeDerivativeTest_apply A H θ χ ht x y]
  have he : (fun τ => chartSourceFrozenHeatColumn A H θ χ τ y x) =
      (fun τ => χ y * θ x * (chartFrozenHeatGaussian (A y) τ (x-y) : ℂ)) :=
    funext (fun τ => chartSourceFrozenHeatColumn_apply A H hApos hHpos θ χ τ x y)
  rw [he]
  have hd := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
    (chartFrozenHeatGaussian_hasDerivAt_time (A y) ht.ne' (x-y))
  simpa only [Complex.ofRealCLM_apply] using (hd.const_mul (χ y * θ x)).deriv

/-- The actual AH-tested heat column integral has the actual tested time
column as its derivative. All source and target localization is explicit. -/
theorem chartSourceFrozenHeatColumn_tested_hasDerivAt
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ x ∈ Ω, 0 < A x) (hHpos : ∀ x ∈ Ω, 0 < H x)
    {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f Ω) (θ χ v : 𝓓(Ω, ℂ))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ : ℝ => ∫ p : ℂ × ℂ,
      ((A p.1 * H p.1 : ℝ) : ℂ) * star (v p.1) *
        chartSourceFrozenHeatColumn A H θ χ τ p.2 p.1 * f p.2)
      (∫ p : ℂ × ℂ, ((A p.1 * H p.1 : ℝ) : ℂ) * star (v p.1) *
        chartSourceFrozenTimeDerivativeTest A H θ χ t p.2 p.1 * f p.2) t := by
  let w : ℂ → ℂ := fun x => (θ x * ((A x * H x : ℝ) : ℂ)) * star (v x)
  have hAH : ContDiffOn ℝ ∞ (fun x => ((A x * H x : ℝ) : ℂ)) Ω :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hA.mul hH)
  have hw : Continuous w :=
    (chartCutoffSection_contDiff θ hAH).continuous.mul (continuous_star.comp v.contDiff.continuous)
  have hwc : HasCompactSupport w := θ.hasCompactSupport.mul_right.mul_right
  have hd := chartCompactSourceFrozenScalarIntegral_hasDerivAt hA hApos hf hw hwc χ ht
  have hfun : chartFrozenCompactScalarIntegral A w (fun y => χ y * f y) =
      (fun τ : ℝ => ∫ p : ℂ × ℂ, ((A p.1 * H p.1 : ℝ) : ℂ) * star (v p.1) *
        chartSourceFrozenHeatColumn A H θ χ τ p.2 p.1 * f p.2) := by
    funext τ
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun p => by
      dsimp only
      rw [chartSourceFrozenHeatColumn_apply A H hApos hHpos θ χ τ p.1 p.2]
      dsimp only [w]
      ring
  have hvalue :
      (∫ p : ℂ × ℂ, (w p.1 * (χ p.2 * f p.2)) *
        ((chartFrozenHeatGaussian (A p.2) t (p.1-p.2) *
          (-1/t + A p.2 * ‖p.1-p.2‖^2/t^2) : ℝ) : ℂ)) =
      (∫ p : ℂ × ℂ, ((A p.1 * H p.1 : ℝ) : ℂ) * star (v p.1) *
        chartSourceFrozenTimeDerivativeTest A H θ χ t p.2 p.1 * f p.2) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun p => by
      dsimp only
      rw [chartSourceFrozenTimeDerivativeTest_eq_gaussian A H hApos hHpos θ χ ht p.1 p.2]
      dsimp only [w]
      ring
  rw [hfun, hvalue] at hd
  exact hd

end ArithCoh.Archimedean
