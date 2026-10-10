module

public import RequestProject.Archimedean.ChartFrozenResidualExpansion

/-! Genuine compact test columns for the original weighted frozen kernel
and its literal time derivative. Compactness comes from the actual target
test, and the source density is retained exactly. -/

@[expose] public noncomputable section

open TopologicalSpace
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

theorem contDiff_chartFrozenHeatGaussian (a t : ℝ) (y : ℂ) :
    ContDiff ℝ ∞ (fun x : ℂ => chartFrozenHeatGaussian a t (x - y)) := by
  have hn : ContDiff ℝ ∞ (fun x : ℂ => ‖x - y‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  unfold chartFrozenHeatGaussian
  exact contDiff_const.mul (contDiff_const.mul hn).exp

theorem chartSmoothMultiplierTest_smul {Ω : Opens ℂ}
    (B : ℂ → ℂ) (hB : ContDiffOn ℝ ∞ B Ω) (c : ℂ) (f : 𝓓(Ω, ℂ)) :
    chartSmoothMultiplierTest B hB (c • f) = c • chartSmoothMultiplierTest B hB f := by
  ext x
  change B x * (c * f x) = c * (B x * f x)
  ring

theorem chartWeightedDbarAdjointTest_smul {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ x ∈ Ω, 0 < A x) (hHpos : ∀ x ∈ Ω, 0 < H x)
    (c : ℂ) (g : 𝓓(Ω, ℂ)) :
    chartWeightedDbarAdjointTest A H hA hH hApos hHpos (c • g) =
      c • chartWeightedDbarAdjointTest A H hA hH hApos hHpos g := by
  unfold chartWeightedDbarAdjointTest chartLineMetricMulTest
  rw [chartSmoothMultiplierTest_smul, map_smul, chartSmoothMultiplierTest_smul, smul_neg]

variable {Ω : Opens ℂ}

theorem contDiff_frozenColumnMultiplier (A H : ℂ → ℝ) (t : ℝ) (y : ℂ) :
    ContDiff ℝ ∞ (fun x : ℂ =>
      (chartFrozenHeatGaussian (A y) t (x - y) : ℂ) / ((A y * H y : ℝ) : ℂ)) :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_chartFrozenHeatGaussian (A y) t y)).div_const _

def chartCutoffFrozenHeatTest (A H : ℂ → ℝ) (θ : 𝓓(Ω, ℂ)) (t : ℝ) (y : ℂ) : 𝓓(Ω, ℂ) :=
  chartSmoothMultiplierTest
    (fun x => (chartFrozenHeatGaussian (A y) t (x - y) : ℂ) / ((A y * H y : ℝ) : ℂ))
    (contDiff_frozenColumnMultiplier A H t y).contDiffOn θ

theorem chartCutoffFrozenHeatTest_apply (A H : ℂ → ℝ) (θ : 𝓓(Ω, ℂ))
    (t : ℝ) (x y : ℂ) :
    chartCutoffFrozenHeatTest A H θ t y x = chartCutoffFrozenHeatKernel A H θ t x y := by
  change (chartFrozenHeatGaussian (A y) t (x - y) : ℂ) / ((A y * H y : ℝ) : ℂ) * θ x = _
  unfold chartCutoffFrozenHeatKernel
  ring

theorem chartCutoffFrozenHeatTest_support (A H : ℂ → ℝ) (θ : 𝓓(Ω, ℂ)) (t : ℝ) (y : ℂ) :
    tsupport (chartCutoffFrozenHeatTest A H θ t y) ⊆ tsupport θ :=
  chartSmoothMultiplierTest_support _ _ _

theorem contDiff_frozenTimeColumnMultiplier (A H : ℂ → ℝ) (t : ℝ) (y : ℂ) :
    ContDiff ℝ ∞ (fun x : ℂ =>
      ((chartFrozenHeatGaussian (A y) t (x - y) *
        (-1 / t + A y * ‖x - y‖ ^ 2 / t ^ 2) : ℝ) : ℂ) / ((A y * H y : ℝ) : ℂ)) := by
  have hn : ContDiff ℝ ∞ (fun x : ℂ => ‖x - y‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hp : ContDiff ℝ ∞ (fun x : ℂ => -1 / t + A y * ‖x - y‖ ^ 2 / t ^ 2) :=
    contDiff_const.add ((contDiff_const.mul hn).div_const _)
  exact (Complex.ofRealCLM.contDiff.comp
    ((contDiff_chartFrozenHeatGaussian (A y) t y).mul hp)).div_const _

def chartCutoffFrozenHeatTimeDerivativeTest (A H : ℂ → ℝ) (θ : 𝓓(Ω, ℂ))
    (t : ℝ) (y : ℂ) : 𝓓(Ω, ℂ) :=
  chartSmoothMultiplierTest
    (fun x => ((chartFrozenHeatGaussian (A y) t (x - y) *
      (-1 / t + A y * ‖x - y‖ ^ 2 / t ^ 2) : ℝ) : ℂ) / ((A y * H y : ℝ) : ℂ))
    (contDiff_frozenTimeColumnMultiplier A H t y).contDiffOn θ

theorem chartCutoffFrozenHeatTimeDerivativeTest_apply (A H : ℂ → ℝ) (θ : 𝓓(Ω, ℂ))
    {t : ℝ} (ht : 0 < t) (x y : ℂ) :
    chartCutoffFrozenHeatTimeDerivativeTest A H θ t y x =
      deriv (fun τ => chartCutoffFrozenHeatKernel A H θ τ x y) t := by
  have hg := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
    (chartFrozenHeatGaussian_hasDerivAt_time (A y) ht.ne' (x - y))
  have hq := (hg.const_mul (θ x)).div_const (((A y * H y : ℝ) : ℂ))
  simp only [Function.comp_apply, Complex.ofRealCLM_apply] at hq
  change _ = deriv (fun τ => θ x * (chartFrozenHeatGaussian (A y) τ (x - y) : ℂ) /
    ((A y * H y : ℝ) : ℂ)) t
  rw [hq.deriv]
  change ((chartFrozenHeatGaussian (A y) t (x - y) *
    (-1 / t + A y * ‖x - y‖ ^ 2 / t ^ 2) : ℝ) : ℂ) / ((A y * H y : ℝ) : ℂ) * θ x = _
  ring

theorem chartCutoffFrozenHeatTimeDerivativeTest_support (A H : ℂ → ℝ)
    (θ : 𝓓(Ω, ℂ)) (t : ℝ) (y : ℂ) :
    tsupport (chartCutoffFrozenHeatTimeDerivativeTest A H θ t y) ⊆ tsupport θ :=
  chartSmoothMultiplierTest_support _ _ _

end ArithCoh.Archimedean
