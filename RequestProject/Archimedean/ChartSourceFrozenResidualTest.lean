module

public import RequestProject.Archimedean.ChartFrozenHeatTestColumn
public import RequestProject.Archimedean.ChartCutoffResidualSupport

/-! The actual compact residual column is the time-derivative test plus
the genuine weighted adjoint of its dbar test. Its pointwise coefficient
is precisely the source-cutoff density times the differential residual. -/

@[expose] public noncomputable section

open Set TopologicalSpace
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ}

def chartSourceFrozenHeatColumn (A H : ℂ → ℝ) (θ χ : 𝓓(Ω, ℂ)) (t : ℝ) (y : ℂ) : 𝓓(Ω, ℂ) :=
  (χ y * ((A y * H y : ℝ) : ℂ)) • chartCutoffFrozenHeatTest A H θ t y

def chartSourceFrozenTimeDerivativeTest (A H : ℂ → ℝ) (θ χ : 𝓓(Ω, ℂ))
    (t : ℝ) (y : ℂ) : 𝓓(Ω, ℂ) :=
  (χ y * ((A y * H y : ℝ) : ℂ)) • chartCutoffFrozenHeatTimeDerivativeTest A H θ t y

theorem chartSourceFrozenHeatColumn_support (A H : ℂ → ℝ) (θ χ : 𝓓(Ω, ℂ))
    (t : ℝ) (y : ℂ) :
    tsupport (chartSourceFrozenHeatColumn A H θ χ t y) ⊆ tsupport θ :=
  tsupport_mul_subset_right.trans (chartCutoffFrozenHeatTest_support A H θ t y)

theorem chartSourceFrozenTimeDerivativeTest_apply (A H : ℂ → ℝ) (θ χ : 𝓓(Ω, ℂ))
    {t : ℝ} (ht : 0 < t) (x y : ℂ) :
    chartSourceFrozenTimeDerivativeTest A H θ χ t y x =
      deriv (fun τ => chartSourceFrozenHeatColumn A H θ χ τ y x) t := by
  have he : (fun τ => chartSourceFrozenHeatColumn A H θ χ τ y x) =
      (fun τ => (χ y * ((A y * H y : ℝ) : ℂ)) * chartCutoffFrozenHeatKernel A H θ τ x y) := by
    funext τ
    change _ * chartCutoffFrozenHeatTest A H θ τ y x = _
    rw [chartCutoffFrozenHeatTest_apply]
  rw [he, deriv_const_mul_field]
  change (χ y * ((A y * H y : ℝ) : ℂ)) * chartCutoffFrozenHeatTimeDerivativeTest A H θ t y x = _
  rw [chartCutoffFrozenHeatTimeDerivativeTest_apply A H θ ht x y]


variable (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
  (hApos : ∀ x ∈ Ω, 0 < A x) (hHpos : ∀ x ∈ Ω, 0 < H x)
  (θ χ : 𝓓(Ω, ℂ))

include hApos hHpos in
theorem chartSourceFrozenHeatColumn_apply (t : ℝ) (x y : ℂ) :
    chartSourceFrozenHeatColumn A H θ χ t y x =
      χ y * θ x * (chartFrozenHeatGaussian (A y) t (x - y) : ℂ) := by
  change (χ y * ((A y * H y : ℝ) : ℂ)) * chartCutoffFrozenHeatTest A H θ t y x = _
  rw [chartCutoffFrozenHeatTest_apply]
  unfold chartCutoffFrozenHeatKernel
  by_cases hc : χ y = 0
  · simp only [hc, zero_mul]
  · have hy : y ∈ Ω := χ.tsupport_subset (subset_tsupport _ (Function.mem_support.mpr hc))
    have hn : ((A y * H y : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_pos (hApos y hy) (hHpos y hy)).ne'
    field_simp [hn] <;> ring

def chartSourceFrozenResidualTest (t : ℝ) (y : ℂ) : 𝓓(Ω, ℂ) :=
  chartSourceFrozenTimeDerivativeTest A H θ χ t y +
    chartWeightedDbarAdjointTest A H hA hH hApos hHpos
      (chartDbar Ω (chartSourceFrozenHeatColumn A H θ χ t y))

theorem chartSourceFrozenResidualTest_apply {t : ℝ} (ht : 0 < t) (x y : ℂ) :
    chartSourceFrozenResidualTest A H hA hH hApos hHpos θ χ t y x =
      χ y * (((A y * H y : ℝ) : ℂ) * chartCutoffFrozenHeatResidual A H θ t x y) := by
  let c : ℂ := χ y * ((A y * H y : ℝ) : ℂ)
  have hq : (chartCutoffFrozenHeatTest A H θ t y : ℂ → ℂ) =
      (fun z => chartCutoffFrozenHeatKernel A H θ t z y) :=
    funext (fun z => chartCutoffFrozenHeatTest_apply A H θ t z y)
  unfold chartSourceFrozenResidualTest chartSourceFrozenHeatColumn
  rw [map_smul, chartWeightedDbarAdjointTest_smul]
  change c * chartCutoffFrozenHeatTimeDerivativeTest A H θ t y x +
      c * chartWeightedDbarAdjointTest A H hA hH hApos hHpos
        (chartDbar Ω (chartCutoffFrozenHeatTest A H θ t y)) x = _
  rw [chartCutoffFrozenHeatTimeDerivativeTest_apply A H θ ht x y,
    chartWeightedLaplacianCoefficient_test, hq]
  unfold chartCutoffFrozenHeatResidual
  dsimp [c]
  ring

theorem chartSourceFrozenResidualTest_support {t : ℝ} (ht : 0 < t) (y : ℂ) :
    tsupport (chartSourceFrozenResidualTest A H hA hH hApos hHpos θ χ t y) ⊆ tsupport θ := by
  apply closure_minimal _ (isClosed_tsupport θ)
  intro x hx
  by_contra hnot
  apply (Function.mem_support.mp hx)
  rw [chartSourceFrozenResidualTest_apply A H hA hH hApos hHpos θ χ ht x y,
    chartCutoffFrozenHeatResidual_target_zero A H θ t hnot y]
  simp only [mul_zero]

end ArithCoh.Archimedean
