module
public import RequestProject.Jorgenson.Degeneration.ChartWeightedAdjointMultiplier
public import RequestProject.Archimedean.ChartComplementaryWirtingerCovariance

/-! Exact second-order cutoff identity for the SAME weighted test adjoint
appearing in the actual global supported-section Laplacian. -/
@[expose] public noncomputable section
open Set TopologicalSpace
open scoped ContDiff Distributions
namespace ArithCoh.Jorgenson.Degeneration
open ArithCoh.Archimedean
variable (Ω : Opens ℂ)

def chartTestProduct (q g : 𝓓(Ω,ℂ)) : 𝓓(Ω,ℂ) :=
  chartSmoothMultiplierTest q q.contDiff.contDiffOn g

theorem chartTestProduct_dbar (q g : 𝓓(Ω,ℂ)) :
    chartDbar Ω (chartTestProduct Ω q g) =
      chartTestProduct Ω (chartDbar Ω q) g + chartTestProduct Ω q (chartDbar Ω g) := by
  ext z
  change localDbar (fun w => q w * g w) z =
    localDbar q z * g z + q z * localDbar g z
  exact localDbar_mul (q.contDiff.differentiable (by simp) z)
    (g.contDiff.differentiable (by simp) z)

variable (A H : ℂ → ℝ)
  (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
  (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)

theorem chartWeightedAdjoint_add (f g : 𝓓(Ω,ℂ)) :
    chartWeightedDbarAdjointTest A H hA hH hApos hHpos (f + g) =
      chartWeightedDbarAdjointTest A H hA hH hApos hHpos f +
        chartWeightedDbarAdjointTest A H hA hH hApos hHpos g := by
  have he : chartLineMetricMulTest H hH (f + g) =
      chartLineMetricMulTest H hH f + chartLineMetricMulTest H hH g := by
    ext z
    change (H z : ℂ) * (f z + g z) = (H z : ℂ) * f z + (H z : ℂ) * g z
    ring
  ext z
  simp only [chartWeightedDbarAdjointTest_apply, he, map_add]
  change -(((A z * H z : ℝ) : ℂ)⁻¹ *
    (chartDpartial Ω (chartLineMetricMulTest H hH f) z +
      chartDpartial Ω (chartLineMetricMulTest H hH g) z)) =
    -(((A z * H z : ℝ) : ℂ)⁻¹ * chartDpartial Ω (chartLineMetricMulTest H hH f) z) +
    -(((A z * H z : ℝ) : ℂ)⁻¹ * chartDpartial Ω (chartLineMetricMulTest H hH g) z)
  ring

theorem chartWeightedSecondOrder_cutoff (q g : 𝓓(Ω,ℂ)) {z : ℂ} (hz : z ∈ Ω) :
    chartWeightedDbarAdjointTest A H hA hH hApos hHpos
      (chartDbar Ω (chartTestProduct Ω q g)) z =
      q z * chartWeightedDbarAdjointTest A H hA hH hApos hHpos (chartDbar Ω g) z +
        chartWeightedDbarAdjointTest A H hA hH hApos hHpos
          (chartTestProduct Ω (chartDbar Ω q) g) z -
        ((A z : ℂ)⁻¹ * chartComplementaryCoefficient q z * chartDbar Ω g z) := by
  rw [chartTestProduct_dbar, chartWeightedAdjoint_add]
  change _ + chartWeightedDbarAdjointTest A H hA hH hApos hHpos
    (chartSmoothMultiplierTest q q.contDiff.contDiffOn (chartDbar Ω g)) z = _
  rw [chartWeightedAdjoint_multiplier Ω A H hA hH hApos hHpos q
    q.contDiff.contDiffOn (chartDbar Ω g) hz]
  ring
end ArithCoh.Jorgenson.Degeneration
