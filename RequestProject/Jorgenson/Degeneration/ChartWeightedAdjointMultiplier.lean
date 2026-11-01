module
public import RequestProject.Jorgenson.Degeneration.ChartCompactSmoothLocalization
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Literal weighted chart adjoint product rule, for the SAME test adjoint
used in the supported global Laplacian. -/
@[expose] public noncomputable section
open Set TopologicalSpace
open scoped ContDiff Distributions
namespace ArithCoh.Jorgenson.Degeneration
open ArithCoh.Archimedean

def chartComplementaryCoefficient (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I)

theorem chartComplementaryCoefficient_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    chartComplementaryCoefficient (fun w => f w * g w) z =
      chartComplementaryCoefficient f z * g z +
        f z * chartComplementaryCoefficient g z := by
  unfold chartComplementaryCoefficient
  rw [fderiv_fun_mul hf hg]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

variable (Ω : Opens ℂ) (A H : ℂ → ℝ)
  (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
  (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
  (q : ℂ → ℂ) (hq : ContDiffOn ℝ ∞ q Ω) (g : 𝓓(Ω,ℂ))

theorem chartWeightedAdjoint_multiplier {z : ℂ} (hz : z ∈ Ω) :
    chartWeightedDbarAdjointTest A H hA hH hApos hHpos
      (chartSmoothMultiplierTest q hq g) z =
      q z * chartWeightedDbarAdjointTest A H hA hH hApos hHpos g z -
        ((A z : ℂ)⁻¹ * chartComplementaryCoefficient q z * g z) := by
  have hqz := (hq.contDiffAt (Ω.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have hHg := (chartLineMetricMulTest H hH g).contDiff.differentiable (by simp) z
  have he : (chartLineMetricMulTest H hH (chartSmoothMultiplierTest q hq g) : ℂ → ℂ) =
      fun w => q w * chartLineMetricMulTest H hH g w := by
    funext w
    change (H w : ℂ) * (q w * g w) = q w * ((H w : ℂ) * g w)
    ring
  simp only [chartWeightedDbarAdjointTest_apply, chartDpartial_apply]
  change -((↑(A z * H z))⁻¹ * chartComplementaryCoefficient
    (chartLineMetricMulTest H hH (chartSmoothMultiplierTest q hq g)) z) = _
  rw [he, chartComplementaryCoefficient_mul hqz hHg]
  change -((↑(A z * H z))⁻¹ *
    (chartComplementaryCoefficient q z * ((H z : ℂ) * g z) +
      q z * chartComplementaryCoefficient (chartLineMetricMulTest H hH g) z)) = _
  unfold chartComplementaryCoefficient
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (hApos z hz).ne',
    Complex.ofReal_ne_zero.mpr (hHpos z hz).ne']
  <;> ring
end ArithCoh.Jorgenson.Degeneration
