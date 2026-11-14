module
public import RequestProject.Jorgenson.Degeneration.SpinComplementaryPullback

/-! Literal metric and density transformation on the logarithmic spin cover.
The weighted dbar numerator is produced from the actual half-frame. -/
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Spin
open ArithCoh.Archimedean

def logSpinMetricCoefficient (H : ℂ → ℂ) (w : ℂ) : ℂ :=
  H (Complex.exp w) / (logHalfFrame w * star (logHalfFrame w))

def logAreaCoefficient (A : ℂ → ℂ) (w : ℂ) : ℂ :=
  A (Complex.exp w) * Complex.exp w * star (Complex.exp w)

theorem logSpinMetric_dbar (H f : ℂ → ℂ) (w : ℂ)
    (hf : DifferentiableAt ℝ f (Complex.exp w)) :
    logSpinMetricCoefficient H w * localDbar (logCoefficient f) w =
      star (logHalfFrame w) * (H (Complex.exp w) * localDbar f (Complex.exp w)) := by
  rw [logCoefficient_localDbar f w hf]
  unfold logSpinMetricCoefficient
  have hb := logHalfFrame_ne_zero w
  have hbs : star (logHalfFrame w) ≠ 0 := star_ne_zero.mpr hb
  rw [← logHalfFrame_square w, star_pow]
  field_simp

theorem logSpinMetric_weighted_derivative (H f : ℂ → ℂ) (w : ℂ)
    (hf : ∀ z, DifferentiableAt ℝ f (Complex.exp z))
    (hD : DifferentiableAt ℝ (fun z => H z * localDbar f z) (Complex.exp w)) :
    chartComplementaryCoefficient
      (fun z => logSpinMetricCoefficient H z * localDbar (logCoefficient f) z) w =
      star (logHalfFrame w) * Complex.exp w *
        chartComplementaryCoefficient (fun z => H z * localDbar f z) (Complex.exp w) := by
  have he : (fun z => logSpinMetricCoefficient H z * localDbar (logCoefficient f) z) =
      fun z => star (logHalfFrame z) * (H (Complex.exp z) * localDbar f (Complex.exp z)) := by
    funext z
    exact logSpinMetric_dbar H f z (hf z)
  rw [he]
  exact weightedLogDerivative (fun z => H z * localDbar f z) w hD
def weightedSecondOrderCoefficient (A H f : ℂ → ℂ) (z : ℂ) : ℂ :=
  -4 / (A z * H z) * chartComplementaryCoefficient (fun v => H v * localDbar f v) z

theorem weightedSecondOrder_log_covariance (A H f : ℂ → ℂ) (w : ℂ)
    (hf : ∀ z, DifferentiableAt ℝ f (Complex.exp z))
    (hD : DifferentiableAt ℝ (fun z => H z * localDbar f z) (Complex.exp w)) :
    weightedSecondOrderCoefficient (logAreaCoefficient A) (logSpinMetricCoefficient H)
      (logCoefficient f) w =
      logHalfFrame w * weightedSecondOrderCoefficient A H f (Complex.exp w) := by
  unfold weightedSecondOrderCoefficient
  rw [logSpinMetric_weighted_derivative H f w hf hD]
  unfold logAreaCoefficient logSpinMetricCoefficient
  have hb := logHalfFrame_ne_zero w
  have hbs : star (logHalfFrame w) ≠ 0 := star_ne_zero.mpr hb
  rw [← logHalfFrame_square w, star_pow]
  field_simp
open TopologicalSpace
open scoped ContDiff Distributions

theorem weightedSecondOrder_test (Ω : Opens ℂ) (A H : ℂ → ℝ)
    (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (u : 𝓓(Ω,ℂ)) (z : ℂ) :
    4 * chartWeightedDbarAdjointTest A H hA hH hApos hHpos (chartDbar Ω u) z =
      weightedSecondOrderCoefficient (fun w => (A w : ℂ)) (fun w => (H w : ℂ)) u z := by
  rw [chartWeightedDbarAdjointTest_apply]
  unfold weightedSecondOrderCoefficient chartComplementaryCoefficient
  change 4 * (-(((A z * H z : ℝ) : ℂ)⁻¹ *
    ((2 : ℂ)⁻¹ * (fderiv ℝ (fun w => (H w : ℂ) * localDbar u w) z 1 -
      Complex.I * fderiv ℝ (fun w => (H w : ℂ) * localDbar u w) z Complex.I)))) = _
  push_cast
  ring
end ArithCoh.Jorgenson.Degeneration.Spin


