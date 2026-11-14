module
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianEvolution
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianDomain
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # The actual Gaussian integral smooths original tests in the original domain -/
@[expose] public noncomputable section
open MeasureTheory
open scoped ContDiff Convolution
namespace ArithCoh.Jorgenson.Degeneration.Spin

def radialGaussianSmoothedTest (t : ℝ) (f : RadialTest) : ℝ → ℂ :=
  convolution f (radialComplexGaussian t 0) (ContinuousLinearMap.mul ℝ ℂ) volume

theorem radialGaussian_origin_translation (t x y : ℝ) :
    radialComplexGaussian t 0 (x - y) = (radialGaussianKernel t x y : ℂ) := by
  unfold radialComplexGaussian radialGaussianKernel ProbabilityTheory.gaussianPDFReal
  congr 3
  ring

theorem radialGaussianSmoothedTest_integral (t : ℝ) (f : RadialTest) (x : ℝ) :
    radialGaussianSmoothedTest t f x = ∫ y, (radialGaussianKernel t x y : ℂ) * f y := by
  unfold radialGaussianSmoothedTest
  rw [convolution_def]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    change f y * radialComplexGaussian t 0 (x - y) = _
    rw [radialGaussian_origin_translation, mul_comm]

theorem radialGaussianSmoothedTest_contDiff (t : ℝ) (f : RadialTest) :
    ContDiff ℝ ∞ (radialGaussianSmoothedTest t f) := by
  apply f.hasCompactSupport.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℂ) f.contDiff
  exact (radialComplexGaussian_contDiff t 0).continuous.locallyIntegrable

theorem radialGaussianSmoothedTest_hasDerivAt (t : ℝ) (f : RadialTest) (x : ℝ) :
    HasDerivAt (radialGaussianSmoothedTest t f)
      (radialGaussianSmoothedTest t (testDeriv f) x) x := by
  exact f.hasCompactSupport.hasDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℂ)
    (f.contDiff.of_le (by simp)) (radialComplexGaussian_contDiff t 0).continuous.locallyIntegrable x

theorem radialGaussianSmoothedTest_ae {t : ℝ} (ht : 0 < t) (f : RadialTest) :
    (radialGaussianOperator t ht (testL2 f) : ℝ → ℂ) =ᵐ[volume] radialGaussianSmoothedTest t f := by
  filter_upwards [radialGaussianOperator_ae t ht (testL2 f)] with x hx
  rw [hx, radialGaussianSmoothedTest_integral]
  apply integral_congr_ae
  exact (coeFn_testL2 f).mono fun y hy => congrArg (fun z : ℂ => (radialGaussianKernel t x y : ℂ) * z) hy

theorem radialGaussianSmoothedTest_memLp {t : ℝ} (ht : 0 < t) (f : RadialTest) :
    MemLp (radialGaussianSmoothedTest t f) 2 volume :=
  (Lp.memLp (radialGaussianOperator t ht (testL2 f))).ae_eq (radialGaussianSmoothedTest_ae ht f)

theorem radialGaussianSmoothedTest_toLp {t : ℝ} (ht : 0 < t) (f : RadialTest) :
    (radialGaussianSmoothedTest_memLp ht f).toLp (radialGaussianSmoothedTest t f) =
      radialGaussianOperator t ht (testL2 f) := by
  apply Lp.ext
  exact (radialGaussianSmoothedTest_memLp ht f).coeFn_toLp.trans
    (radialGaussianSmoothedTest_ae ht f).symm

theorem radialGaussianSmoothedTest_deriv (t : ℝ) (f : RadialTest) :
    deriv (radialGaussianSmoothedTest t f) = radialGaussianSmoothedTest t (testDeriv f) :=
  funext fun x => (radialGaussianSmoothedTest_hasDerivAt t f x).deriv

end ArithCoh.Jorgenson.Degeneration.Spin
