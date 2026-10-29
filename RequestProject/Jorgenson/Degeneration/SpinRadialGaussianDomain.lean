module
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianL2
public import Mathlib.Analysis.Complex.RealDeriv

/-! # Actual Gaussian columns in the original unbounded free radial domain -/
@[expose] public noncomputable section
open MeasureTheory
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Spin

def radialComplexGaussian (t x r : ℝ) : ℂ := radialGaussianKernel t x r

theorem radialComplexGaussian_contDiff (t x : ℝ) :
    ContDiff ℝ ∞ (radialComplexGaussian t x) :=
  Complex.ofRealCLM.contDiff.comp (radialGaussianKernel_contDiff t x)

theorem radialComplexGaussian_deriv {t : ℝ} (ht : 0 < t) (x r : ℝ) :
    deriv (radialComplexGaussian t x) r = (deriv (radialGaussianKernel t x) r : ℝ) := by
  exact ((radialGaussianKernel_spatial_hasDerivAt ht x r).ofReal_comp).deriv.trans
    (congrArg Complex.ofReal (radialGaussianKernel_spatial_hasDerivAt ht x r).deriv.symm)

theorem radialComplexGaussian_second {t : ℝ} (ht : 0 < t) (x r : ℝ) :
    deriv (deriv (radialComplexGaussian t x)) r =
      (deriv (deriv (radialGaussianKernel t x)) r : ℝ) := by
  have he : deriv (radialComplexGaussian t x) =
      fun r => ((deriv (radialGaussianKernel t x) r : ℝ) : ℂ) :=
    funext (radialComplexGaussian_deriv ht x)
  rw [he]
  exact ((radialGaussianKernel_second_hasDerivAt ht x r).ofReal_comp).deriv.trans
    (congrArg Complex.ofReal (radialGaussianKernel_second_hasDerivAt ht x r).deriv.symm)

theorem radialComplexGaussian_memLp {t : ℝ} (ht : 0 < t) (x : ℝ) :
    MemLp (radialComplexGaussian t x) 2 volume :=
  (radialGaussianKernel_memLp ht x).ofReal

theorem radialComplexGaussian_deriv_memLp {t : ℝ} (ht : 0 < t) (x : ℝ) :
    MemLp (deriv (radialComplexGaussian t x)) 2 volume := by
  have he := funext (radialComplexGaussian_deriv ht x)
  rw [he]
  exact (radialGaussianKernel_deriv_memLp ht x).ofReal

theorem radialComplexGaussian_second_memLp {t : ℝ} (ht : 0 < t) (x : ℝ) :
    MemLp (deriv (deriv (radialComplexGaussian t x))) 2 volume := by
  have he := funext (radialComplexGaussian_second ht x)
  rw [he]
  exact (radialGaussianKernel_second_memLp ht x).ofReal

/-- A column of the literal printed Gaussian belongs to the SAME original free
radial Laplacian domain, with action minus the literal spatial second derivative. -/
theorem radialGaussianColumn_original_domain_action (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∃ hu : (radialComplexGaussian_memLp ht x).toLp (radialComplexGaussian t x) ∈
        (closedRadialLaplacian ℓ 0 hℓ).domain,
      closedRadialLaplacian ℓ 0 hℓ
        ⟨(radialComplexGaussian_memLp ht x).toLp (radialComplexGaussian t x), hu⟩ =
      -(radialComplexGaussian_second_memLp ht x).toLp
        (deriv (deriv (radialComplexGaussian t x))) :=
  smooth_mem_freeLaplacian ℓ hℓ _ (radialComplexGaussian_contDiff t x)
    (radialComplexGaussian_memLp ht x) (radialComplexGaussian_deriv_memLp ht x)
    (radialComplexGaussian_second_memLp ht x)

end ArithCoh.Jorgenson.Degeneration.Spin
