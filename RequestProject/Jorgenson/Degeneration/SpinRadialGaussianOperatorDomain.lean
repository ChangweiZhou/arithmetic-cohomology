module
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianSmoothing

/-! # The literal Schur Gaussian operator on the original Laplacian test domain -/
@[expose] public noncomputable section
open MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem radialGaussianSmoothedTest_deriv_memLp {t : ℝ} (ht : 0 < t) (f : RadialTest) :
    MemLp (deriv (radialGaussianSmoothedTest t f)) 2 volume := by
  rw [radialGaussianSmoothedTest_deriv]
  exact radialGaussianSmoothedTest_memLp ht (testDeriv f)

theorem radialGaussianSmoothedTest_second_memLp {t : ℝ} (ht : 0 < t) (f : RadialTest) :
    MemLp (deriv (deriv (radialGaussianSmoothedTest t f))) 2 volume := by
  rw [radialGaussianSmoothedTest_deriv, radialGaussianSmoothedTest_deriv]
  exact radialGaussianSmoothedTest_memLp ht (testDeriv (testDeriv f))

/-- The literal Gaussian integral operator sends every original compact smooth
test into the SAME original free Laplacian domain. Its action is the Gaussian
integral of minus the original second derivative, with no changed realization. -/
theorem radialGaussianOperator_original_test_domain_action (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (f : RadialTest) :
    ∃ hu : radialGaussianOperator t ht (testL2 f) ∈ (closedRadialLaplacian ℓ 0 hℓ).domain,
      closedRadialLaplacian ℓ 0 hℓ ⟨radialGaussianOperator t ht (testL2 f), hu⟩ =
        -radialGaussianOperator t ht (testL2 (testDeriv (testDeriv f))) := by
  obtain ⟨hu, hL⟩ := smooth_mem_freeLaplacian ℓ hℓ (radialGaussianSmoothedTest t f)
    (radialGaussianSmoothedTest_contDiff t f) (radialGaussianSmoothedTest_memLp ht f)
    (radialGaussianSmoothedTest_deriv_memLp ht f) (radialGaussianSmoothedTest_second_memLp ht f)
  have he := radialGaussianSmoothedTest_toLp ht f
  have hd : radialGaussianOperator t ht (testL2 f) ∈ (closedRadialLaplacian ℓ 0 hℓ).domain := he ▸ hu
  refine ⟨hd, ?_⟩
  have he2 : (radialGaussianSmoothedTest_second_memLp ht f).toLp
      (deriv (deriv (radialGaussianSmoothedTest t f))) =
      radialGaussianOperator t ht (testL2 (testDeriv (testDeriv f))) := by
    have hefun : deriv (deriv (radialGaussianSmoothedTest t f)) =
        radialGaussianSmoothedTest t (testDeriv (testDeriv f)) := by
      rw [radialGaussianSmoothedTest_deriv, radialGaussianSmoothedTest_deriv]
    apply Lp.ext
    exact ((radialGaussianSmoothedTest_second_memLp ht f).coeFn_toLp.trans
      (ae_of_all _ (congrFun hefun))).trans
      (radialGaussianSmoothedTest_ae ht (testDeriv (testDeriv f))).symm
  rw [← he2]
  convert hL using 1
  exact congrArg (closedRadialLaplacian ℓ 0 hℓ) (Subtype.ext he.symm)

end ArithCoh.Jorgenson.Degeneration.Spin
