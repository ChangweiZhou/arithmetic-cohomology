module
public import RequestProject.Jorgenson.Degeneration.SpinCentralCutoffTransfer
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianSmoothing
@[expose] public noncomputable section
open Set TopologicalSpace MeasureTheory
open scoped ContDiff Distributions
namespace ArithCoh.Jorgenson.Degeneration.Spin

def centralSmoothCutoffLogTest (τ : Plumbing.Parameter) (ψ : 𝓓(centralLogStrip τ,ℂ))
    (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) : 𝓓(centralLogStrip τ,ℂ) :=
  realChartSmoothMultiplierTest (fun s => f (inverseOrientedCoordinate (Real.pi/τ.logLength) s))
    (hf.comp_contDiffOn (inverseFermi_central_smooth τ)) ψ

theorem centralSmoothCutoffLogTest_radial (τ : Plumbing.Parameter)
    (ψ : 𝓓(centralLogStrip τ,ℂ)) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    plumbingRadialTest τ (centralProfile τ (centralSmoothCutoffLogTest τ ψ f hf)) r =
      plumbingRadialTest τ (centralProfile τ ψ) r * f r := by
  change f (inverseOrientedCoordinate (Real.pi/τ.logLength)
    (orientedCoordinate (Real.pi/τ.logLength) r)) * ψ (orientedCoordinate (Real.pi/τ.logLength) r) =
      ψ (orientedCoordinate (Real.pi/τ.logLength) r) * f r
  rw [inverseOrientedCoordinate_oriented (div_pos Real.pi_pos τ.logLength_pos)]
  ring

theorem centralSmoothCutoffLogTest_multiplier (τ : Plumbing.Parameter)
    (ψ : 𝓓(centralLogStrip τ,ℂ)) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hL2 : MemLp f 2 volume) :
    radialBoundedMultiplier
      (radialTestBoundedContinuous (plumbingRadialTest τ (centralProfile τ ψ))) (hL2.toLp f) =
      testL2 (plumbingRadialTest τ (centralProfile τ (centralSmoothCutoffLogTest τ ψ f hf))) := by
  apply Lp.ext
  filter_upwards [radialBoundedMultiplier_ae
      (radialTestBoundedContinuous (plumbingRadialTest τ (centralProfile τ ψ))) (hL2.toLp f),
    hL2.coeFn_toLp, coeFn_testL2
      (plumbingRadialTest τ (centralProfile τ (centralSmoothCutoffLogTest τ ψ f hf)))] with r h1 h2 h3
  rw [h1,h2,h3,centralSmoothCutoffLogTest_radial]
  rfl
theorem centralGaussianCutoff_actualTest (τ : Plumbing.Parameter)
    (ψ : 𝓓(centralLogStrip τ,ℂ)) {t : ℝ} (ht : 0 < t) (f : RadialTest) :
    radialBoundedMultiplier
      (radialTestBoundedContinuous (plumbingRadialTest τ (centralProfile τ ψ)))
        (radialGaussianOperator t ht (testL2 f)) =
      testL2 (plumbingRadialTest τ (centralProfile τ
        (centralSmoothCutoffLogTest τ ψ (radialGaussianSmoothedTest t f)
          (radialGaussianSmoothedTest_contDiff t f)))) := by
  rw [← radialGaussianSmoothedTest_toLp ht f]
  exact centralSmoothCutoffLogTest_multiplier τ ψ _ _ _

end ArithCoh.Jorgenson.Degeneration.Spin
