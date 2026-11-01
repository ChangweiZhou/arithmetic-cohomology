module
public import RequestProject.Jorgenson.Degeneration.SpinCentralSmoothCutoff
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinSecondGraphMaps
@[expose] public noncomputable section
open scoped ContDiff Distributions
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem centralGaussianCutoff_graph_range (τ : Plumbing.Parameter) (n : ℤ)
    (ψ : 𝓓(centralLogStrip τ,ℂ)) {t : ℝ} (ht : 0 < t) (f : RadialTest) :
    ∃ g ∈ (Plumbing.plumbingSpinCentralRadialSecondGraphLinear τ n).range,
      g.val.1 = radialBoundedMultiplier
        (radialTestBoundedContinuous (plumbingRadialTest τ (centralProfile τ ψ)))
          (radialGaussianOperator t ht (testL2 f)) := by
  let v := centralSmoothCutoffLogTest τ ψ (radialGaussianSmoothedTest t f)
    (radialGaussianSmoothedTest_contDiff t f)
  refine ⟨Plumbing.plumbingSpinCentralRadialSecondGraphLinear τ n v,⟨v,rfl⟩,?_⟩
  change testL2 (plumbingRadialTest τ (centralProfile τ v)) = _
  exact (centralGaussianCutoff_actualTest τ ψ ht f).symm

theorem centralGaussianCutoff_mem_originalDomain (τ : Plumbing.Parameter) (n : ℤ)
    (ψ : 𝓓(centralLogStrip τ,ℂ)) {t : ℝ} (ht : 0 < t) (f : RadialTest) :
    radialBoundedMultiplier
      (radialTestBoundedContinuous (plumbingRadialTest τ (centralProfile τ ψ)))
        (radialGaussianOperator t ht (testL2 f)) ∈
      (closedRadialLaplacian (2*Real.pi*(Real.pi/τ.logLength))
        (Cylinder.frequency n (1/2)) (plumbingModeLength_ne_zero τ)).domain := by
  obtain ⟨g,_,hg⟩ := centralGaussianCutoff_graph_range τ n ψ ht f
  rw [← hg]
  exact LinearPMap.mem_domain_of_mem_graph g.property
end ArithCoh.Jorgenson.Degeneration.Spin
