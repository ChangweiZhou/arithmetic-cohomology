module
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianResolvent
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianFullDomain
@[expose] public noncomputable section
open Filter Topology
namespace ArithCoh.Jorgenson.Degeneration.Spin

def radialGaussianOriginalGraphCurve (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    (v : (closedRadialLaplacian ℓ 0 hℓ).domain) (t : ℝ) : RadialL2 × RadialL2 :=
  (radialGaussianEvolution t (v : RadialL2),
    radialGaussianEvolution t (closedRadialLaplacian ℓ 0 hℓ v))

theorem radialGaussianOriginalGraphCurve_mem (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    (v : (closedRadialLaplacian ℓ 0 hℓ).domain) {t : ℝ} (ht : 0 < t) :
    radialGaussianOriginalGraphCurve ℓ hℓ v t ∈ (closedRadialLaplacian ℓ 0 hℓ).graph := by
  have h := (closedRadialLaplacian ℓ 0 hℓ).mem_graph
    ⟨radialGaussianEvolution t (v : RadialL2), radialGaussianEvolution_mem_originalDomain ℓ hℓ ht v⟩
  rwa [radialGaussianEvolution_laplacian_commutes ℓ hℓ ht v] at h

theorem radialGaussianOriginalGraphCurve_initial (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    (v : (closedRadialLaplacian ℓ 0 hℓ).domain) :
    Tendsto (radialGaussianOriginalGraphCurve ℓ hℓ v) (𝓝[>] (0 : ℝ))
      (𝓝 ((v : RadialL2),closedRadialLaplacian ℓ 0 hℓ v)) :=
  (radialGaussianEvolution_initial (v : RadialL2)).prodMk_nhds
    (radialGaussianEvolution_initial (closedRadialLaplacian ℓ 0 hℓ v))
theorem radialGaussianGraph_test_dense {t : ℝ} (ht : 0 < t) (u : RadialL2) :
    (radialGaussianOperator t ht u,-radialGaussianSecondOperator t ht u) ∈
      closure (Set.range (fun f : RadialTest =>
        (radialGaussianOperator t ht (testL2 f),
          -radialGaussianSecondOperator t ht (testL2 f)))) := by
  let C := closure (Set.range (fun f : RadialTest =>
    (radialGaussianOperator t ht (testL2 f),
      -radialGaussianSecondOperator t ht (testL2 f))))
  apply denseRange_testL2.induction_on (p := fun v =>
    (radialGaussianOperator t ht v,-radialGaussianSecondOperator t ht v) ∈ C) u
  · exact isClosed_closure.preimage (by fun_prop)
  · intro f
    exact subset_closure ⟨f,rfl⟩

end ArithCoh.Jorgenson.Degeneration.Spin
