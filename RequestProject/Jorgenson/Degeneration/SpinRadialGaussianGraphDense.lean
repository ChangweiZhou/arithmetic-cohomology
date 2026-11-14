module
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianGraphInitial
@[expose] public noncomputable section
open Filter Topology Set
namespace ArithCoh.Jorgenson.Degeneration.Spin

def positiveGaussianTestGraphs : Set (RadialL2 × RadialL2) :=
  Set.range (fun p : {t : ℝ // 0 < t} × RadialTest =>
    (radialGaussianOperator p.1.val p.1.property (testL2 p.2),
      -radialGaussianSecondOperator p.1.val p.1.property (testL2 p.2)))

theorem originalFreeGraph_gaussian_test_dense (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    (v : (closedRadialLaplacian ℓ 0 hℓ).domain) :
    ((v : RadialL2),closedRadialLaplacian ℓ 0 hℓ v) ∈ closure positiveGaussianTestGraphs := by
  apply isClosed_closure.mem_of_tendsto (radialGaussianOriginalGraphCurve_initial ℓ hℓ v)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : 0 < t := ht
  have hi : (radialGaussianOriginalGraphCurve ℓ hℓ v t).1 =
      radialGaussianOperator t ht (v : RadialL2) := by
    exact congrArg (fun A => A (v : RadialL2)) (radialGaussianEvolution_positive ht)
  have he : radialGaussianOriginalGraphCurve ℓ hℓ v t =
      (radialGaussianOperator t ht (v : RadialL2),
        -radialGaussianSecondOperator t ht (v : RadialL2)) :=
    Prod.ext hi ((closedRadialLaplacian ℓ 0 hℓ).mem_graph_snd_inj'
      (radialGaussianOriginalGraphCurve_mem ℓ hℓ v ht)
      (radialGaussianOperator_full_original_graph ℓ hℓ ht v) hi)
  rw [he]
  apply closure_mono (t := positiveGaussianTestGraphs) ?_ (radialGaussianGraph_test_dense ht v)
  rintro _ ⟨f,rfl⟩
  exact ⟨(⟨t,ht⟩,f),rfl⟩
end ArithCoh.Jorgenson.Degeneration.Spin
