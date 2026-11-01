module
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianJetL1
public import RequestProject.Jorgenson.Degeneration.SpinRadialProfileTestTransfer
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianOperatorDomain

/-! # Full original unbounded-domain smoothing of the actual Gaussian integral -/
@[expose] public noncomputable section
open MeasureTheory Set Topology
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem radialGaussianSecondOperator_test {t : ℝ} (ht : 0 < t) (f : RadialTest) :
    radialGaussianSecondOperator t ht (testL2 f) =
      radialGaussianOperator t ht (testL2 (testDeriv (testDeriv f))) := by
  apply Lp.ext
  filter_upwards [radialGaussianSecondOperator_ae t ht (testL2 f),
    radialGaussianOperator_ae t ht (testL2 (testDeriv (testDeriv f)))] with x h1 h2
  rw [h1, h2]
  calc
    _ = ∫ y, deriv (deriv (radialComplexGaussian t 0)) (x - y) * f y :=
      integral_congr_ae ((coeFn_testL2 f).mono fun y hy => by rw [hy])
    _ = ∫ y, radialComplexGaussian t 0 (x - y) * testDeriv (testDeriv f) y :=
      radialProfile_second_test_transfer _ (radialComplexGaussian_contDiff t 0) x f
    _ = _ := integral_congr_ae ((coeFn_testL2 (testDeriv (testDeriv f))).mono fun y hy => by
      change radialComplexGaussian t 0 (x - y) * _ = _
      rw [hy, radialGaussian_origin_translation])

/-- ALL actual L² inputs are smoothed into the SAME original free radial
Laplacian domain. The actual unbounded action is the literal second-jet kernel
operator. The proof closes the original graph using dense original tests. -/
theorem radialGaussianOperator_full_original_graph (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (u : RadialL2) :
    (radialGaussianOperator t ht u, -radialGaussianSecondOperator t ht u) ∈
      (closedRadialLaplacian ℓ 0 hℓ).graph := by
  have hc : IsClosed {v : RadialL2 |
      (radialGaussianOperator t ht v, -radialGaussianSecondOperator t ht v) ∈
        (closedRadialLaplacian ℓ 0 hℓ).graph} :=
    (closedRadialLaplacian_isClosed ℓ 0 hℓ).preimage (by fun_prop)
  change u ∈ {v : RadialL2 | (radialGaussianOperator t ht v, -radialGaussianSecondOperator t ht v) ∈
    (closedRadialLaplacian ℓ 0 hℓ).graph}
  refine denseRange_testL2.induction_on (p := fun v =>
    (radialGaussianOperator t ht v, -radialGaussianSecondOperator t ht v) ∈
      (closedRadialLaplacian ℓ 0 hℓ).graph) u hc ?_
  intro f
  obtain ⟨hu, he⟩ := radialGaussianOperator_original_test_domain_action ℓ hℓ ht f
  have hh := (closedRadialLaplacian ℓ 0 hℓ).mem_graph ⟨radialGaussianOperator t ht (testL2 f), hu⟩
  rw [he, ← radialGaussianSecondOperator_test ht f] at hh
  exact hh

theorem radialGaussianOperator_full_original_domain (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (u : RadialL2) :
    radialGaussianOperator t ht u ∈ (closedRadialLaplacian ℓ 0 hℓ).domain :=
  LinearPMap.mem_domain_of_mem_graph (radialGaussianOperator_full_original_graph ℓ hℓ ht u)

theorem radialGaussianOperator_full_original_action (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (u : RadialL2) :
    closedRadialLaplacian ℓ 0 hℓ
      ⟨radialGaussianOperator t ht u, radialGaussianOperator_full_original_domain ℓ hℓ ht u⟩ =
      -radialGaussianSecondOperator t ht u := by
  apply (closedRadialLaplacian ℓ 0 hℓ).mem_graph_snd_inj
    ((closedRadialLaplacian ℓ 0 hℓ).mem_graph
      ⟨radialGaussianOperator t ht u, radialGaussianOperator_full_original_domain ℓ hℓ ht u⟩)
    (radialGaussianOperator_full_original_graph ℓ hℓ ht u)
  rfl

end ArithCoh.Jorgenson.Degeneration.Spin
