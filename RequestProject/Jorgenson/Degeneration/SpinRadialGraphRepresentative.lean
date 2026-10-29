module
public import RequestProject.Jorgenson.Degeneration.SpinRadialTestSobolev
public import RequestProject.Jorgenson.Degeneration.SpinRadialClosedFactor
public import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported
public import Mathlib.Analysis.Normed.Operator.Extend

/-! # Continuous bounded representatives from the SAME original free graph -/
@[expose] public noncomputable section
open MeasureTheory Set Filter
namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (ℓ : ℝ) (hℓ : ℓ ≠ 0)

theorem testFactor_zero_eq_deriv (f : RadialTest) : testFactor ℓ 0 hℓ f = testDeriv f := by
  ext r
  simp only [testFactor_apply,testDeriv_apply,superpotential,zero_div,Complex.ofReal_zero,
    zero_mul,sub_zero]

def radialFreeTestGraph : RadialTest →ₗ[ℂ] factorClosedGraph ℓ 0 hℓ :=
  (factorTestGraph ℓ 0 hℓ).codRestrict _ (fun f => factorTestGraph_mem ℓ 0 hℓ f)

theorem radialFreeTestGraph_denseRange : DenseRange (radialFreeTestGraph ℓ hℓ) := by
  intro u
  have hc : IsClosed ((Subtype.val : factorClosedGraph ℓ 0 hℓ → RadialL2 × RadialL2) ''
      closure (range (radialFreeTestGraph ℓ hℓ))) :=
    (LinearMap.range (factorTestGraph ℓ 0 hℓ)).isClosed_topologicalClosure.isClosedMap_subtype_val
      _ isClosed_closure
  have hh : range (factorTestGraph ℓ 0 hℓ) ⊆
      (Subtype.val : factorClosedGraph ℓ 0 hℓ → RadialL2 × RadialL2) ''
        closure (range (radialFreeTestGraph ℓ hℓ)) := by
    rintro _ ⟨f,rfl⟩
    exact ⟨radialFreeTestGraph ℓ hℓ f,subset_closure ⟨f,rfl⟩,rfl⟩
  have hu := closure_minimal hh hc u.property
  obtain ⟨v,hv,hvu⟩ := hu
  have he : v = u := Subtype.ext hvu
  simpa only [he] using hv

def radialTestBoundedContinuous : RadialTest →ₗ[ℂ] (BoundedContinuousFunction ℝ ℂ) where
  toFun f := ofCompactSupport f f.contDiff.continuous f.hasCompactSupport
  map_add' f g := by ext r; rfl
  map_smul' c f := by ext r; rfl

theorem radialTestBoundedContinuous_graph_bound (f : RadialTest) :
    ‖radialTestBoundedContinuous f‖ ≤ 2 * ‖radialFreeTestGraph ℓ hℓ f‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro r
  have hh := radialTest_point_energy f r
  have he : (radialFreeTestGraph ℓ hℓ f : RadialL2 × RadialL2) =
      (testL2 f,testL2 (testDeriv f)) := by
    change (testL2 f,testL2 (testFactor ℓ 0 hℓ f)) = _
    rw [testFactor_zero_eq_deriv]
  have h1 : ‖testL2 f‖ ≤ ‖radialFreeTestGraph ℓ hℓ f‖ := by
    change ‖testL2 f‖ ≤ ‖(radialFreeTestGraph ℓ hℓ f : RadialL2 × RadialL2)‖
    rw [he,Prod.norm_def]
    exact le_max_left _ _
  have h2 : ‖testL2 (testDeriv f)‖ ≤ ‖radialFreeTestGraph ℓ hℓ f‖ := by
    change ‖testL2 (testDeriv f)‖ ≤ ‖(radialFreeTestGraph ℓ hℓ f : RadialL2 × RadialL2)‖
    rw [he,Prod.norm_def]
    exact le_max_right _ _
  change ‖f r‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have hs1 := mul_self_le_mul_self (norm_nonneg _) h1
  have hs2 := mul_self_le_mul_self (norm_nonneg _) h2
  nlinarith [sq_nonneg (‖radialFreeTestGraph ℓ hℓ f‖)]

/-- Bounded continuous representative extension of actual compact smooth tests,
on the SAME original graph closure. Its L2 identification is proved separately. -/
def radialFreeGraphRepresentative : factorClosedGraph ℓ 0 hℓ →L[ℂ] (BoundedContinuousFunction ℝ ℂ) :=
  radialTestBoundedContinuous.extendOfNorm (radialFreeTestGraph ℓ hℓ)

theorem radialFreeGraphRepresentative_test (f : RadialTest) :
    radialFreeGraphRepresentative ℓ hℓ (radialFreeTestGraph ℓ hℓ f) =
      radialTestBoundedContinuous f :=
  LinearMap.extendOfNorm_eq (radialFreeTestGraph_denseRange ℓ hℓ)
    ⟨2,radialTestBoundedContinuous_graph_bound ℓ hℓ⟩ f

theorem radialFreeGraphRepresentative_norm (u : factorClosedGraph ℓ 0 hℓ) :
    ‖radialFreeGraphRepresentative ℓ hℓ u‖ ≤ 2 * ‖u‖ :=
  LinearMap.norm_extendOfNorm_apply_le (radialFreeTestGraph_denseRange ℓ hℓ) 2
    (radialTestBoundedContinuous_graph_bound ℓ hℓ) u

end ArithCoh.Jorgenson.Degeneration.Spin
