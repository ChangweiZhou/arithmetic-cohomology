module
public import RequestProject.Jorgenson.Degeneration.SpinRadialBoundedMultiplier

/-! # Cutoff multiplication preserves the SAME original closed spin factor graph -/
@[expose] public noncomputable section
open MeasureTheory Set Filter
namespace ArithCoh.Jorgenson.Degeneration.Spin

def radialTestProduct (φ f : RadialTest) : RadialTest :=
  ⟨fun r => φ r * f r,φ.contDiff.mul f.contDiff,φ.hasCompactSupport.mul_right,subset_univ _⟩

theorem radialBoundedMultiplier_onTest (φ f : RadialTest) :
    radialBoundedMultiplier (radialTestBoundedContinuous φ) (testL2 f) =
      testL2 (radialTestProduct φ f) := by
  apply Lp.ext
  filter_upwards [radialBoundedMultiplier_ae (radialTestBoundedContinuous φ) (testL2 f),
    coeFn_testL2 f,coeFn_testL2 (radialTestProduct φ f)] with r h1 h2 h3
  rw [h1,h2,h3]
  rfl

theorem testFactor_radialTestProduct (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (φ f : RadialTest) :
    testFactor ℓ k hℓ (radialTestProduct φ f) =
      radialTestProduct φ (testFactor ℓ k hℓ f) + radialTestProduct (testDeriv φ) f := by
  apply TestFunction.ext
  intro r
  have hd := (((contDiff_infty_iff_deriv.mp φ.contDiff).1 r).hasDerivAt).mul
    (((contDiff_infty_iff_deriv.mp f.contDiff).1 r).hasDerivAt)
  have he : deriv (radialTestProduct φ f) r = deriv φ r * f r + φ r * deriv f r := hd.deriv
  change deriv (radialTestProduct φ f) r - (superpotential ℓ k r : ℂ) * (φ r * f r) =
    φ r * (deriv f r - (superpotential ℓ k r : ℂ) * f r) + deriv φ r * f r
  rw [he]
  ring

def radialCutoffGraphMap (φ : RadialTest) :
    (RadialL2 × RadialL2) →L[ℂ] (RadialL2 × RadialL2) :=
  ((radialBoundedMultiplier (radialTestBoundedContinuous φ)).comp
    (ContinuousLinearMap.fst ℂ RadialL2 RadialL2)).prod
      (((radialBoundedMultiplier (radialTestBoundedContinuous φ)).comp
        (ContinuousLinearMap.snd ℂ RadialL2 RadialL2)) +
       ((radialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ))).comp
        (ContinuousLinearMap.fst ℂ RadialL2 RadialL2)))

theorem radialCutoffGraphMap_test (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (φ f : RadialTest) :
    radialCutoffGraphMap φ (factorTestGraph ℓ k hℓ f) =
      factorTestGraph ℓ k hℓ (radialTestProduct φ f) := by
  apply Prod.ext
  · change radialBoundedMultiplier (radialTestBoundedContinuous φ) (testL2 f) = _
    exact radialBoundedMultiplier_onTest φ f
  · change radialBoundedMultiplier (radialTestBoundedContinuous φ) (testL2 (testFactor ℓ k hℓ f)) +
      radialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ)) (testL2 f) = _
    rw [radialBoundedMultiplier_onTest,radialBoundedMultiplier_onTest,← testL2_add,
      ← testFactor_radialTestProduct]
    rfl

theorem radialCutoffGraphMap_mem (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (φ : RadialTest)
    {p : RadialL2 × RadialL2} (hp : p ∈ factorClosedGraph ℓ k hℓ) :
    radialCutoffGraphMap φ p ∈ factorClosedGraph ℓ k hℓ := by
  have hc : IsClosed {q | radialCutoffGraphMap φ q ∈ factorClosedGraph ℓ k hℓ} :=
    (LinearMap.range (factorTestGraph ℓ k hℓ)).isClosed_topologicalClosure.preimage
      (radialCutoffGraphMap φ).continuous
  apply (closure_minimal (s := range (factorTestGraph ℓ k hℓ)) ?_ hc) hp
  rintro _ ⟨f,rfl⟩
  change radialCutoffGraphMap φ (factorTestGraph ℓ k hℓ f) ∈ factorClosedGraph ℓ k hℓ
  rw [radialCutoffGraphMap_test]
  exact factorTestGraph_mem ℓ k hℓ _

/-- Exact original cutoff domain and Leibniz action, derived from original graph
closure rather than supplied as an unbounded-domain compatibility premise. -/
theorem closedFactor_cutoff_domain_action (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (φ : RadialTest)
    (u : (closedFactor ℓ k hℓ).domain) :
    ∃ hd : radialBoundedMultiplier (radialTestBoundedContinuous φ) (u : RadialL2) ∈
        (closedFactor ℓ k hℓ).domain,
      closedFactor ℓ k hℓ
        ⟨radialBoundedMultiplier (radialTestBoundedContinuous φ) (u : RadialL2),hd⟩ =
      radialBoundedMultiplier (radialTestBoundedContinuous φ) (closedFactor ℓ k hℓ u) +
        radialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ)) (u : RadialL2) := by
  have hp : ((u : RadialL2),closedFactor ℓ k hℓ u) ∈ factorClosedGraph ℓ k hℓ := by
    rw [← closedFactor_graph]
    exact (closedFactor ℓ k hℓ).mem_graph u
  have hh := radialCutoffGraphMap_mem ℓ k hℓ φ hp
  change (radialBoundedMultiplier (radialTestBoundedContinuous φ) (u : RadialL2),
    radialBoundedMultiplier (radialTestBoundedContinuous φ) (closedFactor ℓ k hℓ u) +
      radialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ)) (u : RadialL2)) ∈ _ at hh
  rw [← closedFactor_graph] at hh
  have hd := LinearPMap.mem_domain_of_mem_graph hh
  refine ⟨hd,?_⟩
  exact (closedFactor ℓ k hℓ).mem_graph_snd_inj ((closedFactor ℓ k hℓ).mem_graph _) hh rfl

end ArithCoh.Jorgenson.Degeneration.Spin
