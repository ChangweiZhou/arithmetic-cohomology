module
public import RequestProject.Jorgenson.Degeneration.SpinRadialCutoffTest
public import RequestProject.Jorgenson.Degeneration.SpinRadialL2Dominated
public import RequestProject.Jorgenson.Degeneration.SpinRadialClosedFactor

/-! # Smooth L² functions with L² derivative belong to the original free graph

Both graph coordinates are approximated by the SAME compact smooth tests. The
closed-domain membership is produced as a limit in the actual L² × L² graph.
-/
@[expose] public noncomputable section
open Set Topology Filter MeasureTheory
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (f : ℝ → ℂ) (hc : ContDiff ℝ ∞ f)
  (hf : MemLp f 2 (volume : Measure ℝ)) (hd : MemLp (deriv f) 2 volume)
include hc hf

theorem radialCutoffTest_L2_tendsto :
    Tendsto (fun n => testL2 (radialCutoffTest f hc n)) atTop (𝓝 (hf.toLp f)) := by
  apply radialL2_tendsto_of_dominated (fun n => radialCutoffTest f hc n) f
    (fun n => test_memLp _) hf (fun r => ‖f r‖ ^ 2)
    ((memLp_two_iff_integrable_sq_norm hf.1).mp hf)
  · intro n
    exact Eventually.of_forall fun r => by
      simpa only [pow_two] using mul_self_le_mul_self (norm_nonneg _)
        (radialCutoffTest_error_bound f hc n r)
  · exact Eventually.of_forall (radialCutoffTest_tendsto f hc)

theorem radialCutoffTest_deriv_L2_tendsto :
    Tendsto (fun n => testL2 (testDeriv (radialCutoffTest f hc n))) atTop (𝓝 (hd.toLp (deriv f))) := by
  let B : ℝ → ℝ := fun r => radialCutoffDerivativeBound * ‖f r‖ + ‖deriv f r‖
  have hB : MemLp B 2 volume := by
    simpa only [B, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      (hf.norm.const_smul radialCutoffDerivativeBound).add hd.norm
  apply radialL2_tendsto_of_dominated (fun n => testDeriv (radialCutoffTest f hc n)) (deriv f)
    (fun n => test_memLp _) hd (fun r => B r ^ 2)
    ((memLp_two_iff_integrable_sq hB.1).mp hB)
  · intro n
    exact Eventually.of_forall fun r => by
      simpa only [pow_two] using mul_self_le_mul_self (norm_nonneg _)
        (radialCutoffTest_deriv_error_bound f hc n r)
  · exact Eventually.of_forall (radialCutoffTest_deriv_tendsto f hc)

include hd

/-- The original closed free derivative graph contains the actual function and its
literal derivative. No Sobolev-domain membership is an assumption. -/
theorem smooth_mem_closedFreeGraph (ℓ : ℝ) (hℓ : ℓ ≠ 0) :
    (hf.toLp f, hd.toLp (deriv f)) ∈ factorClosedGraph ℓ 0 hℓ := by
  have ht := (radialCutoffTest_L2_tendsto f hc hf).prodMk_nhds
    (radialCutoffTest_deriv_L2_tendsto f hc hf hd)
  have he (g : RadialTest) : testFactor ℓ 0 hℓ g = testDeriv g := by
    apply TestFunction.ext
    intro r
    simp only [testFactor_apply, testDeriv_apply, superpotential, zero_div,
      Complex.ofReal_zero, zero_mul, sub_zero]
  have hm (n : ℕ) :
      (testL2 (radialCutoffTest f hc n), testL2 (testDeriv (radialCutoffTest f hc n))) ∈
        factorClosedGraph ℓ 0 hℓ := by
    have hh := factorTestGraph_mem ℓ 0 hℓ (radialCutoffTest f hc n)
    change (testL2 (radialCutoffTest f hc n),
      testL2 (testFactor ℓ 0 hℓ (radialCutoffTest f hc n))) ∈ factorClosedGraph ℓ 0 hℓ at hh
    rwa [he] at hh
  exact (LinearMap.range (factorTestGraph ℓ 0 hℓ)).isClosed_topologicalClosure.mem_of_tendsto ht
    (Eventually.of_forall hm)

theorem smooth_mem_closedFreeDomain (ℓ : ℝ) (hℓ : ℓ ≠ 0) :
    hf.toLp f ∈ (closedFactor ℓ 0 hℓ).domain := by
  apply LinearPMap.mem_domain_of_mem_graph (f := closedFactor ℓ 0 hℓ)
    (y := hd.toLp (deriv f))
  rw [closedFactor_graph]
  exact smooth_mem_closedFreeGraph f hc hf hd ℓ hℓ

theorem closedFreeFactor_onSmooth (ℓ : ℝ) (hℓ : ℓ ≠ 0) :
    closedFactor ℓ 0 hℓ ⟨hf.toLp f, smooth_mem_closedFreeDomain f hc hf hd ℓ hℓ⟩ = hd.toLp (deriv f) := by
  apply (closedFactor ℓ 0 hℓ).mem_graph_snd_inj
    ((closedFactor ℓ 0 hℓ).mem_graph ⟨hf.toLp f, smooth_mem_closedFreeDomain f hc hf hd ℓ hℓ⟩)
  · rw [closedFactor_graph]
    exact smooth_mem_closedFreeGraph f hc hf hd ℓ hℓ
  · rfl

end ArithCoh.Jorgenson.Degeneration.Spin
