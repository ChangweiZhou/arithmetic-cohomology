module

public import RequestProject.Archimedean.ChartDbarClosedDirectional

set_option autoImplicit false

/-! Joint smooth approximation of the original closed chart graph and its
actual Cartesian derivatives. This retains the common approximating sequence
needed by the nonlinear coordinate transport, rather than assuming an H1
identification or unrelated approximations of its separate components. -/
@[expose] public noncomputable section
open TopologicalSpace MeasureTheory Set Filter
open scoped Distributions ContDiff Topology
namespace ArithCoh.Archimedean

private theorem directional_approximation_cauchy
    (v : ℂ) (hv : v = 1 ∨ v = Complex.I)
    (f : ℕ → 𝓓((⊤ : Opens ℂ), ℂ))
    (h : CauchySeq (fun n => chartTestL2 (chartDbar ⊤ (f n)))) :
    CauchySeq (fun n => chartDirectionalL2 v (f n)) := by
  obtain ⟨a, ha, hb, ht⟩ := cauchySeq_iff_le_tendsto_0.mp h
  refine cauchySeq_iff_le_tendsto_0.mpr
    ⟨fun n => 2 * a n, fun n => mul_nonneg (by norm_num) (ha n), ?_, ?_⟩
  · intro n m N hn hm
    have hfg := chartDirectionalL2_norm_le v hv (f n - f m)
    change ‖chartDirectionalL2 v (f n - f m)‖ ≤
      2 * ‖(chartTestL2Linear ⊤) (chartDbar ⊤ (f n - f m))‖ at hfg
    simp only [map_sub] at hfg
    rw [dist_eq_norm]
    exact hfg.trans (mul_le_mul_of_nonneg_left (by
      simpa only [dist_eq_norm] using hb n m N hn hm) (by norm_num))
  · simpa only [mul_zero] using ht.const_mul 2

/-- The actual graph-closure premise constructs one smooth compact sequence
whose values, dbar, and both literal directional derivatives converge in L2.
No supplied derivative field or smooth-density premise is needed. -/
theorem chartDbarClosedGraph_exists_joint_smooth_gradient_approximation
    {p : ChartL2 × ChartL2} (hp : p ∈ chartDbarClosedGraph) :
    ∃ (f : ℕ → 𝓓((⊤ : Opens ℂ), ℂ)) (gx gy : ChartL2),
      Tendsto (fun n => chartTestL2 (f n)) atTop (𝓝 p.1) ∧
      Tendsto (fun n => chartTestL2 (chartDbar ⊤ (f n))) atTop (𝓝 p.2) ∧
      Tendsto (fun n => chartDirectionalL2 1 (f n)) atTop (𝓝 gx) ∧
      Tendsto (fun n => chartDirectionalL2 Complex.I (f n)) atTop (𝓝 gy) := by
  change p ∈ closure (Set.range chartDbarTestGraph) at hp
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp hp
  choose f hf using hs
  have heq : s = fun n => chartDbarTestGraph (f n) := funext (fun n => (hf n).symm)
  rw [heq] at hlim
  have hu : Tendsto (fun n => chartTestL2 (f n)) atTop (𝓝 p.1) := hlim.fst_nhds
  have hd : Tendsto (fun n => chartTestL2 (chartDbar ⊤ (f n))) atTop (𝓝 p.2) :=
    hlim.snd_nhds
  obtain ⟨gx, hx⟩ := cauchySeq_tendsto_of_complete
    (directional_approximation_cauchy 1 (Or.inl rfl) f hd.cauchySeq)
  obtain ⟨gy, hy⟩ := cauchySeq_tendsto_of_complete
    (directional_approximation_cauchy Complex.I (Or.inr rfl) f hd.cauchySeq)
  exact ⟨f, gx, gy, hu, hd, hx, hy⟩

end ArithCoh.Archimedean
end
