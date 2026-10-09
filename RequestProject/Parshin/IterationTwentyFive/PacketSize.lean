import RequestProject.Parshin.IterationTwentyFive.UniformArc

/-! Generic polynomial bounds and actual sublinear logarithmic scaling.
The universal sharp factorial bound is not asserted here. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Topology
open Filter
namespace ArithCoh.Parshin.IterationTwentyFive
open IterationTwentyFour
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem packet_total_length_bound (bases : Finset (Finset E)) (r : ℕ)
    (hr : ∀ S∈bases,S.card=r) (l : E → ℝ) (hl : ∀ e,0≤l e) :
    packet bases l ≤ (bases.card:ℝ)*(∑ e,l e)^r := by
  have hle : ∀ e,l e≤∑ f,l f := fun e =>
    Finset.single_le_sum (fun f _ => hl f) (Finset.mem_univ e)
  calc
    _ ≤ ∑ S∈bases, (∑ e,l e)^r := by
      apply Finset.sum_le_sum
      intro S hS
      have h := Finset.prod_le_prod (fun e (_ : e∈S) => hl e) (fun e (_ : e∈S) => hle e)
      simpa [hr S hS] using h
    _ = _ := by simp

/-- Along a fixed positive ray the torsion/packet logarithm divided by scale
vanishes, so it cannot by itself absorb a linear height term. -/
theorem packet_log_sublinear {bases : Finset (Finset E)} (hn : bases.Nonempty)
    (r : ℕ) (hr : ∀ S∈bases,S.card=r) (n : E → ℝ) (hp : ∀ e,0<n e) :
    Tendsto (fun k : ℝ => Real.log (packet bases (fun e => k*n e))/k) atTop (𝓝 0) := by
  have hlog : Tendsto (fun k : ℝ => Real.log k/k) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hconst : Tendsto (fun k : ℝ => Real.log (packet bases n)/k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h := (hlog.const_mul (r:ℝ)).add hconst
  simp only [mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
  rw [log_packet_scale hn r hr hk hp]
  ring

end ArithCoh.Parshin.IterationTwentyFive
