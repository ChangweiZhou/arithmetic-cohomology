module
public import RequestProject.Jorgenson.Degeneration.SpinCentralAnnulusTests
@[expose] public noncomputable section
open Set Filter Topology
namespace ArithCoh.Jorgenson.Degeneration.Plumbing

theorem centralNeck_neighborhood (τ : Parameter) {z : ℂ} (hz : z ∈ τ.neck)
    (h₁ : ‖z‖ < (1/4 : ℝ)) (h₂ : ‖neckSwap τ z‖ < (1/4 : ℝ)) :
    ∀ᶠ w in 𝓝 z, w ∈ τ.neck ∧ ‖w‖ < (1/4 : ℝ) ∧ ‖neckSwap τ w‖ < (1/4 : ℝ) := by
  have h0 : z ≠ 0 := norm_pos_iff.mp ((norm_nonneg τ.value).trans_lt hz.1)
  have hn := τ.neck.isOpen.mem_nhds hz
  have hfirst := continuous_norm.continuousAt.eventually_lt_const h₁
  have hswap : ContinuousAt (fun w : ℂ => ‖neckSwap τ w‖) z :=
    (continuousAt_const.div continuousAt_id h0).norm
  have hsecond := hswap.eventually_lt_const h₂
  filter_upwards [hn, hfirst, hsecond] with w hw h1 h2
  exact ⟨hw,h1,h2⟩
end ArithCoh.Jorgenson.Degeneration.Plumbing
