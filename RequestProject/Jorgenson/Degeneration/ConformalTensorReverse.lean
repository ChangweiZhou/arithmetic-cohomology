module
public import RequestProject.Jorgenson.Degeneration.PlumbingHolomorphic
public import RequestProject.Jorgenson.Degeneration.ConformalAtlasMetric

/-! # Reversing the actual conformal tensor identity -/
@[expose] public noncomputable section
open Set Topology
namespace ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Plumbing

theorem tensor_identity_reverse {M ι : Type*} [TopologicalSpace M]
    (c : ι → OpenPartialHomeomorph M ℂ)
    (hol : ∀ i j, transition c i j ∈ complexGroupoid) (W : ι → ℂ → ℝ)
    (i j : ι) (hf : ∀ w ∈ (transition c i j).source,
      W i w = Complex.normSq (deriv (transition c i j) w) * W j (transition c i j w))
    {z : ℂ} (hz : z ∈ (transition c j i).source) :
    W j z = Complex.normSq (deriv (transition c j i) z) * W i (transition c j i z) := by
  have hp : (c j).symm z ∈ (c i).source := hz.2
  have hw : transition c j i z ∈ (transition c i j).source := by
    refine ⟨(c i).map_source hp, ?_⟩
    change (c i).symm ((c i) ((c j).symm z)) ∈ (c j).source
    rw [(c i).left_inv hp]
    exact (c j).map_target hz.1
  have hb : transition c i j (transition c j i z) = z := by
    change (c j) ((c i).symm ((c i) ((c j).symm z))) = z
    rw [(c i).left_inv hp, (c j).right_inv hz.1]
  have h := hf _ hw
  rw [hb] at h
  have hn := congrArg Complex.normSq (transition_deriv_inverse c hol j i hz)
  rw [Complex.normSq_mul, Complex.normSq_one] at hn
  calc
    W j z = (Complex.normSq (deriv (transition c i j) (transition c j i z)) *
      Complex.normSq (deriv (transition c j i) z)) * W j z := by rw [hn, one_mul]
    _ = Complex.normSq (deriv (transition c j i) z) * W i (transition c j i z) := by
      rw [h]
      ring

end ArithCoh.Jorgenson.Degeneration.Conformal
