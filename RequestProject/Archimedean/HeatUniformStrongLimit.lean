module

public import Mathlib

/-! A common genuine operator norm bound extends convergence from a dense
set of inputs to every input. This is the strong-operator extension used
for the actual cutoff multiplier at time zero. -/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace ArithCoh.Archimedean

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem tendsto_uniformlyBoundedOperators_of_dense
    (Q : ι → E →L[ℂ] F) (M : E →L[ℂ] F) (l : Filter ι)
    (S : Set E) (hS : Dense S) (B : ℝ) (hbound : ∀ i, ‖Q i‖ ≤ B)
    (hlim : ∀ u ∈ S, Tendsto (fun i => Q i u) l (𝓝 (M u))) (u : E) :
    Tendsto (fun i => Q i u) l (𝓝 (M u)) := by
  have he : Equicontinuous (fun i x => Q i x) :=
    Metric.equicontinuous_of_continuity_modulus (fun r : ℝ => B * r)
      (by simpa only [mul_zero] using (tendsto_const_nhds.mul tendsto_id :
        Tendsto (fun r : ℝ => B * r) (𝓝 0) (𝓝 (B * 0))))
      (fun i x => Q i x) (fun x y i => by
        rw [dist_eq_norm, ← map_sub, dist_eq_norm]
        exact ((Q i).le_opNorm (x - y)).trans
          (mul_le_mul_of_nonneg_right (hbound i) (norm_nonneg _)))
  exact (he u).tendsto_of_mem_closure M.continuous.continuousAt.continuousWithinAt
    hlim (hS u)

end ArithCoh.Archimedean
