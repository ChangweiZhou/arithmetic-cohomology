module

public import RequestProject.Archimedean.ChartClosedGraphRellich
public import Mathlib.Analysis.Normed.Operator.Compact

/-!
# Finite chart graph recovery preserves the proved Rellich compactness

The caller supplies actual bounded coordinate maps and proves their membership
in the already accepted local closed dbar graphs with fixed compact support.
No additional elliptic or compactness hypothesis is introduced.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Topology

namespace ArithCoh.Archimedean

theorem isCompactOperator_finite_chartGraph_inputs
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (u v : ι → E →L[ℝ] ChartL2) (K : ι → Set ℂ)
    (hK : ∀ i, IsCompact (K i))
    (hgraph : ∀ i x, (u i x, v i x) ∈ chartDbarClosedGraph)
    (hsupp : ∀ i x, ∀ᵐ z ∂volume, z ∉ K i → u i x z = 0) :
    IsCompactOperator (ContinuousLinearMap.pi u) := by
  classical
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall
    (ContinuousLinearMap.pi u).toLinearMap zero_lt_one).mpr
  let S : Set E := Metric.closedBall 0 1
  let G : ι → E → chartDbarClosedGraph := fun i x => ⟨(u i x, v i x), hgraph i x⟩
  let A : ι → Set ChartL2 := fun i => closure (chartDbarGraphInput '' (G i '' S))
  have hA : ∀ i, IsCompact (A i) := by
    intro i
    obtain ⟨R, hR⟩ := (hK i).isBounded.subset_closedBall (0 : ℂ)
    apply isCompact_closure_closedGraph_input (G i '' S) (R := R) (M := ‖u i‖) (B := ‖v i‖)
    · rintro _ ⟨x, hx, rfl⟩
      change ‖u i x‖ ≤ ‖u i‖
      have hx' : ‖x‖ ≤ 1 := by simpa only [S, Metric.mem_closedBall, dist_zero_right] using hx
      exact ((u i).le_opNorm x).trans (by nlinarith [norm_nonneg (u i)])
    · rintro _ ⟨x, hx, rfl⟩
      change ‖v i x‖ ≤ ‖v i‖
      have hx' : ‖x‖ ≤ 1 := by simpa only [S, Metric.mem_closedBall, dist_zero_right] using hx
      exact ((v i).le_opNorm x).trans (by nlinarith [norm_nonneg (v i)])
    · rintro _ ⟨x, hx, rfl⟩
      filter_upwards [hsupp i x] with z hz
      intro hnot
      exact hz (fun hmem => hnot (hR hmem))
  have hprod := isCompact_pi_infinite hA
  apply hprod.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hprod.isClosed
  rintro _ ⟨x, hx, rfl⟩ i
  exact subset_closure ⟨G i x, ⟨x, hx, rfl⟩, rfl⟩

end ArithCoh.Archimedean
