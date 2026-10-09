module

public import RequestProject.Archimedean.ChartRellich
public import RequestProject.Archimedean.ChartDbarClosure

/-!
# Rellich compactness on the actual completed chart graph

The translation estimate is closed under convergence of both original L2 graph
coordinates. It therefore holds on the proved closed derivative graph. Fixed
bounded support and bounded graph coordinates give precompact input images.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set
open scoped Distributions ContDiff

namespace ArithCoh.Archimedean

theorem chartDbarClosedGraph_translation_le {p : ChartL2 × ChartL2}
    (hp : p ∈ chartDbarClosedGraph) (v : ℂ) :
    ‖chartL2Translate v p.1 - p.1‖ ≤ (2 * ‖p.2‖) * ‖v‖ := by
  have hc : IsClosed {q : ChartL2 × ChartL2 |
      ‖chartL2Translate v q.1 - q.1‖ ≤ (2 * ‖q.2‖) * ‖v‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  apply (closure_minimal ?_ hc) hp
  rintro _ ⟨f, rfl⟩
  change ‖chartL2Translate v (chartTestL2 f) - chartTestL2 f‖ ≤
    (2 * ‖chartTestL2 (chartDbar ⊤ f)‖) * ‖v‖
  apply chartTestL2_translation_le f (norm_nonneg _)
  have he := chartTestL2_norm_sq (chartDbar ⊤ f)
  exact le_of_eq he.symm

theorem totallyBounded_closedGraph_input (S : Set chartDbarClosedGraph) {R M B : ℝ}
    (hbdd : ∀ g ∈ S, ‖chartDbarGraphInput g‖ ≤ M)
    (hderiv : ∀ g ∈ S, ‖chartDbarGraphDerivative g‖ ≤ B)
    (hsupp : ∀ g ∈ S, ∀ᵐ z ∂volume,
      z ∉ Metric.closedBall (0 : ℂ) R → chartDbarGraphInput g z = 0) :
    TotallyBounded (chartDbarGraphInput '' S) := by
  apply totallyBounded_chartL2 (R := R) (M := M) (Λ := 2 * B)
  · rintro _ ⟨g, hg, rfl⟩
    exact hbdd g hg
  · rintro _ ⟨g, hg, rfl⟩
    exact hsupp g hg
  · rintro _ ⟨g, hg, rfl⟩ v
    have hv := chartDbarClosedGraph_translation_le g.property v
    change ‖chartL2Translate v (chartDbarGraphInput g) - chartDbarGraphInput g‖ ≤
      (2 * ‖chartDbarGraphDerivative g‖) * ‖v‖ at hv
    exact hv.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hderiv g hg) (by norm_num : (0 : ℝ) ≤ 2)) (norm_nonneg _))

theorem isCompact_closure_closedGraph_input (S : Set chartDbarClosedGraph) {R M B : ℝ}
    (hbdd : ∀ g ∈ S, ‖chartDbarGraphInput g‖ ≤ M)
    (hderiv : ∀ g ∈ S, ‖chartDbarGraphDerivative g‖ ≤ B)
    (hsupp : ∀ g ∈ S, ∀ᵐ z ∂volume,
      z ∉ Metric.closedBall (0 : ℂ) R → chartDbarGraphInput g z = 0) :
    IsCompact (closure (chartDbarGraphInput '' S)) :=
  (totallyBounded_closedGraph_input S hbdd hderiv hsupp).closure.isCompact_of_isClosed
    isClosed_closure

end ArithCoh.Archimedean
