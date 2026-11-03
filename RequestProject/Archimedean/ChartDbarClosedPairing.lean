module

public import RequestProject.Archimedean.ChartDbarClosedDirectional

set_option autoImplicit false

/-! The original closed chart dbar energy pairs with a smooth variation by
the actual two weak derivatives, with the exact factor four. Mixed derivatives
cancel through the proved formal adjoint, without a regularity hypothesis. -/
@[expose] public noncomputable section
open TopologicalSpace MeasureTheory
open scoped Distributions ContDiff
namespace ArithCoh.Archimedean

private theorem chartDbarClosedGraph_pairing_of_weak_directionals
    {p : ChartL2 × ChartL2} (hp : p ∈ chartDbarClosedGraph)
    (gx gy : ChartL2)
    (hx : ∀ t : 𝓓((⊤ : Opens ℂ), ℂ),
      inner ℂ gx (chartTestL2 t) = -inner ℂ p.1 (chartTestL2 (chartDirectional ⊤ 1 t)))
    (hy : ∀ t : 𝓓((⊤ : Opens ℂ), ℂ),
      inner ℂ gy (chartTestL2 t) =
        -inner ℂ p.1 (chartTestL2 (chartDirectional ⊤ Complex.I t)))
    (t : 𝓓((⊤ : Opens ℂ), ℂ)) :
    (4 : ℂ) * inner ℂ p.2 (chartTestL2 (chartDbar ⊤ t)) =
      inner ℂ gx (chartTestL2 (chartDirectional ⊤ 1 t)) +
      inner ℂ gy (chartTestL2 (chartDirectional ⊤ Complex.I t)) := by
  have h := chartDbarClosedGraph_weak_identity hp (chartDbar ⊤ t)
  rw [chartDbar_adjoint_comp, chartTestL2_smul, inner_smul_right] at h
  simp only [chartLaplacian, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, chartTestL2_add, inner_add_right] at h
  rw [h, hx, hy]
  norm_num
  ring

/-- The actual closed graph produces weak derivatives and the exact original
energy pairing against every smooth compact chart variation. -/
theorem chartDbarClosedGraph_exists_weak_directionals_pairing
    {p : ChartL2 × ChartL2} (hp : p ∈ chartDbarClosedGraph) :
    ∃ gx gy : ChartL2,
      (∀ t : 𝓓((⊤ : Opens ℂ), ℂ),
        inner ℂ gx (chartTestL2 t) =
          -inner ℂ p.1 (chartTestL2 (chartDirectional ⊤ 1 t))) ∧
      (∀ t : 𝓓((⊤ : Opens ℂ), ℂ),
        inner ℂ gy (chartTestL2 t) =
          -inner ℂ p.1 (chartTestL2 (chartDirectional ⊤ Complex.I t))) ∧
      (∀ t : 𝓓((⊤ : Opens ℂ), ℂ),
        (4 : ℂ) * inner ℂ p.2 (chartTestL2 (chartDbar ⊤ t)) =
          inner ℂ gx (chartTestL2 (chartDirectional ⊤ 1 t)) +
          inner ℂ gy (chartTestL2 (chartDirectional ⊤ Complex.I t))) ∧
      ‖gx‖ ^ 2 + ‖gy‖ ^ 2 = 4 * ‖p.2‖ ^ 2 := by
  obtain ⟨gx, gy, hx, hy, he⟩ := chartDbarClosedGraph_exists_weak_directionals hp
  exact ⟨gx, gy, hx, hy,
    chartDbarClosedGraph_pairing_of_weak_directionals hp gx gy hx hy, he⟩

end ArithCoh.Archimedean
end
