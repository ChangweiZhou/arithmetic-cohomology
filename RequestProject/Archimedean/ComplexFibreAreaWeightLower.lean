module

public import RequestProject.Archimedean.ComplexFibreGlobalAreaCompactChart

set_option autoImplicit false

/-!
# Uniform positive weight on an actual original coordinate disk

This is an actual compactness consequence of the already constructed
smooth positive geometric area density. The constant is produced by the
extreme-value theorem on a genuine compact subset of the original chart.
No positive lower bound is supplied to the theorem as an input.

The result is the missing local-weight input for the radial-average
L² anchor in Wentworth's exterior continuation construction.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance compactAreaLowerTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- Strictly positive minimum of the ACTUAL chart area weight over a
closed disk contained in the original complex-fibre frame target.
There is no pointwise area-density bound assumed by the caller. -/
theorem complexFibreSmoothAreaDensity_closedDisk_pos_lower
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    ∃ c : ℝ, 0 < c ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) (Real.exp b),
        c ≤ A.weight j z := by
  let B := Metric.closedBall (0 : ℂ) (Real.exp b)
  have hB : IsCompact B := isCompact_closedBall _ _
  have hBne : B.Nonempty := by
    refine ⟨0, ?_⟩
    change dist (0 : ℂ) 0 ≤ Real.exp b
    simpa using (Real.exp_pos b).le
  have hcont : ContinuousOn (A.weight j) B :=
    (A.smooth j).continuousOn.mono hBj
  obtain ⟨z₀, hz₀, hmin⟩ := hB.exists_isMinOn hBne hcont
  exact ⟨A.weight j z₀, A.positive j z₀ (hBj hz₀),
    fun z hz => hmin hz⟩

/-- The same obtained lower bound works on the geometric annulus
between any two logarithmic radii a ≤ b. Its domain is a literal
Euclidean annulus, not a supplied collar density. -/
theorem complexFibreSmoothAreaDensity_annulus_pos_lower
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    ∃ c : ℝ, 0 < c ∧
      ∀ z : ℂ, Real.exp a ≤ ‖z‖ → ‖z‖ ≤ Real.exp b →
        c ≤ A.weight j z := by
  obtain ⟨c, hc, hBound⟩ :=
    complexFibreSmoothAreaDensity_closedDisk_pos_lower C σ hSmooth A j b hBj
  refine ⟨c, hc, ?_⟩
  intro z _ hz
  exact hBound z (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz)

end ArithCoh.Archimedean
end
