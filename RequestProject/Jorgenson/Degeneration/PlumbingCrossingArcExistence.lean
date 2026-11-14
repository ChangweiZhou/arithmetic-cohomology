module

public import RequestProject.Jorgenson.Degeneration.SurfaceChartChainExistence
public import RequestProject.Jorgenson.Degeneration.FayCrossingCyclePeriods
public import RequestProject.Jorgenson.Degeneration.PlumbingExteriorConnected

/-! # Existence of the actual fixed crossing arc

Connectedness of the normalization already gives connectedness of its fixed
quarter-disk exterior. The proved chart-chain theorem therefore supplies the
piecewise smooth arc joining the two actual cut points. No extra crossing-arc
existence hypothesis is required for the period construction.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

open ArithCoh.Jorgenson.Surface Differentials

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [PreconnectedSpace X]

theorem crossingArc_nonempty (B : BaseCharts X) (S : FiniteHolAtlas X)
    (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1) : Nonempty (CrossingArc B S r hr hr1) := by
  obtain ⟨n, C, hstart, hfinish⟩ := ChartChain.exists_between
    (openAtlas S B.exterior B.exterior_nonempty)
    (secondCutPoint B r hr hr1) (firstCutPoint B r hr hr1)
  exact ⟨⟨n, C, hstart, hfinish⟩⟩

/-- One fixed actual joined exterior arc, shared by all plumbing parameters. -/
def baseCrossingArc (B : BaseCharts X) (S : FiniteHolAtlas X)
    (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1) : CrossingArc B S r hr hr1 :=
  Classical.choice (crossingArc_nonempty B S r hr hr1)

/-- Its closed crossing loop exists on every original plumbing fiber. -/
def baseCrossingCyclePath (B : BaseCharts X) (S : FiniteHolAtlas X)
    (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1) (τ : Parameter) :
    Path (exteriorInclusion B τ (secondCutPoint B r hr hr1))
      (exteriorInclusion B τ (secondCutPoint B r hr hr1)) :=
  (baseCrossingArc B S r hr hr1).cyclePath τ

end ArithCoh.Jorgenson.Degeneration.Plumbing
