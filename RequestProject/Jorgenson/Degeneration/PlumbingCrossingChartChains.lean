module

public import RequestProject.Jorgenson.Surface.HolAtlasSurface
public import RequestProject.Jorgenson.Degeneration.SurfaceChartChainAppendIntegral
public import RequestProject.Jorgenson.Degeneration.FayCrossingCyclePeriods

/-! # The closed crossing B-cycle as an actual smooth chart chain

Append the genuine logarithmic neck segment to the fixed exterior chain.
All joins and closure are proved as equalities of actual quotient points;
the chain integral is exactly the already estimated crossing-cycle period.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

open ArithCoh.Jorgenson.Surface Conformal Differentials

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
variable (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)

theorem neck_differential_chart_symm {z : ℂ} (hz : z ∈ τ.neck) :
    ((plumbingDifferentialAtlas B τ S hcharts hfirst hsecond).chart (Sum.inr ())).symm z =
      neckInclusion B τ ⟨z, hz⟩ := by
  apply congrArg (neckInclusion B τ)
  exact (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).left_inv (mem_univ ⟨z, hz⟩)

theorem neck_crossing_chart_start (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1) :
    ((plumbingDifferentialAtlas B τ S hcharts hfirst hsecond).chart (Sum.inr ())).symm
      (neckCrossing τ r 0) = exteriorInclusion B τ (firstCutPoint B r hr hr1) := by
  rw [neck_differential_chart_symm B τ S hcharts hfirst hsecond
    (neckCrossing_mem τ r (by linarith) hr1 (by linarith [τ.small]) (by norm_num))]
  exact (neckCrossingPath B τ r hr hr1).source

theorem neck_crossing_chart_finish (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1) :
    ((plumbingDifferentialAtlas B τ S hcharts hfirst hsecond).chart (Sum.inr ())).symm
      (neckCrossing τ r 1) = exteriorInclusion B τ (secondCutPoint B r hr hr1) := by
  rw [neck_differential_chart_symm B τ S hcharts hfirst hsecond
    (neckCrossing_mem τ r (by linarith) hr1 (by linarith [τ.small]) (by norm_num))]
  exact (neckCrossingPath B τ r hr hr1).target

variable {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1}

def CrossingArc.chartChain (A : CrossingArc B S r hr hr1) :
    ChartChain (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond) (A.n + 1) :=
  (exteriorChartChain τ hcharts hfirst hsecond A.chain).appendSegment (Sum.inr ())
    (neckCrossing τ r) (neckCrossing_smooth τ r) (by
      intro t ht
      change neckCrossing τ r t ∈ (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).target
      rw [Opens.openPartialHomeomorphSubtypeCoe_target]
      exact neckCrossing_mem τ r (by linarith) hr1 (by linarith [τ.small])
        (by simpa only [uIcc_of_le zero_le_one] using ht)) (by
      rw [exteriorChartChain_finish, A.finish_eq]
      exact (neck_crossing_chart_start B τ S hcharts hfirst hsecond r hr hr1).symm)

theorem CrossingArc.chartChain_closed (A : CrossingArc B S r hr hr1) :
    (A.chartChain B τ S hcharts hfirst hsecond).finish =
      (A.chartChain B τ S hcharts hfirst hsecond).start := by
  rw [CrossingArc.chartChain, ChartChain.appendSegment_finish, ChartChain.appendSegment_start,
    exteriorChartChain_start, A.start_eq]
  exact neck_crossing_chart_finish B τ S hcharts hfirst hsecond r hr hr1

theorem CrossingArc.chartChain_integral (A : CrossingArc B S r hr hr1)
    (ω : Differential (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond) ℂ) :
    (A.chartChain B τ S hcharts hfirst hsecond).integral ω =
      (exteriorChartChain τ hcharts hfirst hsecond A.chain).integral ω +
        period ω (Sum.inr ()) (neckCrossing τ r) :=
  ChartChain.appendSegment_integral _ _ _ _ _ _ _

end ArithCoh.Jorgenson.Degeneration.Plumbing
