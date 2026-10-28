module

public import RequestProject.Jorgenson.Degeneration.FayFixedBPeriodData
public import Mathlib.Data.Matrix.Basic

/-! # The actual B-period matrix of the complete normalized plumbing basis

All rows integrate the constructed global forms over actual closed chart
chains, including the crossing B-cycle. The relation to the genuine geometric
basis is proved via the descended chain-integral linear maps. Identifying this
cycle system with a topological symplectic marking remains a separate task.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.Fay.NormalizedSeedCollection

open ArithCoh.Jorgenson.Surface Differentials Plumbing Conformal

universe u v
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {B : BaseCharts X} {S : FiniteHolAtlas X} {e₁ e₂ : S.ι}
variable (N : NormalizedSeedCollection (ι := ι) B S e₁ e₂)
variable {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1}
variable (P : FixedBPeriodData N r hr hr1)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
variable (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)

def bCycles (n : ℕ) :
    (i : ι ⊕ Unit) → ChartChain (plumbingDifferentialAtlas B (N.parameter n) S hcharts hfirst hsecond)
      (P.segments i)
  | .inl i => exteriorChartChain (N.parameter n) hcharts hfirst hsecond (P.oldB i)
  | .inr _ => P.crossing.chartChain B (N.parameter n) S hcharts hfirst hsecond

theorem bCycles_closed (n : ℕ) (i : ι ⊕ Unit) :
    (N.bCycles P hcharts hfirst hsecond n i).finish =
      (N.bCycles P hcharts hfirst hsecond n i).start := by
  cases i with
  | inl i =>
    simpa only [bCycles, exteriorChartChain_finish, exteriorChartChain_start] using
      congrArg (exteriorInclusion B (N.parameter n)) (P.oldB_closed i)
  | inr i =>
    cases i
    exact P.crossing.chartChain_closed B (N.parameter n) S hcharts hfirst hsecond

def bPeriodMatrix (n : ℕ) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ :=
  fun i j => (N.bCycles P hcharts hfirst hsecond n i).integral (N.form hcharts hfirst hsecond n j)

theorem bPeriodMatrix_old (n : ℕ) (i : ι) (j : ι ⊕ Unit) :
    N.bPeriodMatrix P hcharts hfirst hsecond n (Sum.inl i) j =
      (exteriorChartChain (N.parameter n) hcharts hfirst hsecond (P.oldB i)).integral
        (N.form hcharts hfirst hsecond n j) := rfl

theorem bPeriodMatrix_crossing (n : ℕ) (j : ι ⊕ Unit) :
    N.bPeriodMatrix P hcharts hfirst hsecond n (Sum.inr ()) j =
      (N.fixed j).crossingCyclePeriod N.first_chart N.second_chart hcharts hfirst hsecond P.crossing
        (N.parameter n) (sequenceParameter_valid N.fixed j n).1 (sequenceParameter_valid N.fixed j n).2 := by
  change (P.crossing.chartChain B (N.parameter n) S hcharts hfirst hsecond).integral
    (N.form hcharts hfirst hsecond n j) = _
  rw [CrossingArc.chartChain_integral]
  rfl

theorem bPeriodMatrix_geometricBasis
    (F : FixedNormalizedFirstKindBasis B S e₁ e₂ N.oldSegments N.oldA)
    (n : ℕ) (i j : ι ⊕ Unit) :
    N.bPeriodMatrix P hcharts hfirst hsecond n i j =
      (N.bCycles P hcharts hfirst hsecond n i).classIntegral
        (N.geometricBasis F hcharts hfirst hsecond n j) := by
  rw [N.geometricBasis_apply]
  rfl

end ArithCoh.Jorgenson.Degeneration.Fay.NormalizedSeedCollection
