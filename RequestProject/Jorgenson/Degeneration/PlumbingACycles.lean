module

public import RequestProject.Jorgenson.Degeneration.PlumbingExteriorChains
public import RequestProject.Jorgenson.Degeneration.SurfaceChartChainExistence

/-! # Actual old A-cycles and the new core A-cycle

The fixed old cycles are lifted through the original exterior inclusion. The
new cycle is the actual pinching core in its actual neck chart. Closure is
proved as equality of surface endpoints, not assumed of an abstract period map.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

open ArithCoh.Jorgenson.Surface Differentials Conformal

universe u v
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable {B : BaseCharts X} {S : FiniteHolAtlas X}

def coreChartChain (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) :
    ChartChain (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond) 0 :=
  ChartChain.singleSegment _ (Sum.inr ()) (corePoint τ)
    ((corePoint_smooth τ).of_le (by norm_num)) (by
      intro t ht
      change corePoint τ t ∈ (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).target
      rw [Opens.openPartialHomeomorphSubtypeCoe_target]
      exact corePoint_mem τ t)

theorem coreChartChain_integral (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (ω : Differential (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond) ℂ) :
    (coreChartChain B τ S hcharts hfirst hsecond).integral ω = period ω (Sum.inr ()) (corePoint τ) := by
  change (∑ _k : Fin 1, period ω (Sum.inr ()) (corePoint τ)) = _
  simp

theorem coreChartChain_closed (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) :
    (coreChartChain B τ S hcharts hfirst hsecond).finish =
      (coreChartChain B τ S hcharts hfirst hsecond).start := by
  change ((plumbingDifferentialAtlas B τ S hcharts hfirst hsecond).chart (Sum.inr ())).symm (corePoint τ 1) =
    ((plumbingDifferentialAtlas B τ S hcharts hfirst hsecond).chart (Sum.inr ())).symm (corePoint τ 0)
  rw [show (1 : ℝ) = 0 + 1 by norm_num, corePoint_periodic]

def aCycleSegments {ι : Type v} (m : ι → ℕ) : ι ⊕ Unit → ℕ := Sum.elim m (fun _ => 0)

def plumbingACycle (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    {ι : Type v} (m : ι → ℕ) (A : ∀ a, ChartChain (openAtlas S B.exterior B.exterior_nonempty) (m a)) :
    (a : ι ⊕ Unit) → ChartChain (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond) (aCycleSegments m a)
  | .inl a => exteriorChartChain τ hcharts hfirst hsecond (A a)
  | .inr _ => coreChartChain B τ S hcharts hfirst hsecond

theorem plumbingACycle_closed (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    {ι : Type v} (m : ι → ℕ) (A : ∀ a, ChartChain (openAtlas S B.exterior B.exterior_nonempty) (m a))
    (hclosed : ∀ a, (A a).finish = (A a).start) (a : ι ⊕ Unit) :
    (plumbingACycle B τ S hcharts hfirst hsecond m A a).finish =
      (plumbingACycle B τ S hcharts hfirst hsecond m A a).start := by
  cases a with
  | inl a =>
    simpa only [plumbingACycle, exteriorChartChain_finish, exteriorChartChain_start] using
      congrArg (exteriorInclusion B τ) (hclosed a)
  | inr a => exact coreChartChain_closed B τ S hcharts hfirst hsecond

end ArithCoh.Jorgenson.Degeneration.Plumbing
