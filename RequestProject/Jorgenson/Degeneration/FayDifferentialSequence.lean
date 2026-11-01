module

public import RequestProject.Jorgenson.Degeneration.FayCommonParameters
public import RequestProject.Jorgenson.Degeneration.PlumbingCrossingArcExistence

/-! # Actual simultaneous plumbing differential sequences

All seeds in a finite collection use the same original plumbing surface at
each index. The parameter conditions and punctured convergence are proved by
the common construction. Connectedness supplies the actual fixed crossing arc,
so the full period limits require no additional arc or parameter-locus data.
-/

@[expose] public noncomputable section

open Set Topology Filter

namespace ArithCoh.Jorgenson.Degeneration.Fay

open ArithCoh.Jorgenson.Surface Differentials Plumbing Conformal

universe u v
variable {X : Type u} [TopologicalSpace X] [T2Space X]
variable {B : BaseCharts X} {S : FiniteHolAtlas X} {e₁ e₂ : S.ι}
variable {ι : Type v} [Fintype ι]

def FixedKernelData.sewingRegion (D : FixedKernelData B S e₁ e₂) : SewingRegion :=
  ⟨D.columns, D.radius, D.radius_pos⟩

def sequenceParameter (D : ι → FixedKernelData B S e₁ e₂) (n : ℕ) : Parameter :=
  commonParameter (fun i => (D i).sewingRegion) n

theorem sequenceParameter_valid (D : ι → FixedKernelData B S e₁ e₂) (i : ι) (n : ℕ) :
    ‖(sequenceParameter D n).value‖ < (D i).radius ∧
      (D i).columns.admissible (sequenceParameter D n).value := by
  have h := commonParameter_good (fun i => (D i).sewingRegion) i n
  refine ⟨h.1.trans ?_, h.2⟩
  exact half_lt_self (D i).radius_pos

theorem sequenceParameter_tendsto (D : ι → FixedKernelData B S e₁ e₂) :
    Tendsto (fun n => (sequenceParameter D n).value) atTop (𝓝 (0 : ℂ)) :=
  commonParameter_tendsto (fun i => (D i).sewingRegion)

theorem sequenceParameter_tendsto_punctured (D : ι → FixedKernelData B S e₁ e₂) :
    Tendsto (fun n => (sequenceParameter D n).value) atTop (𝓝[≠] (0 : ℂ)) :=
  commonParameter_tendsto_punctured (fun i => (D i).sewingRegion)

variable [ChartedSpace ℂ X]

def differentialSequence (D : ι → FixedKernelData B S e₁ e₂)
    (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) (i : ι) (n : ℕ) :
    Differential (plumbingDifferentialAtlas B (sequenceParameter D n) S hcharts hfirst hsecond) ℂ :=
  (D i).differential he₁ he₂ hcharts hfirst hsecond (sequenceParameter D n)
    (sequenceParameter_valid D i n).1 (sequenceParameter_valid D i n).2

theorem differentialSequence_core_period (D : ι → FixedKernelData B S e₁ e₂)
    (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) (i : ι) (n : ℕ) :
    period (differentialSequence D he₁ he₂ hcharts hfirst hsecond i n)
      (Sum.inr ()) (corePoint (sequenceParameter D n)) =
        (D i).residue * ((2 * Real.pi : ℝ) * Complex.I) :=
  (D i).differential_core_period he₁ he₂ hcharts hfirst hsecond (sequenceParameter D n)
    (sequenceParameter_valid D i n).1 (sequenceParameter_valid D i n).2

theorem differentialSequence_exterior_chain_limit (D : ι → FixedKernelData B S e₁ e₂)
    (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) (i : ι)
    {m : ℕ} (C : ChartChain (openAtlas S B.exterior B.exterior_nonempty) m) :
    Tendsto (fun n => (exteriorChartChain (sequenceParameter D n) hcharts hfirst hsecond C).integral
      (differentialSequence D he₁ he₂ hcharts hfirst hsecond i n)) atTop (𝓝 (C.integral (D i).seed)) :=
  (D i).exterior_chain_tendsto he₁ he₂ hcharts hfirst hsecond C (sequenceParameter D)
    (fun n => (sequenceParameter_valid D i n).1) (fun n => (sequenceParameter_valid D i n).2)
    (sequenceParameter_tendsto D)

theorem differentialSequence_crossing_limit [PreconnectedSpace X]
    (D : ι → FixedKernelData B S e₁ e₂)
    (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) (i : ι)
    (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1) :
    Tendsto (fun n => (D i).crossingCyclePeriod he₁ he₂ hcharts hfirst hsecond
      (baseCrossingArc B S r hr hr1) (sequenceParameter D n)
      (sequenceParameter_valid D i n).1 (sequenceParameter_valid D i n).2 -
        (D i).residue * Complex.log (sequenceParameter D n).value) atTop
      (𝓝 ((baseCrossingArc B S r hr hr1).chain.integral (D i).seed +
        (-2 * (D i).residue * (Real.log r : ℂ) + regularCrossingLimit (D i).seedCoefficients r))) :=
  (D i).crossingCyclePeriod_log_limit he₁ he₂ hcharts hfirst hsecond (baseCrossingArc B S r hr hr1)
    (sequenceParameter D) (fun n => (sequenceParameter_valid D i n).1)
    (fun n => (sequenceParameter_valid D i n).2) (sequenceParameter_tendsto D)

end ArithCoh.Jorgenson.Degeneration.Fay
