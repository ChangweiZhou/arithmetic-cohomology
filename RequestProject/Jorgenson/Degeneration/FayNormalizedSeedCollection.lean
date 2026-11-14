module

public import RequestProject.Jorgenson.Degeneration.FayDifferentialSequence
public import RequestProject.Jorgenson.Degeneration.FayScalarKernelPeriods
public import RequestProject.Jorgenson.Degeneration.PlumbingACycles

/-! # Fixed normalized seeds and their simultaneous global plumbing forms

All normalization inputs concern the fixed base: closed old A-cycles,
normalized first/third-kind seeds, their residues, and zero scalar kernel
A-periods. The varying global forms and their actual old/core A-cycles are
constructed on one common original plumbing fiber at each sequence index.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.Fay

open ArithCoh.Jorgenson.Surface Differentials Plumbing Conformal

universe u v
variable {X : Type u} [TopologicalSpace X] [T2Space X]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]

structure NormalizedSeedCollection (B : BaseCharts X) (S : FiniteHolAtlas X) (e₁ e₂ : S.ι) where
  data : ι ⊕ Unit → FixedScalarKernelData B S e₁ e₂
  oldSegments : ι → ℕ
  oldA : ∀ a, ChartChain (openAtlas S B.exterior B.exterior_nonempty) (oldSegments a)
  oldA_closed : ∀ a, (oldA a).finish = (oldA a).start
  seedAPeriods : ∀ a j, (oldA a).integral (data j).seed =
    if (Sum.inl a : ι ⊕ Unit) = j then 1 else 0
  seedResidues : ∀ j, (data j).residue =
    if j = Sum.inr () then 1 / (((2 * Real.pi : ℝ) : ℂ) * Complex.I) else 0
  kernelAPeriods : ∀ a j k (w : PoleCircle (data j).radius),
    (oldA a).integral ((data j).scalarKernelAt k w) = 0

namespace NormalizedSeedCollection

variable {B : BaseCharts X} {S : FiniteHolAtlas X} {e₁ e₂ : S.ι}

def fixed (N : NormalizedSeedCollection (ι := ι) B S e₁ e₂) : ι ⊕ Unit → FixedKernelData B S e₁ e₂ :=
  fun j => (N.data j).toFixedKernelData

def parameter (N : NormalizedSeedCollection (ι := ι) B S e₁ e₂) (n : ℕ) : Parameter :=
  sequenceParameter N.fixed n

omit [Fintype ι] in
theorem first_chart (N : NormalizedSeedCollection (ι := ι) B S e₁ e₂) : S.chart e₁ = B.first :=
  (N.data (Sum.inr ())).first_chart

omit [Fintype ι] in
theorem second_chart (N : NormalizedSeedCollection (ι := ι) B S e₁ e₂) : S.chart e₂ = B.second :=
  (N.data (Sum.inr ())).second_chart

variable [ChartedSpace ℂ X]

def form (N : NormalizedSeedCollection (ι := ι) B S e₁ e₂)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) (n : ℕ) (j : ι ⊕ Unit) :
    Differential (plumbingDifferentialAtlas B (N.parameter n) S hcharts hfirst hsecond) ℂ :=
  differentialSequence N.fixed N.first_chart N.second_chart hcharts hfirst hsecond j n

def aCycles (N : NormalizedSeedCollection (ι := ι) B S e₁ e₂)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) (n : ℕ) :
    (a : ι ⊕ Unit) → ChartChain (plumbingDifferentialAtlas B (N.parameter n) S hcharts hfirst hsecond)
      (aCycleSegments N.oldSegments a) :=
  plumbingACycle B (N.parameter n) S hcharts hfirst hsecond N.oldSegments N.oldA

theorem aCycles_closed (N : NormalizedSeedCollection (ι := ι) B S e₁ e₂)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) (n : ℕ) (a : ι ⊕ Unit) :
    (N.aCycles hcharts hfirst hsecond n a).finish = (N.aCycles hcharts hfirst hsecond n a).start :=
  plumbingACycle_closed B (N.parameter n) S hcharts hfirst hsecond N.oldSegments N.oldA N.oldA_closed a

end NormalizedSeedCollection
end ArithCoh.Jorgenson.Degeneration.Fay
