module

public import RequestProject.Jorgenson.Degeneration.FayAPeriodUniqueness
public import RequestProject.Jorgenson.Degeneration.FayNormalizedPlumbingForms
public import RequestProject.Jorgenson.Degeneration.SurfaceNormalizedBasisCompleteness

/-! # Complete actual normalized bases on the common plumbing family

Fixed-base normalized first-kind completeness, fixed scalar kernel data and
fixed A-period normalization suffice. Varying zero-period uniqueness,
spanning, and the actual normalized geometric basis are derived.
-/

@[expose] public noncomputable section

open Set Topology Module

namespace ArithCoh.Jorgenson.Degeneration.Fay.NormalizedSeedCollection

open ArithCoh.Jorgenson.Surface Differentials Plumbing Conformal

universe u v
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {B : BaseCharts X} {S : FiniteHolAtlas X} {e₁ e₂ : S.ι}
variable (N : NormalizedSeedCollection (ι := ι) B S e₁ e₂)
variable (F : FixedNormalizedFirstKindBasis B S e₁ e₂ N.oldSegments N.oldA)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
variable (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)

include F

theorem periods_separate (n : ℕ)
    (ω : Differential (plumbingDifferentialAtlas B (N.parameter n) S hcharts hfirst hsecond) ℂ)
    (hzero : ∀ a, (N.aCycles hcharts hfirst hsecond n a).integral ω = 0) :
    classOf (plumbingDifferentialAtlas B (N.parameter n) S hcharts hfirst hsecond) ω = 0 := by
  have hv := sequenceParameter_valid N.fixed (Sum.inr ()) n
  have hcore := hzero (Sum.inr ())
  change (coreChartChain B (N.parameter n) S hcharts hfirst hsecond).integral ω = 0 at hcore
  rw [coreChartChain_integral] at hcore
  exact zero_class_of_a_periods B (N.parameter n) S hcharts hfirst hsecond
    (N.fixed (Sum.inr ())) N.first_chart N.second_chart hv.1 hv.2
    N.oldSegments N.oldA F
    (fun j k => (N.data (Sum.inr ())).kernel_chain_zero k (N.oldA j)
      (N.kernelAPeriods j (Sum.inr ()) k)) ω hcore (fun j => hzero (Sum.inl j))

theorem geometric_expansion (n : ℕ)
    (ω : Differential (plumbingDifferentialAtlas B (N.parameter n) S hcharts hfirst hsecond) ℂ) :
    classOf (plumbingDifferentialAtlas B (N.parameter n) S hcharts hfirst hsecond) ω =
      ∑ j, (N.aCycles hcharts hfirst hsecond n j).integral ω •
        N.geometricForm hcharts hfirst hsecond n j :=
  normalized_class_expansion (aCycleSegments N.oldSegments)
    (N.aCycles hcharts hfirst hsecond n) (N.form hcharts hfirst hsecond n)
    (N.a_periods hcharts hfirst hsecond n) (N.periods_separate F hcharts hfirst hsecond n) ω

def geometricBasis (n : ℕ) :
    Basis (ι ⊕ Unit) ℂ (DifferentialClass (plumbingDifferentialAtlas B (N.parameter n) S hcharts hfirst hsecond)) :=
  normalizedGeometricBasis (aCycleSegments N.oldSegments)
    (N.aCycles hcharts hfirst hsecond n) (N.form hcharts hfirst hsecond n)
    (N.a_periods hcharts hfirst hsecond n) (N.periods_separate F hcharts hfirst hsecond n)

theorem geometricBasis_apply (n : ℕ) (j : ι ⊕ Unit) :
    N.geometricBasis F hcharts hfirst hsecond n j = N.geometricForm hcharts hfirst hsecond n j :=
  normalizedGeometricBasis_apply _ _ _ _ _ j

end ArithCoh.Jorgenson.Degeneration.Fay.NormalizedSeedCollection
