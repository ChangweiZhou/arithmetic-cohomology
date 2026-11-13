module

public import RequestProject.Archimedean.ThetaFamily.AbelPeriodLattice
public import Mathlib.Topology.Algebra.Group.Quotient

/-! The literal compact Hausdorff additive quotient by the actual integral
periods. This is a topological quotient; no complex-manifold atlas or Picard
classification is asserted here. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Module Submodule
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance abelPeriodQuotientPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The additive quotient of the intrinsic-energy dual by exactly the actual
based-loop period image. It is not declared a complex vector space. -/
abbrev AbelPeriodTorus (p : ComplexRationalPoint C σ) :=
  AbelNormedPeriodSpace C σ hSmooth ⧸ (abelNormedIntegralPeriods C σ hSmooth p).toAddSubgroup

/-- The literal quotient projection. -/
def abelPeriodProjection (p : ComplexRationalPoint C σ) :
    AbelNormedPeriodSpace C σ hSmooth →+ AbelPeriodTorus C σ hSmooth p :=
  QuotientAddGroup.mk' (abelNormedIntegralPeriods C σ hSmooth p).toAddSubgroup

theorem abelPeriodProjection_continuous (p : ComplexRationalPoint C σ) :
    Continuous (abelPeriodProjection C σ hSmooth p) := QuotientAddGroup.continuous_mk

theorem abelPeriodProjection_surjective (p : ComplexRationalPoint C σ) :
    Function.Surjective (abelPeriodProjection C σ hSmooth p) := QuotientAddGroup.mk'_surjective _

variable [ConnectedSpace (ComplexRationalPoint C σ)]

instance abelNormedPeriodSubgroup_isClosed (p : ComplexRationalPoint C σ) :
    IsClosed ((abelNormedIntegralPeriods C σ hSmooth p).toAddSubgroup :
      Set (AbelNormedPeriodSpace C σ hSmooth)) := by
  letI : DiscreteTopology (abelNormedIntegralPeriods C σ hSmooth p).toAddSubgroup :=
    inferInstanceAs (DiscreteTopology (abelNormedIntegralPeriods C σ hSmooth p))
  exact AddSubgroup.isClosed_of_discrete

instance abelPeriodTorus_t2Space (p : ComplexRationalPoint C σ) :
    T2Space (AbelPeriodTorus C σ hSmooth p) := by
  infer_instance

/-- Compactness follows from the proved full lattice, applied to the actual
periodic quotient projection. -/
instance abelPeriodTorus_compactSpace (p : ComplexRationalPoint C σ) :
    CompactSpace (AbelPeriodTorus C σ hSmooth p) := by
  have h := IsZLattice.isCompact_range_of_periodic
    (E := AbelNormedPeriodSpace C σ hSmooth)
    (abelNormedIntegralPeriods C σ hSmooth p)
    (abelPeriodProjection C σ hSmooth p)
    (abelPeriodProjection_continuous C σ hSmooth p) (by
      intro z w hw
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      simpa only [add_sub_cancel_left] using hw)
  rw [Set.range_eq_univ.mpr (abelPeriodProjection_surjective C σ hSmooth p)] at h
  exact isCompact_univ_iff.mp h

end ArithCoh.Archimedean.ThetaFamily
