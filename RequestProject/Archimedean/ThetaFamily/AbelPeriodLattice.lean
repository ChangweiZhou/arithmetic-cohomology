module

public import RequestProject.Archimedean.ThetaFamily.AbelIntegerRealBasis
public import RequestProject.Archimedean.ThetaFamily.AbelPeriodNormedSpace
public import Mathlib.Algebra.Module.ZLattice.Basic

/-! Discreteness and full real span of the exact original period image in the
intrinsic-energy continuous dual. The integer basis is proved to be a real
basis using the actual character comparison; no lattice assumption is supplied. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Module Submodule
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance abelPeriodLatticeTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
variable [ConnectedSpace (ComplexRationalPoint C σ)]

/-- The same actual period basis in the explicitly identified normed dual. -/
def abelNormedRealPeriodBasis (p : ComplexRationalPoint C σ) :
    Basis (Fin (abelIntegerPeriodBasisData C σ hSmooth p).1) ℝ
      (AbelNormedPeriodSpace C σ hSmooth) :=
  (abelRealPeriodBasis C σ hSmooth p).map
    ((abelDualToNormedEquiv C σ hSmooth).restrictScalars ℝ)

theorem abelNormedIntegralPeriods_eq_span_basis (p : ComplexRationalPoint C σ) :
    abelNormedIntegralPeriods C σ hSmooth p =
      span ℤ (Set.range (abelNormedRealPeriodBasis C σ hSmooth p)) := by
  unfold abelNormedIntegralPeriods
  have hmap := congrArg
    (fun L : Submodule ℤ (ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth →ₗ[ℂ] ℂ) =>
      L.map ((abelDualToNormedEquiv C σ hSmooth).toLinearMap.restrictScalars ℤ))
    (abelIntegralPeriods_eq_span_realBasis C σ hSmooth p)
  refine hmap.trans ?_
  dsimp only
  rw [Submodule.map_span]
  congr 1
  change (abelDualToNormedEquiv C σ hSmooth) '' Set.range (abelRealPeriodBasis C σ hSmooth p) =
    Set.range ((abelRealPeriodBasis C σ hSmooth p).map
      ((abelDualToNormedEquiv C σ hSmooth).restrictScalars ℝ))
  rw [Basis.coe_map, Set.range_comp]
  rfl

/-- The exact image of the original integral-period module is discrete in the
intrinsic norm topology, rather than merely containing a chosen sublattice. -/
instance abelNormedIntegralPeriods_discreteTopology (p : ComplexRationalPoint C σ) :
    DiscreteTopology (abelNormedIntegralPeriods C σ hSmooth p) := by
  rw [abelNormedIntegralPeriods_eq_span_basis C σ hSmooth p]
  let hN : NormedAddCommGroup (AbelNormedPeriodSpace C σ hSmooth) := inferInstance
  let hS : @NormedSpace ℝ (AbelNormedPeriodSpace C σ hSmooth) _ hN.toSeminormedAddCommGroup := inferInstance
  exact @ZSpan.instDiscreteTopologySubtypeMemSubmoduleIntSpanRangeCoeBasisRealOfFinite
    (AbelNormedPeriodSpace C σ hSmooth) _ hN hS
    (abelNormedRealPeriodBasis C σ hSmooth p) inferInstance

/-- The original periods form a full lattice in the actual energy continuous dual. -/
instance abelNormedIntegralPeriods_isZLattice (p : ComplexRationalPoint C σ) :
    IsZLattice ℝ (E := AbelNormedPeriodSpace C σ hSmooth) (abelNormedIntegralPeriods C σ hSmooth p) := by
  constructor
  rw [abelNormedIntegralPeriods_eq_span_basis C σ hSmooth p, span_span_of_tower]
  exact (abelNormedRealPeriodBasis C σ hSmooth p).span_eq

theorem abelNormedIntegralPeriods_real_span_eq_top (p : ComplexRationalPoint C σ) :
    span ℝ (abelNormedIntegralPeriods C σ hSmooth p : Set (AbelNormedPeriodSpace C σ hSmooth)) = ⊤ := by
  rw [abelNormedIntegralPeriods_eq_span_basis C σ hSmooth p, span_span_of_tower]
  exact (abelNormedRealPeriodBasis C σ hSmooth p).span_eq

/-- The integer rank is the actual real dual dimension, a consequence of the
proved lattice comparison and the explicit original-period equivalence. -/
theorem abelIntegralPeriods_finrank_eq (p : ComplexRationalPoint C σ) :
    Module.finrank ℤ (abelIntegralPeriods C σ hSmooth p) =
      Module.finrank ℝ (ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth →ₗ[ℂ] ℂ) := by
  calc
    _ = Module.finrank ℤ (abelNormedIntegralPeriods C σ hSmooth p) :=
      (abelIntegralPeriodsNormedEquiv C σ hSmooth p).finrank_eq
    _ = Module.finrank ℝ (AbelNormedPeriodSpace C σ hSmooth) :=
      ZLattice.rank ℝ (E := AbelNormedPeriodSpace C σ hSmooth) (abelNormedIntegralPeriods C σ hSmooth p)
    _ = _ := ((abelDualToNormedEquiv C σ hSmooth).restrictScalars ℝ).finrank_eq.symm

end ArithCoh.Archimedean.ThetaFamily
