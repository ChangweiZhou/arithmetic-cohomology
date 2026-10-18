module

public import RequestProject.Archimedean.ThetaFamily.AbelPeriodCocycleLocalConstancy
public import Mathlib.RingTheory.Finiteness.Basic

/-! The finite integer span of the actual compact-overlap period transitions. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "V" => ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth →ₗ[ℂ] ℂ
local instance abelFiniteTransitionPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable [ConnectedSpace (ComplexRationalPoint C σ)]

/-- Finitely many transition periods from each pair of compact chart cores. -/
def abelFiniteTransitionValues (p : ComplexRationalPoint C σ)
    (F : Finset (AbelCompactChartDisk C σ hSmooth)) : Set (abelIntegralPeriods C σ hSmooth p) :=
  ⋃ D ∈ F, ⋃ E ∈ F, range (compactAbelPeriodTransition C σ hSmooth p D E)

theorem abelFiniteTransitionValues_finite (p : ComplexRationalPoint C σ)
    (F : Finset (AbelCompactChartDisk C σ hSmooth)) :
    (abelFiniteTransitionValues C σ hSmooth p F).Finite :=
  F.finite_toSet.biUnion fun D _ => F.finite_toSet.biUnion fun E _ =>
    compactAbelPeriodTransition_range_finite C σ hSmooth p D E

/-- The integer span is taken inside the original ambient algebraic dual. -/
def abelFiniteTransitionSpan (p : ComplexRationalPoint C σ)
    (F : Finset (AbelCompactChartDisk C σ hSmooth)) : Submodule ℤ V :=
  Submodule.span ℤ (Subtype.val '' abelFiniteTransitionValues C σ hSmooth p F)

theorem abelFiniteTransitionSpan_fg (p : ComplexRationalPoint C σ)
    (F : Finset (AbelCompactChartDisk C σ hSmooth)) :
    (abelFiniteTransitionSpan C σ hSmooth p F).FG :=
  Submodule.fg_span ((abelFiniteTransitionValues_finite C σ hSmooth p F).image Subtype.val)

theorem abelFiniteTransitionSpan_le_periods (p : ComplexRationalPoint C σ)
    (F : Finset (AbelCompactChartDisk C σ hSmooth)) :
    abelFiniteTransitionSpan C σ hSmooth p F ≤ abelIntegralPeriods C σ hSmooth p := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v, _, rfl⟩
  exact v.property

theorem compactAbelPeriodTransition_mem_span (p : ComplexRationalPoint C σ)
    (F : Finset (AbelCompactChartDisk C σ hSmooth))
    (D E : AbelCompactChartDisk C σ hSmooth) (hD : D ∈ F) (hE : E ∈ F)
    (x : ↥(D.core C σ hSmooth ∩ E.core C σ hSmooth)) :
    (compactAbelPeriodTransition C σ hSmooth p D E x : V) ∈
      abelFiniteTransitionSpan C σ hSmooth p F := by
  apply Submodule.subset_span
  refine ⟨compactAbelPeriodTransition C σ hSmooth p D E x, ?_, rfl⟩
  exact mem_iUnion.mpr ⟨D, mem_iUnion.mpr ⟨hD,
    mem_iUnion.mpr ⟨E, mem_iUnion.mpr ⟨hE, mem_range_self x⟩⟩⟩⟩

/-- Modulo the finite transition span, both actual local lifts agree on every core overlap. -/
theorem anchoredLocalAbelLift_mkQ_eq (p : ComplexRationalPoint C σ)
    (F : Finset (AbelCompactChartDisk C σ hSmooth))
    (D E : AbelCompactChartDisk C σ hSmooth) (hD : D ∈ F) (hE : E ∈ F)
    (x : ↥(D.core C σ hSmooth ∩ E.core C σ hSmooth)) :
    (abelFiniteTransitionSpan C σ hSmooth p F).mkQ
        (anchoredLocalAbelLift C σ hSmooth p E.outer
          ⟨x.val, E.core_subset_outer C σ hSmooth x.property.2⟩) =
      (abelFiniteTransitionSpan C σ hSmooth p F).mkQ
        (anchoredLocalAbelLift C σ hSmooth p D.outer
          ⟨x.val, D.core_subset_outer C σ hSmooth x.property.1⟩) := by
  apply (Submodule.Quotient.eq (abelFiniteTransitionSpan C σ hSmooth p F)).mpr
  exact compactAbelPeriodTransition_mem_span C σ hSmooth p F D E hD hE x

end ArithCoh.Archimedean.ThetaFamily
