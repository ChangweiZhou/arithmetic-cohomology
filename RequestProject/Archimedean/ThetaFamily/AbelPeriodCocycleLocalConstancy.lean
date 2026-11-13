module

public import RequestProject.Archimedean.ThetaFamily.AbelPeriodCocycle
public import RequestProject.Archimedean.ThetaFamily.AbelCompactDiskOverlap
public import Mathlib.Topology.LocallyConstant.Basic

/-! Actual period transitions are locally constant; their images on the
constructed compact core overlaps are finite, even for disconnected overlaps. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance abelCocycleLocallyConstantPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable [ConnectedSpace (ComplexRationalPoint C σ)]

/-- Local path connectedness of the actual atlas makes period transitions locally constant. -/
theorem abelPeriodTransition_isLocallyConstant (p : ComplexRationalPoint C σ)
    (D E : AbelChartDisk C σ hSmooth) :
    IsLocallyConstant (abelPeriodTransition C σ hSmooth p D E) := by
  letI := complexFibreChartedSpace C σ hSmooth
  letI : LocPathConnectedSpace (ComplexRationalPoint C σ) :=
    ChartedSpace.locPathConnectedSpace ℂ (ComplexRationalPoint C σ)
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro x
  let U := D.domain C σ hSmooth ∩ E.domain C σ hSmooth
  have hU : IsOpen U := (D.isOpen_domain C σ hSmooth).inter (E.isOpen_domain C σ hSmooth)
  refine ⟨Subtype.val ⁻¹' pathComponentIn U x.val,
    (hU.pathComponentIn x.val).preimage continuous_subtype_val,
    mem_pathComponentIn_self x.property, ?_⟩
  intro y hy
  have j : JoinedIn U x.val y.val := hy
  apply abelPeriodTransition_eq_of_path C σ hSmooth p D E x y j.somePath
  rintro _ ⟨t, rfl⟩
  exact j.somePath_mem t

/-- Restrict the actual period transition to the actual compact core intersection. -/
def compactAbelPeriodTransition (p : ComplexRationalPoint C σ)
    (D E : AbelCompactChartDisk C σ hSmooth)
    (x : ↥(D.core C σ hSmooth ∩ E.core C σ hSmooth)) :
    abelIntegralPeriods C σ hSmooth p :=
  abelPeriodTransition C σ hSmooth p D.outer E.outer
    ⟨x.val, D.overlap_subset_outer C σ hSmooth E x.property⟩

/-- Compactness gives finitely many genuine period values on each core overlap. -/
theorem compactAbelPeriodTransition_range_finite (p : ComplexRationalPoint C σ)
    (D E : AbelCompactChartDisk C σ hSmooth) :
    (range (compactAbelPeriodTransition C σ hSmooth p D E)).Finite := by
  letI : CompactSpace ↥(D.core C σ hSmooth ∩ E.core C σ hSmooth) :=
    isCompact_iff_compactSpace.mp (D.isCompact_overlap C σ hSmooth E)
  have hc : Continuous (fun x : ↥(D.core C σ hSmooth ∩ E.core C σ hSmooth) =>
      (⟨x.val, D.overlap_subset_outer C σ hSmooth E x.property⟩ :
        ↥(D.outer.domain C σ hSmooth ∩ E.outer.domain C σ hSmooth))) :=
    continuous_subtype_val.subtype_mk _
  exact ((abelPeriodTransition_isLocallyConstant C σ hSmooth p D.outer E.outer).comp_continuous hc).range_finite

end ArithCoh.Archimedean.ThetaFamily
