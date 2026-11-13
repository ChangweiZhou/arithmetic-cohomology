module

public import RequestProject.Archimedean.ThetaFamily.AbelCompactDiskCover
public import RequestProject.Archimedean.ComplexFibreHausdorff

/-! Compact core overlaps lie inside both genuine outer chart disks. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance abelCompactOverlapPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

theorem AbelCompactChartDisk.isCompact_overlap
    (D E : AbelCompactChartDisk C σ hSmooth) :
    IsCompact (D.core C σ hSmooth ∩ E.core C σ hSmooth) := by
  letI := complexRationalPoint_t2Space C σ
  exact (D.isCompact_core C σ hSmooth).inter (E.isCompact_core C σ hSmooth)

theorem AbelCompactChartDisk.overlap_subset_outer
    (D E : AbelCompactChartDisk C σ hSmooth) :
    D.core C σ hSmooth ∩ E.core C σ hSmooth ⊆
      D.outer.domain C σ hSmooth ∩ E.outer.domain C σ hSmooth := by
  intro p hp
  exact ⟨D.core_subset_outer C σ hSmooth hp.1, E.core_subset_outer C σ hSmooth hp.2⟩

/-- The constructed finite family of compact cores itself covers the curve. -/
theorem exists_finite_abelCompactCore_cover :
    ∃ F : Finset (AbelCompactChartDisk C σ hSmooth),
      ∀ p : ComplexRationalPoint C σ, ∃ D ∈ F, p ∈ D.core C σ hSmooth := by
  obtain ⟨F, hF⟩ := exists_finite_abelCompactChartDisk_cover C σ hSmooth
  refine ⟨F, fun p => ?_⟩
  obtain ⟨D, hD, hp⟩ := hF p
  exact ⟨D, hD, D.inner_subset_core C σ hSmooth hp⟩

end ArithCoh.Archimedean.ThetaFamily
