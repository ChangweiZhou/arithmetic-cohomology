module

public import RequestProject.Archimedean.ComplexFibreGlobalTransitions
public import RequestProject.Archimedean.ComplexFibreHausdorff
public import RequestProject.Archimedean.ComplexFibreCompact
public import RequestProject.Archimedean.ComplexFibreLineFrameCharts
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth subordinate partitions on the actual complex fibre

The existing analytic atlas is a real smooth atlas by restriction of scalars.
The already proved Hausdorffness and compactness of the actual complex points
then supply genuine smooth partitions subordinate to arbitrary analytic-open
covers. No partition, smooth extension, or acyclicity is assumed.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves
open scoped ContDiff Manifold Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance smoothPartitionPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The unchanged analytic point atlas is smooth over the real scalar field. -/
theorem complexFibre_isRealSmoothManifold :
    letI := complexFibreChartedSpace C σ hSmooth
    IsManifold (modelWithCornersSelf ℝ ℂ) ∞ (ComplexRationalPoint C σ) := by
  letI := complexFibreChartedSpace C σ hSmooth
  apply isManifold_of_contDiffOn (modelWithCornersSelf ℝ ℂ) ∞ (ComplexRationalPoint C σ)
  intro e e' he he'
  change e ∈ Set.range (complexFibreGlobalChartAt C σ hSmooth) at he
  change e' ∈ Set.range (complexFibreGlobalChartAt C σ hSmooth) at he'
  rcases he with ⟨p, rfl⟩
  rcases he' with ⟨q, rfl⟩
  have h := complexFibreGlobalChartAt_transition_analyticOnNhd C σ hSmooth p q
  have hs := (h.contDiffOn_of_completeSpace (n := ∞)).restrict_scalars ℝ
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.id_comp, Function.comp_id, Set.preimage_id, Set.range_id, Set.inter_univ]
    using hs

/-- Every analytic-open cover of the actual compact fibre has a subordinate
smooth partition, with topological supports inside the specified opens. -/
theorem complexFibre_exists_smoothPartition {ι : Type*}
    (U : ι → Opens (ComplexRationalPoint C σ)) (hU : (⨆ i, U i) = ⊤) :
    letI := complexFibreChartedSpace C σ hSmooth
    ∃ ρ : SmoothPartitionOfUnity ι (modelWithCornersSelf ℝ ℂ)
      (ComplexRationalPoint C σ) Set.univ,
      ρ.IsSubordinate (fun i => (U i : Set (ComplexRationalPoint C σ))) := by
  letI := complexFibreChartedSpace C σ hSmooth
  letI := complexFibre_isRealSmoothManifold C σ hSmooth
  letI := complexRationalPoint_t2Space C σ
  letI := complexRationalPoint_compactSpace C σ
  refine SmoothPartitionOfUnity.exists_isSubordinate
    (M := ComplexRationalPoint C σ) (ι := ι) (modelWithCornersSelf ℝ ℂ)
    (s := Set.univ) isClosed_univ
    (fun i : ι => (U i : Set (ComplexRationalPoint C σ)))
    (fun i => (U i).isOpen) ?_
  intro x _
  have hx : x ∈ (⨆ i, U i) := by rw [hU]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  exact Set.mem_iUnion.mpr ⟨i, hi⟩

/-- A genuinely smooth scalar has ordinary real-smooth expressions in every
fixed actual global chart. -/
theorem complexFibre_contMDiff_chart_pullback (ρ : ComplexRationalPoint C σ → ℝ)
    (hρ : letI := complexFibreChartedSpace C σ hSmooth
      ContMDiff (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℝ) ∞ ρ)
    (p : ComplexRationalPoint C σ) :
    ContDiffOn ℝ ∞ (fun z => ρ ((complexFibreGlobalChartAt C σ hSmooth p).symm z))
      (complexFibreGlobalChartAt C σ hSmooth p).target := by
  letI := complexFibreChartedSpace C σ hSmooth
  letI := complexFibre_isRealSmoothManifold C σ hSmooth
  have hc := contMDiffOn_chart_symm (I := modelWithCornersSelf ℝ ℂ)
    (n := ∞) (x := p)
  exact (hρ.comp_contMDiffOn hc).contDiffOn

/-- The weight condition needed for supported line extension follows for the
actual frame charts by restriction of their unchanged inverse functions. -/
theorem complexFibre_contMDiff_frame_pullback (L : C.X.Modules)
    (ρ : ComplexRationalPoint C σ → ℝ)
    (hρ : letI := complexFibreChartedSpace C σ hSmooth
      ContMDiff (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℝ) ∞ ρ)
    (i : ComplexFibreLineFrameChartIndex C σ L) :
    ContDiffOn ℝ ∞ (fun z => ρ ((complexFibreLineFrameChart C σ hSmooth L i).symm z))
      (complexFibreLineFrameChart C σ hSmooth L i).target := by
  exact (complexFibre_contMDiff_chart_pullback C σ hSmooth ρ hρ i.center).mono
    (by intro z hz; exact hz.1)

end ArithCoh.Archimedean
