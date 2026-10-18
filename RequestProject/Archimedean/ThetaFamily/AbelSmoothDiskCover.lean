module

public import RequestProject.Archimedean.ThetaFamily.AbelCharacterCocycle
public import RequestProject.Archimedean.ComplexFibreSmoothPartitions

/-! An actual finite Abel-disk cover with a constructed subordinate smooth
partition, fixed independently of every period character. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Manifold Topology

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance abelSmoothDiskCoverTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

structure AbelSmoothDiskCover where
  disks : Finset (AbelCompactChartDisk C σ hSmooth)
  inner_cover : ∀ q : ComplexRationalPoint C σ, ∃ D ∈ disks,
    q ∈ (D.inner C σ hSmooth).domain C σ hSmooth
  weight : ↥disks → ComplexRationalPoint C σ → ℝ
  smooth : ∀ i, ComplexFibreFrameSmoothWeight C σ hSmooth O (weight i)
  support : ∀ i, tsupport (weight i) ⊆ i.val.outer.domain C σ hSmooth
  sum_one : ∀ q, ∑ i, weight i q = 1

def AbelSmoothDiskCover.opens (D : AbelSmoothDiskCover C σ hSmooth) (i : ↥D.disks) :
    ComplexFibreAnalyticOpen C σ := abelDiskOpen C σ hSmooth i.val.outer

theorem AbelSmoothDiskCover.iSup_opens (D : AbelSmoothDiskCover C σ hSmooth) :
    (⨆ i, D.opens C σ hSmooth i) = ⊤ := by
  apply top_unique
  intro q _
  obtain ⟨E, hE, hq⟩ := D.inner_cover q
  exact Opens.mem_iSup.mpr ⟨⟨E, hE⟩,
    E.core_subset_outer C σ hSmooth (E.inner_subset_core C σ hSmooth hq)⟩

/-- Both the finite cover and the subordinate smooth partition are constructed. -/
theorem exists_abelSmoothDiskCover : Nonempty (AbelSmoothDiskCover C σ hSmooth) := by
  classical
  obtain ⟨F, hF⟩ := exists_finite_abelCompactChartDisk_cover C σ hSmooth
  let U (i : ↥F) := abelDiskOpen C σ hSmooth i.val.outer
  have hU : (⨆ i, U i) = ⊤ := by
    apply top_unique
    intro q _
    obtain ⟨E, hE, hq⟩ := hF q
    exact Opens.mem_iSup.mpr ⟨⟨E, hE⟩,
      E.core_subset_outer C σ hSmooth (E.inner_subset_core C σ hSmooth hq)⟩
  letI := complexFibreChartedSpace C σ hSmooth
  obtain ⟨ρ, hρ⟩ := complexFibre_exists_smoothPartition C σ hSmooth U hU
  refine ⟨⟨F, hF, fun i => ρ i, ?_, hρ, ?_⟩⟩
  · intro i a
    exact complexFibre_contMDiff_frame_pullback C σ hSmooth O (ρ i) (ρ i).contMDiff a
  · intro q
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ q)

def abelSmoothDiskCover : AbelSmoothDiskCover C σ hSmooth :=
  Classical.choice (exists_abelSmoothDiskCover C σ hSmooth)

end ArithCoh.Archimedean.ThetaFamily
