module

public import RequestProject.Archimedean.ComplexFibrePartitionHeatDiskLocalization

/-! Preserve the original partition-test support when refining into disks.
The disk geometry is the accepted receiving-region localization. A smooth
partition multiplied by the original test retains its exact support, so
the fixed global receiving cutoff is one on every refined source support. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Metric
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean

private theorem test_tsupport_subset_finite_open_cover {Ω : Opens ℂ} (ρ : 𝓓(Ω,ℂ))
    {ι : Type*} [Fintype ι] (U : ι → Opens ℂ) (η : ∀ i, 𝓓(U i,ℂ))
    (hsum : ∀ z : ℂ, (∑ i, η i z) = ρ z) :
    tsupport (ρ : ℂ → ℂ) ⊆ ⋃ i, (U i : Set ℂ) := by
  classical
  have hsupport : Function.support (ρ : ℂ → ℂ) ⊆ ⋃ i, tsupport (η i : ℂ → ℂ) := by
    intro z hz
    by_contra hnot
    have hzero (i : ι) : η i z = 0 := by
      by_contra hne
      exact hnot (mem_iUnion.mpr ⟨i,subset_tsupport _ (Function.mem_support.mpr hne)⟩)
    have hz0 : ρ z = 0 := (hsum z).symm.trans (by simp only [hzero,Finset.sum_const_zero])
    exact (Function.mem_support.mp hz) hz0
  have hclosed : IsClosed (⋃ i, tsupport (η i : ℂ → ℂ)) :=
    isClosed_iUnion_of_finite (fun i => isClosed_tsupport (η i : ℂ → ℂ))
  exact (closure_minimal hsupport hclosed).trans (iUnion_mono fun i => (η i).tsupport_subset)

private def supportedPartitionTest {Ω U : Opens ℂ} (ρ : 𝓓(Ω,ℂ))
    (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ U) : 𝓓(U,ℂ) where
  toFun := fun z => f z • ρ z
  contDiff' := hf.smul ρ.contDiff
  hasCompactSupport' := ρ.hasCompactSupport.of_isClosed_subset
    (isClosed_tsupport (fun z : ℂ => f z • ρ z))
    (tsupport_smul_subset_right f (ρ : ℂ → ℂ))
  tsupport_subset' := (tsupport_smul_subset_left f (ρ : ℂ → ℂ)).trans hs

theorem exists_chartHeatFiniteOpenLocalization_supported {Ω : Opens ℂ} (ρ : 𝓓(Ω,ℂ))
    {ι : Type*} [Fintype ι] (U : ι → Opens ℂ) (η₀ : ∀ i, 𝓓(U i,ℂ))
    (hsum₀ : ∀ z : ℂ, (∑ i, η₀ i z) = ρ z) :
    ∃ η : ∀ i, 𝓓(U i,ℂ),
      (∀ i, tsupport (η i : ℂ → ℂ) ⊆ tsupport (ρ : ℂ → ℂ)) ∧
      ∀ z : ℂ, (∑ i, η i z) = ρ z := by
  classical
  have hcover := test_tsupport_subset_finite_open_cover ρ U η₀ hsum₀
  obtain ⟨f,hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ,ℂ)) (M := ℂ) (isClosed_tsupport (ρ : ℂ → ℂ))
    (fun i => (U i : Set ℂ)) (fun i => (U i).isOpen) hcover
  let η : ∀ i, 𝓓(U i,ℂ) := fun i =>
    supportedPartitionTest ρ (f i) (f i).contMDiff.contDiff (hf i)
  refine ⟨η,fun i => tsupport_smul_subset_right (fun z => f i z) (ρ : ℂ → ℂ),?_⟩
  intro z
  change (∑ i, f i z • ρ z) = ρ z
  by_cases hz : ρ z = 0
  · simp only [hz,smul_zero,Finset.sum_const_zero]
  · have hsum : (∑ i, f i z) = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using
        f.sum_eq_one (subset_tsupport _ (Function.mem_support.mpr hz))
    rw [← Finset.sum_smul,hsum,one_smul]

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance partitionHeatSupportedDiskPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)

local notation "ρ" => complexFibrePartitionComplexWeightTest C σ hSmooth L P
local notation "χ" => complexFibrePartitionTargetCutoff C σ hSmooth L P

theorem complexFibrePartitionTargetCutoff_eq_one_on_complexWeightTest
    (i : P.frames) {z : ℂ} (hz : z ∈ tsupport (ρ i : ℂ → ℂ)) : χ i z = 1 := by
  have hs : tsupport (ρ i : ℂ → ℂ) ⊆
      tsupport (complexFibrePartitionChartWeight C σ hSmooth L P i) :=
    tsupport_comp_subset (by simp : ((0 : ℝ) : ℂ) = 0)
      (complexFibrePartitionChartWeight C σ hSmooth L P i)
  exact complexFibrePartitionTargetCutoff_eq_one C σ hSmooth L P i
    (complexFibrePartitionChartWeight_tsupport C σ hSmooth L P i (hs hz))

theorem exists_complexFibrePartitionHeatDiskLocalization_supported (i : P.frames) :
    ∃ (r : tsupport (ρ i : ℂ → ℂ) → ℝ)
      (J : Finset (tsupport (ρ i : ℂ → ℂ))),
      (∀ a : tsupport (ρ i : ℂ → ℂ), 0 < r a ∧
        closedBall (a : ℂ) (2*r a) ⊆ complexFibreLineFrameTarget C σ hSmooth L i.val ∧
        closedBall (a : ℂ) (2*r a) ⊆ tsupport (χ i : ℂ → ℝ)) ∧
      ∃ η : ∀ j : J,
        𝓓((⟨ball (j.val.val) (r j.val),isOpen_ball⟩ : Opens ℂ),ℂ),
        (∀ j, tsupport (η j : ℂ → ℂ) ⊆ tsupport (ρ i : ℂ → ℂ)) ∧
        (∀ j z, z ∈ tsupport (η j : ℂ → ℂ) → χ i z = 1) ∧
        ∀ z : ℂ, (∑ j : J, η j z) = ρ i z := by
  obtain ⟨r,J,hr,η₀,hsum₀⟩ := exists_complexFibrePartitionHeatDiskLocalization C σ hSmooth L P i
  obtain ⟨η,hs,hsum⟩ := exists_chartHeatFiniteOpenLocalization_supported (ρ i)
    (fun j : J => (⟨ball (j.val.val) (r j.val),isOpen_ball⟩ : Opens ℂ)) η₀ hsum₀
  exact ⟨r,J,hr,η,hs,fun j z hz =>
    complexFibrePartitionTargetCutoff_eq_one_on_complexWeightTest C σ hSmooth L P i (hs j hz),hsum⟩

end ArithCoh.Archimedean
