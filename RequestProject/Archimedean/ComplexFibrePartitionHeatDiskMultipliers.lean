module

public import RequestProject.Archimedean.ComplexFibrePartitionHeatSupportedDiskLocalization

/-! Retain the actual smooth multipliers in the finite disk refinement.
They partition one on the original weight support, and each refined test
is literally its multiplier times the original weight. This localizes the
counted diagonal without division by a partition weight at its zeros. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Metric
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean

theorem exists_chartHeatFiniteOpenMultipliers {Ω : Opens ℂ} (ρ : 𝓓(Ω,ℂ))
    {ι : Type*} [Fintype ι] (U : ι → Opens ℂ) (η₀ : ∀ i, 𝓓(U i,ℂ))
    (hsum₀ : ∀ z : ℂ, (∑ i, η₀ i z) = ρ z) :
    ∃ α : ι → ℂ → ℝ,
      (∀ i, ContDiff ℝ ∞ (α i)) ∧
      (∀ i, tsupport (α i) ⊆ U i) ∧
      (∀ i z, α i z ∈ Icc (0 : ℝ) 1) ∧
      ∀ z ∈ tsupport (ρ : ℂ → ℂ), (∑ i, α i z) = 1 := by
  classical
  have hsupport : Function.support (ρ : ℂ → ℂ) ⊆ ⋃ i, tsupport (η₀ i : ℂ → ℂ) := by
    intro z hz
    by_contra hnot
    have hzero (i : ι) : η₀ i z = 0 := by
      by_contra hne
      exact hnot (mem_iUnion.mpr ⟨i,subset_tsupport _ (Function.mem_support.mpr hne)⟩)
    have hz0 : ρ z = 0 := (hsum₀ z).symm.trans (by simp only [hzero,Finset.sum_const_zero])
    exact (Function.mem_support.mp hz) hz0
  have hclosed : IsClosed (⋃ i, tsupport (η₀ i : ℂ → ℂ)) :=
    isClosed_iUnion_of_finite (fun i => isClosed_tsupport (η₀ i : ℂ → ℂ))
  have hcover : tsupport (ρ : ℂ → ℂ) ⊆ ⋃ i, (U i : Set ℂ) :=
    (closure_minimal hsupport hclosed).trans (iUnion_mono fun i => (η₀ i).tsupport_subset)
  obtain ⟨f,hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ,ℂ)) (M := ℂ) (isClosed_tsupport (ρ : ℂ → ℂ))
    (fun i => (U i : Set ℂ)) (fun i => (U i).isOpen) hcover
  refine ⟨fun i z => f i z,fun i => (f i).contMDiff.contDiff,hf,
    fun i z => ⟨f.nonneg i z,f.le_one i z⟩,?_⟩
  intro z hz
  simpa only [finsum_eq_sum_of_fintype] using f.sum_eq_one hz

private def diskMultiplierProduct {Ω U : Opens ℂ} (α : 𝓓(U,ℝ)) (ρ : 𝓓(Ω,ℂ)) :
    𝓓(U,ℂ) where
  toFun := fun z => (α z : ℂ) * ρ z
  contDiff' := (Complex.ofRealCLM.contDiff.comp α.contDiff).mul ρ.contDiff
  hasCompactSupport' := ρ.hasCompactSupport.of_isClosed_subset
    (isClosed_tsupport (fun z : ℂ => (α z : ℂ) * ρ z)) tsupport_mul_subset_right
  tsupport_subset' := tsupport_mul_subset_left.trans
    ((tsupport_comp_subset (by simp : ((0 : ℝ) : ℂ) = 0) (α : ℂ → ℝ)).trans α.tsupport_subset)

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance partitionHeatDiskMultipliersPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)

local notation "ρ" => complexFibrePartitionComplexWeightTest C σ hSmooth L P
local notation "χ" => complexFibrePartitionTargetCutoff C σ hSmooth L P

theorem exists_complexFibrePartitionHeatDiskMultipliers (i : P.frames) :
    ∃ (r : tsupport (ρ i : ℂ → ℂ) → ℝ)
      (J : Finset (tsupport (ρ i : ℂ → ℂ))),
      (∀ a : tsupport (ρ i : ℂ → ℂ), 0 < r a ∧
        closedBall (a : ℂ) (2*r a) ⊆ complexFibreLineFrameTarget C σ hSmooth L i.val ∧
        closedBall (a : ℂ) (2*r a) ⊆ tsupport (χ i : ℂ → ℝ)) ∧
      ∃ α : ∀ j : J,
        𝓓((⟨ball (j.val.val) (r j.val),isOpen_ball⟩ : Opens ℂ),ℝ),
        (∀ j z, α j z ∈ Icc (0 : ℝ) 1) ∧
        (∀ z ∈ tsupport (ρ i : ℂ → ℂ), (∑ j : J, α j z) = 1) ∧
        ∃ η : ∀ j : J,
          𝓓((⟨ball (j.val.val) (r j.val),isOpen_ball⟩ : Opens ℂ),ℂ),
          (∀ j z, η j z = (α j z : ℂ) * ρ i z) ∧
          (∀ j, tsupport (η j : ℂ → ℂ) ⊆ tsupport (ρ i : ℂ → ℂ)) ∧
          (∀ j z, z ∈ tsupport (η j : ℂ → ℂ) → χ i z = 1) ∧
          ∀ z : ℂ, (∑ j : J, η j z) = ρ i z := by
  classical
  obtain ⟨r,J,hr,η₀,_,_,hsum₀⟩ :=
    exists_complexFibrePartitionHeatDiskLocalization_supported C σ hSmooth L P i
  obtain ⟨a,ha,hsa,hab,hsum⟩ := exists_chartHeatFiniteOpenMultipliers (ρ i)
    (fun j : J => (⟨ball (j.val.val) (r j.val),isOpen_ball⟩ : Opens ℂ)) η₀ hsum₀
  let α : ∀ j : J, 𝓓((⟨ball (j.val.val) (r j.val),isOpen_ball⟩ : Opens ℂ),ℝ) :=
    fun j => {
      toFun := a j
      contDiff' := ha j
      hasCompactSupport' := (isCompact_closedBall (j.val.val) (r j.val)).of_isClosed_subset
        (isClosed_tsupport (a j)) ((hsa j).trans ball_subset_closedBall)
      tsupport_subset' := hsa j }
  let η : ∀ j : J, 𝓓((⟨ball (j.val.val) (r j.val),isOpen_ball⟩ : Opens ℂ),ℂ) :=
    fun j => diskMultiplierProduct (α j) (ρ i)
  have hηsupport (j : J) : tsupport (η j : ℂ → ℂ) ⊆ tsupport (ρ i : ℂ → ℂ) := by
    change tsupport (fun z : ℂ => (α j z : ℂ) * ρ i z) ⊆ tsupport (ρ i : ℂ → ℂ)
    exact tsupport_mul_subset_right
  refine ⟨r,J,hr,α,hab,hsum,η,fun _ _ => rfl,hηsupport,
    fun j z hz => complexFibrePartitionTargetCutoff_eq_one_on_complexWeightTest
      C σ hSmooth L P i (hηsupport j hz),?_⟩
  intro z
  change (∑ j : J, (α j z : ℂ) * ρ i z) = ρ i z
  by_cases hz : ρ i z = 0
  · simp only [hz,mul_zero,Finset.sum_const_zero]
  · have hα : (∑ j : J, (α j z : ℂ)) = 1 := by
      have h := hsum z (subset_tsupport _ (Function.mem_support.mpr hz))
      change (∑ j : J, a j z) = 1 at h
      change (∑ j : J, (a j z : ℂ)) = 1
      exact_mod_cast h
    rw [← Finset.sum_mul,hα,one_mul]

end ArithCoh.Archimedean
