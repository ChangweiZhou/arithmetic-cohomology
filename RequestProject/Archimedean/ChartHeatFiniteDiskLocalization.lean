module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Complex.Basic

/-! A compact smooth test on an arbitrary planar open set is a finite
sum of compact smooth tests in inner disks whose doubled closed disks
remain in that open set. No convexity or single-disk chart hypothesis is
used. This is the geometric refinement needed by the local trace theorem. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric
open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean

private theorem exists_nestedDisk_radii {Ω : Opens ℂ} {F : Set ℂ} (hF : F ⊆ Ω) :
    ∃ r : F → ℝ, (∀ i : F, 0 < r i) ∧ (∀ i : F, closedBall (i : ℂ) (2*r i) ⊆ Ω) := by
  have hpoint : ∀ i : F, ∃ r : ℝ, 0 < r ∧ closedBall (i : ℂ) (2*r) ⊆ Ω := by
    intro i
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp Ω.isOpen (i : ℂ) (hF i.property)
    refine ⟨ε/4,by positivity,?_⟩
    intro z hz
    apply hball
    change dist z (i : ℂ) < ε
    have hd : dist z (i : ℂ) ≤ 2*(ε/4) := hz
    linarith
  choose r hrpos hrsub using hpoint
  exact ⟨r,hrpos,hrsub⟩

private theorem exists_finite_innerDisk_cover {F : Set ℂ} (hF : IsCompact F)
    (r : F → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ J : Finset F, F ⊆ ⋃ j : J, ball (j.val.val) (r j.val) := by
  classical
  obtain ⟨J,hJ⟩ := hF.elim_finite_subcover (fun i : F => ball (i : ℂ) (r i))
    (fun _ => isOpen_ball)
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (hr ⟨z,hz⟩)⟩)
  refine ⟨J,?_⟩
  intro z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hJ hz)
  obtain ⟨hiJ,hzi⟩ := mem_iUnion.mp hi
  exact mem_iUnion.mpr ⟨⟨i,hiJ⟩,hzi⟩

private def partitionLocalizedTest {Ω U : Opens ℂ} (ρ : 𝓓(Ω,ℂ))
    (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ U) : 𝓓(U,ℂ) where
  toFun := fun z => f z • ρ z
  contDiff' := hf.smul ρ.contDiff
  hasCompactSupport' := ρ.hasCompactSupport.of_isClosed_subset
    (isClosed_tsupport (fun z : ℂ => f z • ρ z))
    (tsupport_smul_subset_right f (ρ : ℂ → ℂ))
  tsupport_subset' := (tsupport_smul_subset_left f (ρ : ℂ → ℂ)).trans hs

theorem exists_chartHeatFiniteOpenLocalization {Ω : Opens ℂ} (ρ : 𝓓(Ω,ℂ))
    {ι : Type*} [Fintype ι] (U : ι → Opens ℂ)
    (hcover : tsupport (ρ : ℂ → ℂ) ⊆ ⋃ i, (U i : Set ℂ)) :
    ∃ η : ∀ i, 𝓓(U i,ℂ), ∀ z : ℂ, (∑ i, η i z) = ρ z := by
  classical
  obtain ⟨f,hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ,ℂ)) (M := ℂ) (isClosed_tsupport (ρ : ℂ → ℂ))
    (fun i => (U i : Set ℂ)) (fun i => (U i).isOpen) hcover
  let η : ∀ i, 𝓓(U i,ℂ) := fun i =>
    partitionLocalizedTest ρ (f i) (f i).contMDiff.contDiff (hf i)
  refine ⟨η,?_⟩
  intro z
  change (∑ i, f i z • ρ z) = ρ z
  by_cases hz : ρ z = 0
  · simp only [hz,smul_zero,Finset.sum_const_zero]
  · have hsum : (∑ i, f i z) = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using
        f.sum_eq_one (subset_tsupport _ (Function.mem_support.mpr hz))
    rw [← Finset.sum_smul,hsum,one_smul]

theorem exists_chartHeatFiniteDiskLocalization {Ω : Opens ℂ} (ρ : 𝓓(Ω,ℂ)) :
    ∃ (r : tsupport (ρ : ℂ → ℂ) → ℝ)
      (J : Finset (tsupport (ρ : ℂ → ℂ))),
      (∀ i : tsupport (ρ : ℂ → ℂ), 0 < r i ∧ closedBall (i : ℂ) (2*r i) ⊆ Ω) ∧
      ∃ η : ∀ j : J,
        𝓓((⟨ball (j.val.val) (r j.val),isOpen_ball⟩ : Opens ℂ),ℂ),
        ∀ z : ℂ, (∑ j : J, η j z) = ρ z := by
  obtain ⟨r,hrpos,hrsub⟩ := exists_nestedDisk_radii ρ.tsupport_subset
  obtain ⟨J,hJ⟩ := exists_finite_innerDisk_cover ρ.hasCompactSupport r hrpos
  obtain ⟨η,hη⟩ := exists_chartHeatFiniteOpenLocalization ρ
    (fun j : J => (⟨ball (j.val.val) (r j.val),isOpen_ball⟩ : Opens ℂ)) hJ
  exact ⟨r,J,fun i => ⟨hrpos i,hrsub i⟩,η,hη⟩

end ArithCoh.Archimedean
