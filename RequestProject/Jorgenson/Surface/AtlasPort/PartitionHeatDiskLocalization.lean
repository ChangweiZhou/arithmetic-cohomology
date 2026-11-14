module

public import RequestProject.Archimedean.ChartHeatFiniteDiskLocalization
public import RequestProject.Jorgenson.Surface.AtlasPort.PartitionDbar
public import RequestProject.Jorgenson.Surface.AtlasPort.PartitionTargetCutoff

/-! Refine the actual partition weight inside the receiving cutoff region.
Every doubled closed disk stays in its original chart and in the support
of the fixed receiving cutoff required by the genuine graph adapter. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set Metric

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)

local notation "ρ" => complexFibrePartitionComplexWeightTest 𝔛 P
local notation "χ" => complexFibrePartitionTargetCutoff 𝔛 P

def complexFibrePartitionHeatLocalizationTarget (i : P.frames) : Opens ℂ :=
  ⟨(complexFibreLineFrameTarget 𝔛 i.val : Set ℂ) ∩ {z | χ i z ≠ 0},
    (complexFibreLineFrameTarget 𝔛 i.val).isOpen.inter
      (isClosed_eq (χ i).contDiff.continuous continuous_const).isOpen_compl⟩

theorem complexFibrePartitionComplexWeightTest_tsupport_localizationTarget (i : P.frames) :
    tsupport (ρ i : ℂ → ℂ) ⊆ complexFibrePartitionHeatLocalizationTarget 𝔛 P i := by
  have hs : tsupport (ρ i : ℂ → ℂ) ⊆
      tsupport (complexFibrePartitionChartWeight 𝔛 P i) :=
    tsupport_comp_subset (by simp : ((0 : ℝ) : ℂ) = 0)
      (complexFibrePartitionChartWeight 𝔛 P i)
  intro z hz
  refine ⟨(ρ i).tsupport_subset hz,?_⟩
  change χ i z ≠ 0
  rw [complexFibrePartitionTargetCutoff_eq_one 𝔛 P i
    (complexFibrePartitionChartWeight_tsupport 𝔛 P i (hs hz))]
  exact one_ne_zero

def complexFibrePartitionHeatLocalizationTest (i : P.frames) :
    𝓓(complexFibrePartitionHeatLocalizationTarget 𝔛 P i,ℂ) where
  toFun := ρ i
  contDiff' := (ρ i).contDiff
  hasCompactSupport' := (ρ i).hasCompactSupport
  tsupport_subset' := complexFibrePartitionComplexWeightTest_tsupport_localizationTarget
    𝔛 P i

theorem exists_complexFibrePartitionHeatDiskLocalization (i : P.frames) :
    ∃ (r : tsupport (ρ i : ℂ → ℂ) → ℝ)
      (J : Finset (tsupport (ρ i : ℂ → ℂ))),
      (∀ a : tsupport (ρ i : ℂ → ℂ), 0 < r a ∧
        closedBall (a : ℂ) (2*r a) ⊆ complexFibreLineFrameTarget 𝔛 i.val ∧
        closedBall (a : ℂ) (2*r a) ⊆ tsupport (χ i : ℂ → ℝ)) ∧
      ∃ η : ∀ j : J,
        𝓓((⟨ball (j.val.val) (r j.val),isOpen_ball⟩ : Opens ℂ),ℂ),
        ∀ z : ℂ, (∑ j : J, η j z) = ρ i z := by
  obtain ⟨r,J,hr,η,hη⟩ := exists_chartHeatFiniteDiskLocalization
    (complexFibrePartitionHeatLocalizationTest 𝔛 P i)
  refine ⟨r,J,?_,η,hη⟩
  intro a
  refine ⟨(hr a).1,fun z hz => ((hr a).2 hz).1,?_⟩
  intro z hz
  exact subset_tsupport (χ i : ℂ → ℝ) (Function.mem_support.mpr ((hr a).2 hz).2)

end ArithCoh.Archimedean.AtlasPort