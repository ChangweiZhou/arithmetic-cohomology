module

public import RequestProject.Archimedean.ChartHeatFiniteDiskLocalization
public import RequestProject.Archimedean.ComplexFibrePartitionDbar
public import RequestProject.Archimedean.ComplexFibrePartitionTargetCutoff

/-! Refine the actual partition weight inside the receiving cutoff region.
Every doubled closed disk stays in its original chart and in the support
of the fixed receiving cutoff required by the genuine graph adapter. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Metric
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance partitionHeatDiskPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)

local notation "ρ" => complexFibrePartitionComplexWeightTest C σ hSmooth L P
local notation "χ" => complexFibrePartitionTargetCutoff C σ hSmooth L P

def complexFibrePartitionHeatLocalizationTarget (i : P.frames) : Opens ℂ :=
  ⟨(complexFibreLineFrameTarget C σ hSmooth L i.val : Set ℂ) ∩ {z | χ i z ≠ 0},
    (complexFibreLineFrameTarget C σ hSmooth L i.val).isOpen.inter
      (isClosed_eq (χ i).contDiff.continuous continuous_const).isOpen_compl⟩

theorem complexFibrePartitionComplexWeightTest_tsupport_localizationTarget (i : P.frames) :
    tsupport (ρ i : ℂ → ℂ) ⊆ complexFibrePartitionHeatLocalizationTarget C σ hSmooth L P i := by
  have hs : tsupport (ρ i : ℂ → ℂ) ⊆
      tsupport (complexFibrePartitionChartWeight C σ hSmooth L P i) :=
    tsupport_comp_subset (by simp : ((0 : ℝ) : ℂ) = 0)
      (complexFibrePartitionChartWeight C σ hSmooth L P i)
  intro z hz
  refine ⟨(ρ i).tsupport_subset hz,?_⟩
  change χ i z ≠ 0
  rw [complexFibrePartitionTargetCutoff_eq_one C σ hSmooth L P i
    (complexFibrePartitionChartWeight_tsupport C σ hSmooth L P i (hs hz))]
  exact one_ne_zero

def complexFibrePartitionHeatLocalizationTest (i : P.frames) :
    𝓓(complexFibrePartitionHeatLocalizationTarget C σ hSmooth L P i,ℂ) where
  toFun := ρ i
  contDiff' := (ρ i).contDiff
  hasCompactSupport' := (ρ i).hasCompactSupport
  tsupport_subset' := complexFibrePartitionComplexWeightTest_tsupport_localizationTarget
    C σ hSmooth L P i

theorem exists_complexFibrePartitionHeatDiskLocalization (i : P.frames) :
    ∃ (r : tsupport (ρ i : ℂ → ℂ) → ℝ)
      (J : Finset (tsupport (ρ i : ℂ → ℂ))),
      (∀ a : tsupport (ρ i : ℂ → ℂ), 0 < r a ∧
        closedBall (a : ℂ) (2*r a) ⊆ complexFibreLineFrameTarget C σ hSmooth L i.val ∧
        closedBall (a : ℂ) (2*r a) ⊆ tsupport (χ i : ℂ → ℝ)) ∧
      ∃ η : ∀ j : J,
        𝓓((⟨ball (j.val.val) (r j.val),isOpen_ball⟩ : Opens ℂ),ℂ),
        ∀ z : ℂ, (∑ j : J, η j z) = ρ i z := by
  obtain ⟨r,J,hr,η,hη⟩ := exists_chartHeatFiniteDiskLocalization
    (complexFibrePartitionHeatLocalizationTest C σ hSmooth L P i)
  refine ⟨r,J,?_,η,hη⟩
  intro a
  refine ⟨(hr a).1,fun z hz => ((hr a).2 hz).1,?_⟩
  intro z hz
  exact subset_tsupport (χ i : ℂ → ℝ) (Function.mem_support.mpr ((hr a).2 hz).2)

end ArithCoh.Archimedean
