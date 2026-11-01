module

public import RequestProject.Jorgenson.Surface.AtlasPort.GlobalChartL2Lift

/-! Reconstruction from the original partition-weighted coefficients.
The proof uses the actual line-frame descent law and sum of partition weights.
The larger receiving cutoff cancels on the proved analysis support. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)

theorem complexFibrePartitionCoefficientTest_support_targetCutoff (j : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    tsupport (complexFibrePartitionCoefficientTest 𝔛 P j f) ⊆
      tsupport (complexFibrePartitionTargetCutoff 𝔛 P j) := by
  intro x hx
  apply subset_tsupport
  apply Function.mem_support.mpr
  rw [complexFibrePartitionTargetCutoff_eq_one 𝔛 P j
    (complexFibrePartitionCoefficientTest_tsupport 𝔛 P j f hx)]
  exact one_ne_zero

theorem complexFibreGlobalChartTestSection_partitionCoefficient (j : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (i : 𝔛.ι)
    (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart 𝔛 ⊤ i).target}) :
    (complexFibreGlobalChartTestSection 𝔛 j.val
      (complexFibrePartitionCoefficientTest 𝔛 P j f)).val i z =
      P.weight j ((complexFibreLineFrameChart 𝔛 i).symm z.val) • f.val i z := by
  rw [complexFibreGlobalChartTestSection_apply]
  exact complexFibrePartitionCoefficientTest_transport 𝔛 P f i j z.property.1

theorem complexFibreGlobalChartTestSection_sum_partition
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    (∑ j : P.frames, complexFibreGlobalChartTestSection 𝔛 j.val
      (complexFibrePartitionCoefficientTest 𝔛 P j f)) = f := by
  classical
  apply Subtype.ext
  funext i z
  simp only [Submodule.coe_sum, Finset.sum_apply]
  simp only [complexFibreGlobalChartTestSection_partitionCoefficient]
  rw [← Finset.sum_smul, P.sum_one, one_smul]

theorem complexFibreGlobalChartTestLift_sum_partition
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    (∑ j : P.frames, complexFibreGlobalChartTestLift 𝔛 j.val
      (complexFibrePartitionLargerTargetCutoff 𝔛 P j)
      (chartCoefficientTestOnPlane (complexFibrePartitionCoefficientTest 𝔛 P j f))) = f := by
  classical
  calc
    _ = ∑ j : P.frames, complexFibreGlobalChartTestSection 𝔛 j.val
        (complexFibrePartitionCoefficientTest 𝔛 P j f) := by
      apply Finset.sum_congr rfl
      intro j _
      exact complexFibreGlobalChartTestLift_largerCutoff 𝔛 P j _
        (complexFibrePartitionCoefficientTest_support_targetCutoff 𝔛 P j f)
    _ = f := complexFibreGlobalChartTestSection_sum_partition 𝔛 P f

end ArithCoh.Archimedean.AtlasPort