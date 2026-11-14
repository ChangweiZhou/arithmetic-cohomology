module

public import RequestProject.Jorgenson.Surface.AtlasPort.ContinuousReceivingCoefficient
public import RequestProject.Jorgenson.Surface.AtlasPort.PartitionTargetCutoff

/-! The same-chart receiving coefficient contains exactly one coordinate
partition weight. Its larger cutoff cancels on the actual smaller support,
including the zero extension outside the chart target. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set

open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛) (j : P.frames)

theorem complexFibreContinuousReceivingCoefficient_self
    (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℝ))
    (f : ℂ → ℂ) (x : ℂ) :
    complexFibreContinuousReceivingCoefficient 𝔛 P j j ζ f x =
      (complexFibrePartitionChartWeight 𝔛 P j x : ℂ) * (ζ x : ℂ) * f x := by
  classical
  let φ := complexFibreLineFrameChart 𝔛 j.val
  change (P.weight j (φ.symm x) : ℂ) *
      complexFibreLineFrameCoefficient 𝔛 j.val j.val x *
      (ζ (φ (φ.symm x)) : ℂ) * f (φ (φ.symm x)) = _
  by_cases hx : x ∈ φ.target
  · rw [complexFibreLineFrameCoefficient_self 𝔛 j.val x hx,
      mul_one,φ.right_inv hx,complexFibrePartitionChartWeight_apply 𝔛 P j hx]
  · have hn : x ∉ (φ.symm.trans φ).source := fun h => hx h.1
    rw [complexFibreLineFrameCoefficient_eq_zero_off_overlap 𝔛 j.val j.val x hn]
    have hx' : x ∉ (complexFibreLineFrameChart 𝔛 j.val).target := hx
    simp only [mul_zero,zero_mul,complexFibrePartitionChartWeight,if_neg hx',Complex.ofReal_zero]

theorem complexFibreContinuousReceivingCoefficient_largerCutoff_self
    (f : ℂ → ℂ)
    (hf : tsupport f ⊆ tsupport (complexFibrePartitionTargetCutoff 𝔛 P j))
    (x : ℂ) :
    complexFibreContinuousReceivingCoefficient 𝔛 P j j
      (complexFibrePartitionLargerTargetCutoff 𝔛 P j) f x =
      (complexFibrePartitionChartWeight 𝔛 P j x : ℂ) * f x := by
  rw [complexFibreContinuousReceivingCoefficient_self 𝔛 P j]
  by_cases hx : x ∈ tsupport f
  · rw [complexFibrePartitionLargerTargetCutoff_eq_one 𝔛 P j (hf hx),
      Complex.ofReal_one,mul_one]
  · rw [image_eq_zero_of_notMem_tsupport hx,mul_zero,mul_zero]

end ArithCoh.Archimedean.AtlasPort