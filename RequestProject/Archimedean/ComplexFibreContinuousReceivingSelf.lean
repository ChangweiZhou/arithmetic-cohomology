module

public import RequestProject.Archimedean.ComplexFibreContinuousReceivingCoefficient
public import RequestProject.Archimedean.ComplexFibrePartitionTargetCutoff

/-! The same-chart receiving coefficient contains exactly one coordinate
partition weight. Its larger cutoff cancels on the actual smaller support,
including the zero extension outside the chart target. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance continuousReceivingSelfPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (j : P.frames)

theorem complexFibreContinuousReceivingCoefficient_self
    (ζ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ))
    (f : ℂ → ℂ) (x : ℂ) :
    complexFibreContinuousReceivingCoefficient C σ hSmooth L P j j ζ f x =
      (complexFibrePartitionChartWeight C σ hSmooth L P j x : ℂ) * (ζ x : ℂ) * f x := by
  classical
  let φ := complexFibreLineFrameChart C σ hSmooth L j.val
  change (P.weight j (φ.symm x) : ℂ) *
      complexFibreLineFrameCoefficient C σ hSmooth L j.val j.val x *
      (ζ (φ (φ.symm x)) : ℂ) * f (φ (φ.symm x)) = _
  by_cases hx : x ∈ φ.target
  · rw [complexFibreLineFrameCoefficient_self C σ hSmooth L j.val x hx,
      mul_one,φ.right_inv hx,complexFibrePartitionChartWeight_apply C σ hSmooth L P j hx]
  · have hn : x ∉ (φ.symm.trans φ).source := fun h => hx h.1
    rw [complexFibreLineFrameCoefficient_eq_zero_off_overlap C σ hSmooth L j.val j.val x hn]
    have hx' : x ∉ (complexFibreLineFrameChart C σ hSmooth L j.val).target := hx
    simp only [mul_zero,zero_mul,complexFibrePartitionChartWeight,if_neg hx',Complex.ofReal_zero]

theorem complexFibreContinuousReceivingCoefficient_largerCutoff_self
    (f : ℂ → ℂ)
    (hf : tsupport f ⊆ tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P j))
    (x : ℂ) :
    complexFibreContinuousReceivingCoefficient C σ hSmooth L P j j
      (complexFibrePartitionLargerTargetCutoff C σ hSmooth L P j) f x =
      (complexFibrePartitionChartWeight C σ hSmooth L P j x : ℂ) * f x := by
  rw [complexFibreContinuousReceivingCoefficient_self C σ hSmooth L P j]
  by_cases hx : x ∈ tsupport f
  · rw [complexFibrePartitionLargerTargetCutoff_eq_one C σ hSmooth L P j (hf hx),
      Complex.ofReal_one,mul_one]
  · rw [image_eq_zero_of_notMem_tsupport hx,mul_zero,mul_zero]

end ArithCoh.Archimedean
