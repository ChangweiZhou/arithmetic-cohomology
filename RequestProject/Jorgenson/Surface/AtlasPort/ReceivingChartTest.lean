module

public import RequestProject.Jorgenson.Surface.AtlasPort.GlobalChartTestLift

/-! The genuine larger receiving cutoff multiplies whole-plane tests before
their original global extension. It cancels exactly on columns supported in
the smaller chosen cutoff, retaining the target ψ² and source ψ factors. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

def chartReceivingCutoffTestLinear {Ω : Opens ℂ} (ζ : 𝓓(Ω, ℝ)) :
    𝓓((⊤ : Opens ℂ), ℂ) →ₗ[ℂ] 𝓓(Ω, ℂ) where
  toFun f := chartSupportedCoefficientTest ζ ζ.contDiff ζ.hasCompactSupport ζ.tsupport_subset
    f f.contDiff.contDiffOn
  map_add' f g := by
    ext x
    exact smul_add (ζ x) (f x) (g x)
  map_smul' a f := by
    ext x
    exact smul_comm (ζ x) a (f x)

@[simp] theorem chartReceivingCutoffTestLinear_apply {Ω : Opens ℂ}
    (ζ : 𝓓(Ω, ℝ)) (f : 𝓓((⊤ : Opens ℂ), ℂ)) (x : ℂ) :
    chartReceivingCutoffTestLinear ζ f x = (ζ x : ℂ) * f x := rfl

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


def complexFibreGlobalChartTestLift (j : 𝔛.ι)
    (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℝ)) :
    𝓓((⊤ : Opens ℂ), ℂ) →ₗ[ℂ] complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤ :=
  (complexFibreGlobalChartTestSection 𝔛 j).comp (chartReceivingCutoffTestLinear ζ)

theorem complexFibreGlobalChartTestLift_largerCutoff
    (P : ComplexFibreFiniteFramePartition 𝔛) (j : P.frames)
    (u : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℂ))
    (hu : tsupport u ⊆ tsupport (complexFibrePartitionTargetCutoff 𝔛 P j)) :
    complexFibreGlobalChartTestLift 𝔛 j.val
      (complexFibrePartitionLargerTargetCutoff 𝔛 P j)
      (chartCoefficientTestOnPlane u) = complexFibreGlobalChartTestSection 𝔛 j.val u := by
  apply congrArg (complexFibreGlobalChartTestSection 𝔛 j.val)
  apply TestFunction.ext
  intro x
  change (complexFibrePartitionLargerTargetCutoff 𝔛 P j x : ℂ) * u x = u x
  by_cases hx : x ∈ tsupport u
  · rw [complexFibrePartitionLargerTargetCutoff_eq_one 𝔛 P j (hu hx),
      Complex.ofReal_one, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

theorem complexFibrePartitionCoefficientTest_receivingColumn
    (P : ComplexFibreFiniteFramePartition 𝔛) (i j : P.frames)
    (u : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℂ))
    (hu : tsupport u ⊆ tsupport (complexFibrePartitionTargetCutoff 𝔛 P j)) (x : ℂ) :
    complexFibrePartitionCoefficientTest 𝔛 P i
      (complexFibreGlobalChartTestLift 𝔛 j.val
        (complexFibrePartitionLargerTargetCutoff 𝔛 P j)
        (chartCoefficientTestOnPlane u)) x =
      complexFibreChartKernelTransport 𝔛 P i j (fun _ z _ => u z) 0 x 0 := by
  rw [complexFibreGlobalChartTestLift_largerCutoff 𝔛 P j u hu]
  exact complexFibrePartitionCoefficientTest_globalChartTestSection 𝔛 P i j u x

end ArithCoh.Archimedean.AtlasPort