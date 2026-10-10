module

public import RequestProject.Archimedean.ComplexFibreGlobalChartTestLift

/-! The genuine larger receiving cutoff multiplies whole-plane tests before
their original global extension. It cancels exactly on columns supported in
the smaller chosen cutoff, retaining the target ψ² and source ψ factors. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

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

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance receivingChartTestPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

def complexFibreGlobalChartTestLift (j : ComplexFibreLineFrameChartIndex C σ L)
    (ζ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j, ℝ)) :
    𝓓((⊤ : Opens ℂ), ℂ) →ₗ[ℂ] complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤ :=
  (complexFibreGlobalChartTestSection C σ hSmooth L j).comp (chartReceivingCutoffTestLinear ζ)

theorem complexFibreGlobalChartTestLift_largerCutoff
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (j : P.frames)
    (u : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℂ))
    (hu : tsupport u ⊆ tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P j)) :
    complexFibreGlobalChartTestLift C σ hSmooth L j.val
      (complexFibrePartitionLargerTargetCutoff C σ hSmooth L P j)
      (chartCoefficientTestOnPlane u) = complexFibreGlobalChartTestSection C σ hSmooth L j.val u := by
  apply congrArg (complexFibreGlobalChartTestSection C σ hSmooth L j.val)
  apply TestFunction.ext
  intro x
  change (complexFibrePartitionLargerTargetCutoff C σ hSmooth L P j x : ℂ) * u x = u x
  by_cases hx : x ∈ tsupport u
  · rw [complexFibrePartitionLargerTargetCutoff_eq_one C σ hSmooth L P j (hu hx),
      Complex.ofReal_one, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

theorem complexFibrePartitionCoefficientTest_receivingColumn
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i j : P.frames)
    (u : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℂ))
    (hu : tsupport u ⊆ tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P j)) (x : ℂ) :
    complexFibrePartitionCoefficientTest C σ hSmooth L P i
      (complexFibreGlobalChartTestLift C σ hSmooth L j.val
        (complexFibrePartitionLargerTargetCutoff C σ hSmooth L P j)
        (chartCoefficientTestOnPlane u)) x =
      complexFibreChartKernelTransport C σ hSmooth L P i j (fun _ z _ => u z) 0 x 0 := by
  rw [complexFibreGlobalChartTestLift_largerCutoff C σ hSmooth L P j u hu]
  exact complexFibrePartitionCoefficientTest_globalChartTestSection C σ hSmooth L P i j u x

end ArithCoh.Archimedean
