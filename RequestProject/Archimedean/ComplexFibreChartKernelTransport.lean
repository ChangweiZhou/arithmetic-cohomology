module

public import RequestProject.Archimedean.ComplexFibreCutoffOverlapCompact

/-! Literal transport of a plane kernel through the original chart
transition, line coefficient and receiving partition weight. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance chartKernelTransportPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)

def complexFibreChartKernelTransport (i j : P.frames)
    (F : ℝ → ℂ → ℂ → ℂ) (t : ℝ) (x y : ℂ) : ℂ := by
  classical
  let φi := complexFibreLineFrameChart C σ hSmooth L i.val
  let φj := complexFibreLineFrameChart C σ hSmooth L j.val
  let T := φi.symm.trans φj
  exact if x ∈ T.source then
    (P.weight i (φi.symm x) : ℂ) *
      complexFibreLineFrameCoefficient C σ hSmooth L i.val j.val x * F t (T x) y
    else 0

theorem complexFibreChartKernelTransport_apply (i j : P.frames)
    (F : ℝ → ℂ → ℂ → ℂ) (t : ℝ) (x y : ℂ)
    (hx : x ∈ ((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j.val)).source) :
    complexFibreChartKernelTransport C σ hSmooth L P i j F t x y =
      (P.weight i ((complexFibreLineFrameChart C σ hSmooth L i.val).symm x) : ℂ) *
        complexFibreLineFrameCoefficient C σ hSmooth L i.val j.val x *
          F t (((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
            (complexFibreLineFrameChart C σ hSmooth L j.val)) x) y := by
  simp only [complexFibreChartKernelTransport, if_pos hx]

theorem complexFibreChartKernelTransport_target_zero (i j : P.frames)
    (F : ℝ → ℂ → ℂ → ℂ) (t : ℝ) (y : ℂ)
    (hF : ∀ z ∉ tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P j),
      F t z y = 0) {x : ℂ}
    (hx : x ∉ complexFibreCutoffOverlapCompact C σ hSmooth L P i j) :
    complexFibreChartKernelTransport C σ hSmooth L P i j F t x y = 0 := by
  classical
  by_cases ho : x ∈ ((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j.val)).source
  · rw [complexFibreChartKernelTransport_apply C σ hSmooth L P i j F t x y ho]
    by_cases hw : P.weight i ((complexFibreLineFrameChart C σ hSmooth L i.val).symm x) = 0
    · simp only [hw, Complex.ofReal_zero, zero_mul]
    · have hψ : ((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j.val)) x ∉
            tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P j) :=
        fun hs => hx (mem_complexFibreCutoffOverlapCompact C σ hSmooth L P i j ho hw hs)
      rw [hF _ hψ, mul_zero]
  · simp only [complexFibreChartKernelTransport, if_neg ho]

theorem complexFibreChartKernelTransport_tsupport (i j : P.frames)
    (F : ℝ → ℂ → ℂ → ℂ) (t : ℝ) (y : ℂ)
    (hF : ∀ z ∉ tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P j),
      F t z y = 0) :
    tsupport (fun x => complexFibreChartKernelTransport C σ hSmooth L P i j F t x y) ⊆
      complexFibreCutoffOverlapCompact C σ hSmooth L P i j := by
  apply closure_minimal _
    (complexFibreCutoffOverlapCompact_isCompact C σ hSmooth L P i j).isClosed
  intro x hx
  by_contra hxs
  exact (Function.mem_support.mp hx)
    (complexFibreChartKernelTransport_target_zero C σ hSmooth L P i j F t y hF hxs)

end ArithCoh.Archimedean
