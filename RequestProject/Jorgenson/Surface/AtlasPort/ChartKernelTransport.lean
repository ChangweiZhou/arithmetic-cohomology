module

public import RequestProject.Jorgenson.Surface.AtlasPort.CutoffOverlapCompact

/-! Literal transport of a plane kernel through the original chart
transition, line coefficient and receiving partition weight. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)

def complexFibreChartKernelTransport (i j : P.frames)
    (F : ℝ → ℂ → ℂ → ℂ) (t : ℝ) (x y : ℂ) : ℂ := by
  classical
  let φi := complexFibreLineFrameChart 𝔛 i.val
  let φj := complexFibreLineFrameChart 𝔛 j.val
  let T := φi.symm.trans φj
  exact if x ∈ T.source then
    (P.weight i (φi.symm x) : ℂ) *
      complexFibreLineFrameCoefficient 𝔛 i.val j.val x * F t (T x) y
    else 0

theorem complexFibreChartKernelTransport_apply (i j : P.frames)
    (F : ℝ → ℂ → ℂ → ℂ) (t : ℝ) (x y : ℂ)
    (hx : x ∈ ((complexFibreLineFrameChart 𝔛 i.val).symm.trans
      (complexFibreLineFrameChart 𝔛 j.val)).source) :
    complexFibreChartKernelTransport 𝔛 P i j F t x y =
      (P.weight i ((complexFibreLineFrameChart 𝔛 i.val).symm x) : ℂ) *
        complexFibreLineFrameCoefficient 𝔛 i.val j.val x *
          F t (((complexFibreLineFrameChart 𝔛 i.val).symm.trans
            (complexFibreLineFrameChart 𝔛 j.val)) x) y := by
  simp only [complexFibreChartKernelTransport, if_pos hx]

theorem complexFibreChartKernelTransport_target_zero (i j : P.frames)
    (F : ℝ → ℂ → ℂ → ℂ) (t : ℝ) (y : ℂ)
    (hF : ∀ z ∉ tsupport (complexFibrePartitionTargetCutoff 𝔛 P j),
      F t z y = 0) {x : ℂ}
    (hx : x ∉ complexFibreCutoffOverlapCompact 𝔛 P i j) :
    complexFibreChartKernelTransport 𝔛 P i j F t x y = 0 := by
  classical
  by_cases ho : x ∈ ((complexFibreLineFrameChart 𝔛 i.val).symm.trans
      (complexFibreLineFrameChart 𝔛 j.val)).source
  · rw [complexFibreChartKernelTransport_apply 𝔛 P i j F t x y ho]
    by_cases hw : P.weight i ((complexFibreLineFrameChart 𝔛 i.val).symm x) = 0
    · simp only [hw, Complex.ofReal_zero, zero_mul]
    · have hψ : ((complexFibreLineFrameChart 𝔛 i.val).symm.trans
          (complexFibreLineFrameChart 𝔛 j.val)) x ∉
            tsupport (complexFibrePartitionTargetCutoff 𝔛 P j) :=
        fun hs => hx (mem_complexFibreCutoffOverlapCompact 𝔛 P i j ho hw hs)
      rw [hF _ hψ, mul_zero]
  · simp only [complexFibreChartKernelTransport, if_neg ho]

theorem complexFibreChartKernelTransport_tsupport (i j : P.frames)
    (F : ℝ → ℂ → ℂ → ℂ) (t : ℝ) (y : ℂ)
    (hF : ∀ z ∉ tsupport (complexFibrePartitionTargetCutoff 𝔛 P j),
      F t z y = 0) :
    tsupport (fun x => complexFibreChartKernelTransport 𝔛 P i j F t x y) ⊆
      complexFibreCutoffOverlapCompact 𝔛 P i j := by
  apply closure_minimal _
    (complexFibreCutoffOverlapCompact_isCompact 𝔛 P i j).isClosed
  intro x hx
  by_contra hxs
  exact (Function.mem_support.mp hx)
    (complexFibreChartKernelTransport_target_zero 𝔛 P i j F t y hF hxs)

end ArithCoh.Archimedean.AtlasPort