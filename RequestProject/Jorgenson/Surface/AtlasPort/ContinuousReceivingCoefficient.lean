module

public import RequestProject.Jorgenson.Surface.AtlasPort.ReceivingChartL2Bound

/-! Literal receiving coefficients for continuous plane functions. The
genuine cutoff and partition weights confine them to the compact receiving
overlap, so continuity only uses the chart transition on its actual source.
The multiplier bound is independent of the input function. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set Filter

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)

def complexFibreContinuousReceivingCoefficient (i j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℝ))
    (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  complexFibreReceivingMultiplier 𝔛 P i j ζ x *
    f (((complexFibreLineFrameChart 𝔛 i.val).symm.trans
      (complexFibreLineFrameChart 𝔛 j.val)) x)

theorem complexFibreContinuousReceivingCoefficient_zero_off (i j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℝ))
    (f : ℂ → ℂ) {x : ℂ}
    (hx : x ∉ complexFibreReceivingOverlapCompact 𝔛 P i j ζ) :
    complexFibreContinuousReceivingCoefficient 𝔛 P i j ζ f x = 0 := by
  let φi := complexFibreLineFrameChart 𝔛 i.val
  let φj := complexFibreLineFrameChart 𝔛 j.val
  change (P.weight i (φi.symm x) : ℂ) *
      complexFibreLineFrameCoefficient 𝔛 i.val j.val x *
      (ζ ((φi.symm.trans φj) x) : ℂ) * f ((φi.symm.trans φj) x) = 0
  by_cases ho : x ∈ (φi.symm.trans φj).source
  · by_cases hw : P.weight i (φi.symm x) = 0
    · simp only [hw, Complex.ofReal_zero, zero_mul]
    · have hz : (φi.symm.trans φj) x ∉ tsupport ζ := fun h =>
        hx (mem_complexFibreReceivingOverlapCompact 𝔛 P i j ζ ho hw h)
      simp only [image_eq_zero_of_notMem_tsupport hz,
        Complex.ofReal_zero, mul_zero, zero_mul]
  · simp only [complexFibreLineFrameCoefficient_eq_zero_off_overlap 𝔛 i.val j.val x ho,
      mul_zero, zero_mul]

theorem complexFibreContinuousReceivingCoefficient_tsupport (i j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℝ)) (f : ℂ → ℂ) :
    tsupport (complexFibreContinuousReceivingCoefficient 𝔛 P i j ζ f) ⊆
      complexFibreReceivingOverlapCompact 𝔛 P i j ζ := by
  apply closure_minimal _
    (complexFibreReceivingOverlapCompact_isCompact 𝔛 P i j ζ).isClosed
  intro x hx
  by_contra hxs
  exact (Function.mem_support.mp hx)
    (complexFibreContinuousReceivingCoefficient_zero_off 𝔛 P i j ζ f hxs)

theorem complexFibreContinuousReceivingCoefficient_hasCompactSupport (i j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℝ)) (f : ℂ → ℂ) :
    HasCompactSupport (complexFibreContinuousReceivingCoefficient 𝔛 P i j ζ f) :=
  (complexFibreReceivingOverlapCompact_isCompact 𝔛 P i j ζ).of_isClosed_subset
    (isClosed_tsupport _) (complexFibreContinuousReceivingCoefficient_tsupport 𝔛 P i j ζ f)

theorem continuous_complexFibreContinuousReceivingCoefficient (i j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℝ))
    (f : ℂ → ℂ) (hf : Continuous f) :
    Continuous (complexFibreContinuousReceivingCoefficient 𝔛 P i j ζ f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let φi := complexFibreLineFrameChart 𝔛 i.val
  let φj := complexFibreLineFrameChart 𝔛 j.val
  let T := φi.symm.trans φj
  let S := complexFibreReceivingOverlapCompact 𝔛 P i j ζ
  have hS : IsCompact S := complexFibreReceivingOverlapCompact_isCompact 𝔛 P i j ζ
  by_cases hx : x ∈ S
  · have ho : x ∈ T.source :=
      complexFibreReceivingOverlapCompact_subset_overlap 𝔛 P i j ζ hx
    have hT : ContinuousAt T x := T.continuousOn.continuousAt (T.open_source.mem_nhds ho)
    have hm : ContinuousAt (complexFibreLineFrameCoefficient 𝔛 i.val j.val) x :=
      (complexFibreLineFrameCoefficient_analyticOnNhd 𝔛 i.val j.val).continuousOn.continuousAt
        (T.open_source.mem_nhds ho)
    have hw : ContinuousAt (fun z => (P.weight i (φi.symm z) : ℂ)) x :=
      Complex.continuous_ofReal.continuousAt.comp
        ((P.smooth i i.val).continuousOn.continuousAt (φi.open_target.mem_nhds ho.1))
    have hζ : ContinuousAt (fun z => (ζ (T z) : ℂ)) x :=
      Complex.continuous_ofReal.continuousAt.comp (ζ.contDiff.continuous.continuousAt.comp hT)
    exact ((hw.mul hm).mul hζ).mul (hf.continuousAt.comp hT)
  · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hx] with z hz
    exact complexFibreContinuousReceivingCoefficient_zero_off 𝔛 P i j ζ f hz

theorem exists_complexFibreContinuousReceivingCoefficient_norm_bound (i j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℝ)) :
    ∃ B ≥ 0, ∀ (f : ℂ → ℂ) (x : ℂ),
      ‖complexFibreContinuousReceivingCoefficient 𝔛 P i j ζ f x‖ ≤
        B * ‖f (((complexFibreLineFrameChart 𝔛 i.val).symm.trans
          (complexFibreLineFrameChart 𝔛 j.val)) x)‖ := by
  let S := complexFibreReceivingOverlapCompact 𝔛 P i j ζ
  obtain ⟨B, hB⟩ :=
    (complexFibreReceivingOverlapCompact_isCompact 𝔛 P i j ζ).bddAbove_image
      (complexFibreReceivingMultiplier_continuousOn 𝔛 P i j ζ).norm
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro f x
  by_cases hx : x ∈ S
  · rw [complexFibreContinuousReceivingCoefficient, norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((hB (mem_image_of_mem _ hx)).trans (le_max_left _ _)) (norm_nonneg _)
  · rw [complexFibreContinuousReceivingCoefficient_zero_off 𝔛 P i j ζ f hx, norm_zero]
    exact mul_nonneg (le_max_right _ _) (norm_nonneg _)

end ArithCoh.Archimedean.AtlasPort