module

public import RequestProject.Jorgenson.Surface.AtlasPort.ChartKernelTransport
public import RequestProject.Archimedean.ChartSourceFrozenHeatKernel
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Genuine column-mass transport on the actual cutoff overlap. Multiplier
and Jacobian constants are obtained from compactness of that overlap. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory Filter

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)

def complexFibreCutoffTransportMultiplier (i j : P.frames) (x : ℂ) : ℂ :=
  (P.weight i ((complexFibreLineFrameChart 𝔛 i.val).symm x) : ℂ) *
    complexFibreLineFrameCoefficient 𝔛 i.val j.val x

theorem complexFibreCutoffTransportMultiplier_continuousOn (i j : P.frames) :
    ContinuousOn (complexFibreCutoffTransportMultiplier 𝔛 P i j)
      (complexFibreCutoffOverlapCompact 𝔛 P i j) := by
  have hs := complexFibreCutoffOverlapCompact_subset_overlap 𝔛 P i j
  exact (Complex.continuous_ofReal.comp_continuousOn
    ((P.smooth i i.val).continuousOn.mono (fun _ hx => (hs hx).1))).mul
      ((complexFibreLineFrameCoefficient_analyticOnNhd 𝔛 i.val j.val).continuousOn.mono hs)

theorem exists_complexFibreCutoffOverlap_transport_constants (i j : P.frames) :
    ∃ R ≥ 0, ∃ δ > 0,
      (∀ x ∈ complexFibreCutoffOverlapCompact 𝔛 P i j,
        ‖complexFibreCutoffTransportMultiplier 𝔛 P i j x‖ ≤ R) ∧
      (∀ x ∈ complexFibreCutoffOverlapCompact 𝔛 P i j,
        δ ≤ Complex.normSq (deriv
          ((complexFibreLineFrameChart 𝔛 i.val).symm.trans
            (complexFibreLineFrameChart 𝔛 j.val)) x)) := by
  let S := complexFibreCutoffOverlapCompact 𝔛 P i j
  let T := (complexFibreLineFrameChart 𝔛 i.val).symm.trans
    (complexFibreLineFrameChart 𝔛 j.val)
  have hS := complexFibreCutoffOverlapCompact_isCompact 𝔛 P i j
  have hs := complexFibreCutoffOverlapCompact_subset_overlap 𝔛 P i j
  obtain ⟨R, hR⟩ := hS.bddAbove_image
    (complexFibreCutoffTransportMultiplier_continuousOn 𝔛 P i j).norm
  have hJ : ContinuousOn (fun x => Complex.normSq (deriv T x)) S :=
    Complex.continuous_normSq.comp_continuousOn
      (((complexFibreLineFrameChart_transition_analyticOnNhd 𝔛 i.val j.val).deriv).continuousOn.mono hs)
  obtain ⟨δ, hδ, hlower⟩ := hS.exists_forall_le' hJ (fun x hx =>
    Complex.normSq_pos.mpr (complexFibreFrameTransition_deriv_ne_zero 𝔛
      i.val j.val (hs hx)))
  refine ⟨max R 0, le_max_right _ _, δ, hδ, ?_, hlower⟩
  intro x hx
  exact (hR (mem_image_of_mem _ hx)).trans (le_max_left _ _)

theorem exists_complexFibreCutoffOverlap_transport_integral_bound (i j : P.frames) :
    ∃ B ≥ 0, ∀ g : ℂ → ℝ, Continuous g → (∀ z, 0 ≤ g z) → Integrable g →
      (∫ x in complexFibreCutoffOverlapCompact 𝔛 P i j,
        ‖complexFibreCutoffTransportMultiplier 𝔛 P i j x‖ *
          g (((complexFibreLineFrameChart 𝔛 i.val).symm.trans
            (complexFibreLineFrameChart 𝔛 j.val)) x)) ≤ B * ∫ z : ℂ, g z := by
  obtain ⟨R, hR, δ, hδ, hupper, hlower⟩ :=
    exists_complexFibreCutoffOverlap_transport_constants 𝔛 P i j
  refine ⟨R / δ, div_nonneg hR hδ.le, ?_⟩
  intro g hgc hg0 hgi
  let S := complexFibreCutoffOverlapCompact 𝔛 P i j
  let T := (complexFibreLineFrameChart 𝔛 i.val).symm.trans
    (complexFibreLineFrameChart 𝔛 j.val)
  let m := complexFibreCutoffTransportMultiplier 𝔛 P i j
  have hS := complexFibreCutoffOverlapCompact_isCompact 𝔛 P i j
  have hs := complexFibreCutoffOverlapCompact_subset_overlap 𝔛 P i j
  have hT : ContinuousOn T S := T.continuousOn.mono hs
  have hm : ContinuousOn m S :=
    complexFibreCutoffTransportMultiplier_continuousOn 𝔛 P i j
  have hg : ContinuousOn (fun x => g (T x)) S := hgc.comp_continuousOn hT
  have hJ : ContinuousOn (fun x => Complex.normSq (deriv T x)) S :=
    Complex.continuous_normSq.comp_continuousOn
      (((complexFibreLineFrameChart_transition_analyticOnNhd 𝔛 i.val j.val).deriv).continuousOn.mono hs)
  have hleft : IntegrableOn (fun x => ‖m x‖ * g (T x)) S :=
    ContinuousOn.integrableOn_compact hS (hm.norm.mul hg)
  have hright : IntegrableOn
      (fun x => (R / δ) * (Complex.normSq (deriv T x) * g (T x))) S :=
    ContinuousOn.integrableOn_compact hS (continuousOn_const.mul (hJ.mul hg))
  have hpoint : ∀ x ∈ S, ‖m x‖ * g (T x) ≤
      (R / δ) * (Complex.normSq (deriv T x) * g (T x)) := by
    intro x hx
    have hratio : R ≤ (R / δ) * Complex.normSq (deriv T x) := by
      calc
        R = (R / δ) * δ := (div_mul_cancel₀ _ hδ.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hlower x hx) (div_nonneg hR hδ.le)
    calc
      _ ≤ R * g (T x) := mul_le_mul_of_nonneg_right (hupper x hx) (hg0 _)
      _ ≤ ((R / δ) * Complex.normSq (deriv T x)) * g (T x) :=
        mul_le_mul_of_nonneg_right hratio (hg0 _)
      _ = _ := by ring
  calc
    _ ≤ ∫ x in S, (R / δ) * (Complex.normSq (deriv T x) * g (T x)) :=
      integral_mono_ae hleft hright ((ae_restrict_mem hS.isClosed.measurableSet).mono
        (fun x hx => hpoint x hx))
    _ = (R / δ) * ∫ z in T '' S, g z := by
      rw [integral_const_mul,
        ← complexFibreFrameTransition_integral_image 𝔛 i.val j.val S
          hS.isClosed.measurableSet hs g]
    _ ≤ (R / δ) * ∫ z : ℂ, g z :=
      mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hgi (Eventually.of_forall hg0)) (div_nonneg hR hδ.le)

/-- Exact normalized Gaussian column mass through the genuine overlap
Jacobian. The bound is independent of its width, time, and source point. -/
theorem exists_complexFibreCutoffOverlap_gaussian_mass_bound (i j : P.frames) :
    ∃ B ≥ 0, ∀ c > 0, ∀ t > 0, ∀ y : ℂ,
      (∫ x in complexFibreCutoffOverlapCompact 𝔛 P i j,
        ‖complexFibreCutoffTransportMultiplier 𝔛 P i j x‖ *
          chartFrozenHeatGaussian c t
            ((((complexFibreLineFrameChart 𝔛 i.val).symm.trans
              (complexFibreLineFrameChart 𝔛 j.val)) x) - y)) ≤ B := by
  obtain ⟨B, hB, hb⟩ := exists_complexFibreCutoffOverlap_transport_integral_bound 𝔛 P i j
  refine ⟨B, hB, ?_⟩
  intro c hc t ht y
  let g : ℂ → ℝ := fun z => chartFrozenHeatGaussian c t (z - y)
  have hgcont : Continuous g := by
    dsimp [g, chartFrozenHeatGaussian]
    fun_prop
  have hgzero : ∀ z, 0 ≤ g z := fun z => chartFrozenHeatGaussian_nonneg hc ht (z - y)
  have hgi : (∫ z : ℂ, g z) = 1 := by
    dsimp [g]
    rw [integral_sub_right_eq_self (chartFrozenHeatGaussian c t) y,
      integral_chartFrozenHeatGaussian hc ht]
  have hgint : Integrable g := Integrable.of_integral_ne_zero (by rw [hgi]; exact one_ne_zero)
  simpa only [hgi, mul_one] using hb g hgcont hgzero hgint

/-- The pointwise transported Gaussian prefactor comes from the actual
compact receiving multiplier. There is no extra target cutoff. -/
theorem exists_complexFibreChartKernelTransport_gaussian_bound (i j : P.frames) :
    ∃ R ≥ 0, ∀ (F : ℝ → ℂ → ℂ → ℂ) (p c t : ℝ), 0 ≤ p → 0 < c → 0 < t →
      (∀ x ∉ tsupport (complexFibrePartitionTargetCutoff 𝔛 P j),
        ∀ y, F t x y = 0) →
      (∀ x y, ‖F t x y‖ ≤ p * chartFrozenHeatGaussian c t (x - y)) →
      ∀ x y, ‖complexFibreChartKernelTransport 𝔛 P i j F t x y‖ ≤
        R * p * chartFrozenHeatGaussian c t
          ((((complexFibreLineFrameChart 𝔛 i.val).symm.trans
            (complexFibreLineFrameChart 𝔛 j.val)) x) - y) := by
  obtain ⟨R, hR, δ, hδ, hm, hJ⟩ :=
    exists_complexFibreCutoffOverlap_transport_constants 𝔛 P i j
  refine ⟨R, hR, ?_⟩
  intro F p c t hp hc ht hFs hF x y
  by_cases hx : x ∈ complexFibreCutoffOverlapCompact 𝔛 P i j
  · have ho := complexFibreCutoffOverlapCompact_subset_overlap 𝔛 P i j hx
    rw [complexFibreChartKernelTransport_apply 𝔛 P i j F t x y ho]
    change ‖complexFibreCutoffTransportMultiplier 𝔛 P i j x * F t _ y‖ ≤ _
    rw [norm_mul]
    calc
      _ ≤ R * (p * chartFrozenHeatGaussian c t
          ((((complexFibreLineFrameChart 𝔛 i.val).symm.trans
            (complexFibreLineFrameChart 𝔛 j.val)) x) - y)) :=
        mul_le_mul (hm x hx) (hF _ y) (norm_nonneg _) hR
      _ = _ := by ring
  · rw [complexFibreChartKernelTransport_target_zero 𝔛 P i j F t y
      (fun z hz => hFs z hz y) hx, norm_zero]
    exact mul_nonneg (mul_nonneg hR hp) (chartFrozenHeatGaussian_nonneg hc ht _)

end ArithCoh.Archimedean.AtlasPort