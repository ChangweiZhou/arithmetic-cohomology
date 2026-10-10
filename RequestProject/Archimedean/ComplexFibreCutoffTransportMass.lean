module

public import RequestProject.Archimedean.ComplexFibreChartKernelTransport
public import RequestProject.Archimedean.ChartSourceFrozenHeatKernel
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Genuine column-mass transport on the actual cutoff overlap. Multiplier
and Jacobian constants are obtained from compactness of that overlap. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance cutoffTransportMassPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)

def complexFibreCutoffTransportMultiplier (i j : P.frames) (x : ℂ) : ℂ :=
  (P.weight i ((complexFibreLineFrameChart C σ hSmooth L i.val).symm x) : ℂ) *
    complexFibreLineFrameCoefficient C σ hSmooth L i.val j.val x

theorem complexFibreCutoffTransportMultiplier_continuousOn (i j : P.frames) :
    ContinuousOn (complexFibreCutoffTransportMultiplier C σ hSmooth L P i j)
      (complexFibreCutoffOverlapCompact C σ hSmooth L P i j) := by
  have hs := complexFibreCutoffOverlapCompact_subset_overlap C σ hSmooth L P i j
  exact (Complex.continuous_ofReal.comp_continuousOn
    ((P.smooth i i.val).continuousOn.mono (fun _ hx => (hs hx).1))).mul
      ((complexFibreLineFrameCoefficient_analyticOnNhd C σ hSmooth L i.val j.val).continuousOn.mono hs)

theorem exists_complexFibreCutoffOverlap_transport_constants (i j : P.frames) :
    ∃ R ≥ 0, ∃ δ > 0,
      (∀ x ∈ complexFibreCutoffOverlapCompact C σ hSmooth L P i j,
        ‖complexFibreCutoffTransportMultiplier C σ hSmooth L P i j x‖ ≤ R) ∧
      (∀ x ∈ complexFibreCutoffOverlapCompact C σ hSmooth L P i j,
        δ ≤ Complex.normSq (deriv
          ((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
            (complexFibreLineFrameChart C σ hSmooth L j.val)) x)) := by
  let S := complexFibreCutoffOverlapCompact C σ hSmooth L P i j
  let T := (complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
    (complexFibreLineFrameChart C σ hSmooth L j.val)
  have hS := complexFibreCutoffOverlapCompact_isCompact C σ hSmooth L P i j
  have hs := complexFibreCutoffOverlapCompact_subset_overlap C σ hSmooth L P i j
  obtain ⟨R, hR⟩ := hS.bddAbove_image
    (complexFibreCutoffTransportMultiplier_continuousOn C σ hSmooth L P i j).norm
  have hJ : ContinuousOn (fun x => Complex.normSq (deriv T x)) S :=
    Complex.continuous_normSq.comp_continuousOn
      (((complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth L i.val j.val).deriv).continuousOn.mono hs)
  obtain ⟨δ, hδ, hlower⟩ := hS.exists_forall_le' hJ (fun x hx =>
    Complex.normSq_pos.mpr (complexFibreFrameTransition_deriv_ne_zero C σ hSmooth L
      i.val j.val (hs hx)))
  refine ⟨max R 0, le_max_right _ _, δ, hδ, ?_, hlower⟩
  intro x hx
  exact (hR (mem_image_of_mem _ hx)).trans (le_max_left _ _)

theorem exists_complexFibreCutoffOverlap_transport_integral_bound (i j : P.frames) :
    ∃ B ≥ 0, ∀ g : ℂ → ℝ, Continuous g → (∀ z, 0 ≤ g z) → Integrable g →
      (∫ x in complexFibreCutoffOverlapCompact C σ hSmooth L P i j,
        ‖complexFibreCutoffTransportMultiplier C σ hSmooth L P i j x‖ *
          g (((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
            (complexFibreLineFrameChart C σ hSmooth L j.val)) x)) ≤ B * ∫ z : ℂ, g z := by
  obtain ⟨R, hR, δ, hδ, hupper, hlower⟩ :=
    exists_complexFibreCutoffOverlap_transport_constants C σ hSmooth L P i j
  refine ⟨R / δ, div_nonneg hR hδ.le, ?_⟩
  intro g hgc hg0 hgi
  let S := complexFibreCutoffOverlapCompact C σ hSmooth L P i j
  let T := (complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
    (complexFibreLineFrameChart C σ hSmooth L j.val)
  let m := complexFibreCutoffTransportMultiplier C σ hSmooth L P i j
  have hS := complexFibreCutoffOverlapCompact_isCompact C σ hSmooth L P i j
  have hs := complexFibreCutoffOverlapCompact_subset_overlap C σ hSmooth L P i j
  have hT : ContinuousOn T S := T.continuousOn.mono hs
  have hm : ContinuousOn m S :=
    complexFibreCutoffTransportMultiplier_continuousOn C σ hSmooth L P i j
  have hg : ContinuousOn (fun x => g (T x)) S := hgc.comp_continuousOn hT
  have hJ : ContinuousOn (fun x => Complex.normSq (deriv T x)) S :=
    Complex.continuous_normSq.comp_continuousOn
      (((complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth L i.val j.val).deriv).continuousOn.mono hs)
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
        ← complexFibreFrameTransition_integral_image C σ hSmooth L i.val j.val S
          hS.isClosed.measurableSet hs g]
    _ ≤ (R / δ) * ∫ z : ℂ, g z :=
      mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hgi (Eventually.of_forall hg0)) (div_nonneg hR hδ.le)

/-- Exact normalized Gaussian column mass through the genuine overlap
Jacobian. The bound is independent of its width, time, and source point. -/
theorem exists_complexFibreCutoffOverlap_gaussian_mass_bound (i j : P.frames) :
    ∃ B ≥ 0, ∀ c > 0, ∀ t > 0, ∀ y : ℂ,
      (∫ x in complexFibreCutoffOverlapCompact C σ hSmooth L P i j,
        ‖complexFibreCutoffTransportMultiplier C σ hSmooth L P i j x‖ *
          chartFrozenHeatGaussian c t
            ((((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
              (complexFibreLineFrameChart C σ hSmooth L j.val)) x) - y)) ≤ B := by
  obtain ⟨B, hB, hb⟩ := exists_complexFibreCutoffOverlap_transport_integral_bound C σ hSmooth L P i j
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
      (∀ x ∉ tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P j),
        ∀ y, F t x y = 0) →
      (∀ x y, ‖F t x y‖ ≤ p * chartFrozenHeatGaussian c t (x - y)) →
      ∀ x y, ‖complexFibreChartKernelTransport C σ hSmooth L P i j F t x y‖ ≤
        R * p * chartFrozenHeatGaussian c t
          ((((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
            (complexFibreLineFrameChart C σ hSmooth L j.val)) x) - y) := by
  obtain ⟨R, hR, δ, hδ, hm, hJ⟩ :=
    exists_complexFibreCutoffOverlap_transport_constants C σ hSmooth L P i j
  refine ⟨R, hR, ?_⟩
  intro F p c t hp hc ht hFs hF x y
  by_cases hx : x ∈ complexFibreCutoffOverlapCompact C σ hSmooth L P i j
  · have ho := complexFibreCutoffOverlapCompact_subset_overlap C σ hSmooth L P i j hx
    rw [complexFibreChartKernelTransport_apply C σ hSmooth L P i j F t x y ho]
    change ‖complexFibreCutoffTransportMultiplier C σ hSmooth L P i j x * F t _ y‖ ≤ _
    rw [norm_mul]
    calc
      _ ≤ R * (p * chartFrozenHeatGaussian c t
          ((((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
            (complexFibreLineFrameChart C σ hSmooth L j.val)) x) - y)) :=
        mul_le_mul (hm x hx) (hF _ y) (norm_nonneg _) hR
      _ = _ := by ring
  · rw [complexFibreChartKernelTransport_target_zero C σ hSmooth L P i j F t y
      (fun z hz => hFs z hz y) hx, norm_zero]
    exact mul_nonneg (mul_nonneg hR hp) (chartFrozenHeatGaussian_nonneg hc ht _)

end ArithCoh.Archimedean
