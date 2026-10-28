module

public import RequestProject.Archimedean.ComplexFibreCutoffTransportMass
public import RequestProject.Archimedean.ChartHeatGaussianKernelEnvelope
public import RequestProject.Archimedean.ComplexFibreChartKernelTransportEnvelope

/-! Genuine row, column, and supremum envelopes after the original chart
transport. The column bound uses the proved overlap Jacobian mass, and the
row bound uses exact planar Gaussian integration. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.UHG

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance transportedEnvelopePointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)

/-- The transport envelope constant depends only on the Gaussian rate `c` (and the geometry),
not on the transported kernel. -/
theorem exists_complexFibreChartKernelTransport_envelope_uniform (i j : P.frames)
    {c : ℝ} (hc : 0 < c) : ∃ D > 0, ∀ (F : ℝ → ℂ → ℂ → ℂ) (p : ℝ → ℝ) (T₀ : ℝ)
    (hp : ∀ t, 0 < t → t ≤ T₀ → 0 ≤ p t)
    (hFs : ∀ t x, x ∉ tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P j) →
      ∀ y, F t x y = 0)
    (hF : ∀ t, 0 < t → t ≤ T₀ → ∀ x y,
      ‖F t x y‖ ≤ p t * chartFrozenHeatGaussian c t (x - y))
    (hm : Measurable (fun q : ℝ × ℂ × ℂ =>
      complexFibreChartKernelTransport C σ hSmooth L P i j F q.1 q.2.1 q.2.2)),
    MeasureHeatKernelEnvelope (volume : Measure ℂ)
      (complexFibreChartKernelTransport C σ hSmooth L P i j F) (fun t => D * p t) T₀ := by
  obtain ⟨R, hR, hpoint⟩ := exists_complexFibreChartKernelTransport_gaussian_bound C σ hSmooth L P i j
  obtain ⟨B, hB, hmass⟩ := exists_complexFibreCutoffOverlap_gaussian_mass_bound C σ hSmooth L P i j
  let D : ℝ := 1 + R + B + R * c / Real.pi
  have hRc : 0 ≤ R * c / Real.pi := by positivity
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, fun F p T₀ hp hFs hF hm => ?_⟩
  let S := complexFibreCutoffOverlapCompact C σ hSmooth L P i j
  let T := (complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
    (complexFibreLineFrameChart C σ hSmooth L j.val)
  let m := complexFibreCutoffTransportMultiplier C σ hSmooth L P i j
  let K₀ := complexFibreChartKernelTransport C σ hSmooth L P i j F
  have hS : IsCompact S := complexFibreCutoffOverlapCompact_isCompact C σ hSmooth L P i j
  have hs : S ⊆ T.source := complexFibreCutoffOverlapCompact_subset_overlap C σ hSmooth L P i j
  have hRD : R ≤ D := by dsimp [D]; linarith
  have hBD : B ≤ D := by dsimp [D]; linarith
  have hRcD : R * c / Real.pi ≤ D := by dsimp [D]; linarith
  have hkpoint (t : ℝ) (ht : 0 < t) (htT : t ≤ T₀) (x y : ℂ) :
      ‖K₀ t x y‖ ≤ R * p t * chartFrozenHeatGaussian c t (T x - y) :=
    hpoint F (p t) c t (hp t ht htT) hc ht
      (fun z hz y => hFs t z hz y) (hF t ht htT) x y
  have hrow (t : ℝ) (ht : 0 < t) (htT : t ≤ T₀) (x : ℂ) :
      Integrable (K₀ t x) ∧ (∫ y : ℂ, ‖K₀ t x y‖) ≤ D * p t := by
    have hkm : Measurable (K₀ t x) :=
      hm.comp (show Measurable (fun y : ℂ => (t, x, y)) from by fun_prop)
    let b : ℝ := R * p t * c / Real.pi
    have hg (y : ℂ) : ‖K₀ t x y‖ ≤ b / t * Real.exp (-(c / t) * ‖y - T x‖ ^ 2) := by
      have h := hkpoint t ht htT x y
      unfold chartFrozenHeatGaussian at h
      rw [norm_sub_rev (T x) y] at h
      convert h using 1
      dsimp [b, chartFrozenHeatGaussian]
      field_simp [ht.ne', Real.pi_ne_zero] <;> ring
    obtain ⟨hi, hb⟩ := integrable_norm_chartHeatGaussianBounded hc ht (T x) hkm hg
    have he : (Real.pi / c) * b = R * p t := by
      dsimp [b]
      field_simp [hc.ne', Real.pi_ne_zero] <;> ring
    exact ⟨hi, (hb.trans_eq he).trans (mul_le_mul_of_nonneg_right hRD (hp t ht htT))⟩
  have hcol (t : ℝ) (ht : 0 < t) (htT : t ≤ T₀) (y : ℂ) :
      Integrable (fun x => K₀ t x y) ∧ (∫ x : ℂ, ‖K₀ t x y‖) ≤ D * p t := by
    have hkm : Measurable (fun x => K₀ t x y) :=
      hm.comp (show Measurable (fun x : ℂ => (t, x, y)) from by fun_prop)
    let g : ℂ → ℝ := fun x => p t * (‖m x‖ * chartFrozenHeatGaussian c t (T x - y))
    have hGc : Continuous (fun z => chartFrozenHeatGaussian c t (z - y)) := by
      unfold chartFrozenHeatGaussian
      fun_prop
    have hgc : ContinuousOn g S :=
      continuousOn_const.mul
        ((complexFibreCutoffTransportMultiplier_continuousOn C σ hSmooth L P i j).norm.mul
          (hGc.comp_continuousOn (T.continuousOn.mono hs)))
    have hgintS : IntegrableOn g S := ContinuousOn.integrableOn_compact hS hgc
    have hgint : Integrable (S.indicator g) :=
      (integrable_indicator_iff hS.isClosed.measurableSet).2 hgintS
    have hdom (x : ℂ) : ‖K₀ t x y‖ ≤ S.indicator g x := by
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx]
        change ‖complexFibreChartKernelTransport C σ hSmooth L P i j F t x y‖ ≤ _
        rw [complexFibreChartKernelTransport_apply C σ hSmooth L P i j F t x y (hs hx)]
        change ‖m x * F t (T x) y‖ ≤ p t * (‖m x‖ * chartFrozenHeatGaussian c t (T x - y))
        rw [norm_mul]
        calc
          _ ≤ ‖m x‖ * (p t * chartFrozenHeatGaussian c t (T x - y)) :=
            mul_le_mul_of_nonneg_left (hF t ht htT (T x) y) (norm_nonneg _)
          _ = _ := by ring
      · rw [Set.indicator_of_notMem hx]
        change ‖complexFibreChartKernelTransport C σ hSmooth L P i j F t x y‖ ≤ 0
        rw [complexFibreChartKernelTransport_target_zero C σ hSmooth L P i j F t y
          (fun z hz => hFs t z hz y) hx, norm_zero]
    have hi : Integrable (fun x => K₀ t x y) :=
      hgint.mono' hkm.aestronglyMeasurable (Eventually.of_forall hdom)
    refine ⟨hi, ?_⟩
    calc
      _ ≤ ∫ x : ℂ, S.indicator g x := integral_mono hi.norm hgint hdom
      _ = ∫ x in S, g x := integral_indicator hS.isClosed.measurableSet
      _ = p t * ∫ x in S, ‖m x‖ * chartFrozenHeatGaussian c t (T x - y) := integral_const_mul _ _
      _ ≤ p t * B := mul_le_mul_of_nonneg_left (hmass c hc t ht y) (hp t ht htT)
      _ ≤ D * p t := by
        simpa only [mul_comm] using mul_le_mul_of_nonneg_right hBD (hp t ht htT)
  refine
    { measurable := hm
      nonneg := fun t ht htT => mul_nonneg hD.le (hp t ht htT)
      row_integrable := fun t ht htT x => (hrow t ht htT x).1
      column_integrable := fun t ht htT y => (hcol t ht htT y).1
      row_mass := fun t ht htT x => (hrow t ht htT x).2
      column_mass := fun t ht htT y => (hcol t ht htT y).2
      sup_bound := ?_ }
  intro t ht htT x y
  have he : Real.exp (-(c / t) * ‖T x - y‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (div_nonneg hc.le ht.le)) (sq_nonneg _))
  calc
    _ ≤ R * p t * chartFrozenHeatGaussian c t (T x - y) := hkpoint t ht htT x y
    _ = (R * c / Real.pi) * p t / t * Real.exp (-(c / t) * ‖T x - y‖ ^ 2) := by
      unfold chartFrozenHeatGaussian
      field_simp [ht.ne', Real.pi_ne_zero] <;> ring
    _ ≤ (R * c / Real.pi) * p t / t * 1 :=
      mul_le_mul_of_nonneg_left he (div_nonneg (mul_nonneg hRc (hp t ht htT)) ht.le)
    _ ≤ D * p t / t := by
      rw [mul_one]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hRcD (hp t ht htT)) ht.le

end ArithCoh.Archimedean.UHG
