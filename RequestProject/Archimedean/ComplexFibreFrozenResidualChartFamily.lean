module

public import RequestProject.Archimedean.ComplexFibreFrozenResidualTimeIntegral
public import RequestProject.Archimedean.HeatHalfPowerTriangle

/-! The total actual residual on the finite chart array, its true projection
range, and its positive-time composition estimates. The array carries the
ordinary finite Pi norm, and no right projection identity is asserted. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

attribute [local instance 101] secondCountableTopologyEither_of_left

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenResidualChartFamilyPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "C₀" => complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
local notation "R" => complexFibreFiniteChartSynthesis C σ hSmooth L P A H
local notation "B₀" => complexFibreFrozenResidualConstant C σ hSmooth L P A H

def complexFibreFrozenResidualChartFamily (t : ℝ) :
    (P.frames → ChartL2) →L[ℂ] (P.frames → ChartL2) :=
  if ht : 0 < t then complexFibreFrozenResidualChartOperator C σ hSmooth L P A H t ht else 0

local notation "E" => complexFibreFrozenResidualChartFamily C σ hSmooth L P A H

theorem complexFibreFrozenResidualChartFamily_eq (t : ℝ) (ht : 0 < t) :
    E t = complexFibreFrozenResidualChartOperator C σ hSmooth L P A H t ht := dif_pos ht

theorem complexFibreFrozenResidualChartFamily_apply (t : ℝ) (u : P.frames → ChartL2) :
    E t u = C₀ (R (fun j => complexFibreLocalFrozenResidualFamily C σ hSmooth L P A H j t (u j))) := by
  classical
  by_cases ht : 0 < t
  · rw [complexFibreFrozenResidualChartFamily_eq C σ hSmooth L P A H t ht]
    change C₀ (complexFibreFrozenResidualFromArray C σ hSmooth L P A H t ht u) = _
    apply congrArg C₀
    rw [complexFibreFrozenResidualFromArray_apply, complexFibreFiniteChartSynthesis_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [complexFibreLocalFrozenResidualFamily_eq C σ hSmooth L P A H j t ht]
    rfl
  · simp [complexFibreFrozenResidualChartFamily, ht, complexFibreLocalFrozenResidualFamily,
      chartCompactResidualSchurFamily]

theorem complexFibreFrozenResidualChartFamily_coordinates (t : ℝ)
    (f : ComplexFibreLineL2 C σ hSmooth L P A H) :
    E t (C₀ f) = C₀ (complexFibreFrozenResidualOperatorTotal C σ hSmooth L P A H t f) := by
  by_cases ht : 0 < t
  · rw [complexFibreFrozenResidualChartFamily_eq C σ hSmooth L P A H t ht,
      complexFibreFrozenResidualOperatorTotal_eq C σ hSmooth L P A H t ht]
    exact complexFibreFrozenResidualChartOperator_coordinates C σ hSmooth L P A H t ht f
  · simp [complexFibreFrozenResidualChartFamily, complexFibreFrozenResidualOperatorTotal, ht]

theorem complexFibreFrozenResidualChartFamily_projection (t : ℝ) (u : P.frames → ChartL2) :
    complexFibreFrozenChartProjection C σ hSmooth L P A H (E t u) = E t u := by
  rw [complexFibreFrozenResidualChartFamily_apply]
  exact complexFibreFrozenChartProjection_coordinates C σ hSmooth L P A H _

theorem complexFibreFrozenResidualChartFamily_continuousAt
    (u : P.frames → ChartL2) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s => E s u) t := by
  simp_rw [complexFibreFrozenResidualChartFamily_apply]
  have he : ContinuousAt
      (fun s => fun j => complexFibreLocalFrozenResidualFamily C σ hSmooth L P A H j s (u j)) t := by
    apply continuousAt_pi.mpr
    intro j
    exact chartCompactResidualSchurFamily_continuousAt _ _ _ _ _ _ _ _ _ (u j) ht
  exact (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H).continuous.continuousAt.comp
    (f := fun s => R (fun j => complexFibreLocalFrozenResidualFamily C σ hSmooth L P A H j s (u j)))
    (x := t) ((complexFibreFiniteChartSynthesis C σ hSmooth L P A H).continuous.continuousAt.comp
      (f := fun s => fun j => complexFibreLocalFrozenResidualFamily C σ hSmooth L P A H j s (u j))
      (x := t) he)

theorem complexFibreFrozenResidualChartFamily_aestronglyMeasurable
    (u : P.frames → ChartL2) (T : ℝ) :
    AEStronglyMeasurable (fun t => E t u) (volume.restrict (Ioo 0 T)) := by
  have hc : ContinuousOn (fun t => E t u) (Ioo 0 T) := fun t ht =>
    (complexFibreFrozenResidualChartFamily_continuousAt C σ hSmooth L P A H u ht.1).continuousWithinAt
  exact hc.aestronglyMeasurable measurableSet_Ioo

theorem complexFibreFrozenResidualChartFamily_norm_le {t : ℝ} (ht : 0 < t) :
    ‖E t‖ ≤ B₀ * (1 + 1 / Real.sqrt t) := by
  rw [complexFibreFrozenResidualChartFamily_eq C σ hSmooth L P A H t ht]
  exact complexFibreFrozenResidualChartOperator_norm_le C σ hSmooth L P A H t ht

theorem complexFibreFrozenResidualChartFamily_norm_le_short_time
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖E t‖ ≤ (2 * B₀) * (Real.sqrt t)⁻¹ := by
  have hs : 1 ≤ (Real.sqrt t)⁻¹ :=
    (one_le_inv₀ (Real.sqrt_pos.mpr ht)).mpr (Real.sqrt_le_one.mpr ht1)
  have hB := (complexFibreFrozenResidualConstant_pos C σ hSmooth L P A H).le
  refine (complexFibreFrozenResidualChartFamily_norm_le C σ hSmooth L P A H ht).trans ?_
  simp only [one_div]
  nlinarith

theorem complexFibreFrozenResidualChartFamily_integrableOn
    (u : P.frames → ChartL2) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t => E t u) (Ioo 0 T) := by
  have hp : IntegrableOn (fun t : ℝ => 1 + (Real.sqrt t)⁻¹) (Ioo 0 T) :=
    (integrable_const 1).add (integrableOn_chartHeatTime_inv_sqrt hT)
  apply ((hp.const_mul B₀).mul_const ‖u‖).mono'
    (complexFibreFrozenResidualChartFamily_aestronglyMeasurable C σ hSmooth L P A H u T)
  exact ae_restrict_of_forall_mem measurableSet_Ioo (fun t ht => by
    simpa only [one_div] using ((E t).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right
        (complexFibreFrozenResidualChartFamily_norm_le C σ hSmooth L P A H ht.1) (norm_nonneg u)))

theorem complexFibreFrozenResidualChartFamily_shift_aestronglyMeasurable
    (u : ℝ → P.frames → ChartL2) (t : ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo 0 t))) :
    AEStronglyMeasurable (fun s => E (t - s) (u s)) (volume.restrict (Ioo 0 t)) :=
  positiveStrongAction_shift_aestronglyMeasurable E
    (fun w _ ht => complexFibreFrozenResidualChartFamily_continuousAt C σ hSmooth L P A H w ht)
    u t hu

theorem complexFibreFrozenResidualChartFamily_shift_integrable
    (u : ℝ → P.frames → ChartL2) {t M : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo 0 t)))
    (hM : 0 ≤ M) (hb : ∀ s ∈ Ioo 0 t, ‖u s‖ ≤ M * (Real.sqrt s)⁻¹) :
    IntegrableOn (fun s => E (t - s) (u s)) (Ioo 0 t) := by
  apply positiveStrongAction_shift_integrable E
    (fun w _ hs => complexFibreFrozenResidualChartFamily_continuousAt C σ hSmooth L P A H w hs)
    u ht hu (B := 2 * B₀) (by have := (complexFibreFrozenResidualConstant_pos C σ hSmooth L P A H).le; positivity)
    hM _ hb
  intro s hs
  exact complexFibreFrozenResidualChartFamily_norm_le_short_time C σ hSmooth L P A H hs.1
    (hs.2.le.trans ht1)

theorem complexFibreFrozenResidualChartFamily_triangle_aestronglyMeasurable
    (u : ℝ → P.frames → ChartL2) (T : ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo 0 T))) :
    AEStronglyMeasurable (fun p : ℝ × ℝ =>
      if p.2 < p.1 then E (p.1 - p.2) (u p.2) else 0)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) :=
  positiveStrongAction_triangle_aestronglyMeasurable E
    (fun w _ ht => complexFibreFrozenResidualChartFamily_continuousAt C σ hSmooth L P A H w ht)
    u _ _ hu

theorem complexFibreFrozenResidualChartFamily_triangle_integrable
    (u : ℝ → P.frames → ChartL2) {T M : ℝ} (hT1 : T ≤ 1)
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo 0 T)))
    (hM : 0 ≤ M) (hb : ∀ s ∈ Ioo 0 T, ‖u s‖ ≤ M * (Real.sqrt s)⁻¹) :
    Integrable (fun p : ℝ × ℝ =>
      if p.2 < p.1 then E (p.1 - p.2) (u p.2) else 0)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) := by
  apply positiveStrongAction_triangle_integrable E
    (fun w _ hs => complexFibreFrozenResidualChartFamily_continuousAt C σ hSmooth L P A H w hs)
    u hu (B := 2 * B₀) (by have := (complexFibreFrozenResidualConstant_pos C σ hSmooth L P A H).le; positivity)
    hM _ hb
  intro s hs
  exact complexFibreFrozenResidualChartFamily_norm_le_short_time C σ hSmooth L P A H hs.1
    (hs.2.le.trans hT1)

end ArithCoh.Archimedean
