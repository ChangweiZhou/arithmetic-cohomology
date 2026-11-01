module

public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualSeriesContinuity
public import RequestProject.Archimedean.ChartCompactSchurContinuity
public import RequestProject.Archimedean.ChartHeatTimeConvolution
public import RequestProject.Archimedean.ComplexFibreFrozenResidualResolventContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent

/-! Fresh current-closure adaptation requiring Lean validation.
Strong continuity and time integrability of the actual finite Schur
realization of the residual series. Continuity at the upper endpoint is
relative to its constructed interval. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.UHG

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenResolventContinuityPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

attribute [local instance 101] secondCountableTopologyEither_of_left

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (ED : FrozenEnvelopeData C σ hSmooth L P A H)

local instance frozenResolventContinuityIndexMeasurable : MeasurableSpace P.frames := ⊤
local instance frozenResolventContinuityIndexTopology : TopologicalSpace P.frames := ⊥
local instance frozenResolventContinuityIndexDiscrete : DiscreteTopology P.frames := ⟨rfl⟩

local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "Φ" => complexFibreFrozenResidualResolvent C σ hSmooth L P A H ED
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H ED
local notation "b" => ED.b
local notation "Spt" => complexFibreFrozenResidualPlaneSupport C σ hSmooth L P

theorem complexFibreFrozenResidualResolvent_continuousOn_interval
    (u : P.frames → ChartL2) {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (fun t => Φ t u) (Icc δ τ) := by
  classical
  let S (t : Icc δ τ) : L2SchurKernel μ μ :=
    complexFibreFrozenResidualResolventSchur C σ hSmooth L P A H ED t
      (hδ.trans_le t.property.1)
      (t.property.2.trans (complexFibreFrozenResidualResolventTime_le_one C σ hSmooth L P A H ED))
      ((complexFibreFrozenResidualResolventTime_small C σ hSmooth L P A H ED t t.property.2).trans_lt
        (by norm_num))
  have he (i j : P.frames) : Continuous
      (fun t : Icc δ τ => (finiteChartSchurKernelEntry P.frames (S t) i j).operator (u j)) := by
    apply continuous_chartCompactSchur_apply
      (fun t : Icc δ τ => finiteChartSchurKernelEntry P.frames (S t) i j)
      (U := Spt) (V := Spt)
    · change Continuous (fun p : (Icc δ τ) × ℂ × ℂ =>
        complexFibreFrozenResidualSeries C σ hSmooth L P A H p.1 (i, p.2.1) (j, p.2.2))
      exact (complexFibreFrozenResidualSeries_stripContinuous C σ hSmooth L P A H ED δ hδ).comp_continuous
        (show Continuous (fun p : (Icc δ τ) × ℂ × ℂ =>
          ((p.1 : ℝ), (i, p.2.1), (j, p.2.2))) from by fun_prop)
        (fun p => p.1.property)
    · exact complexFibreFrozenResidualPlaneSupport_isCompact C σ hSmooth L P
    · exact complexFibreFrozenResidualPlaneSupport_isCompact C σ hSmooth L P
    · exact fun t y hy x => complexFibreFrozenResidualSeries_source_zero C σ hSmooth L P A H i j t hy x
    · exact fun t x hx y => complexFibreFrozenResidualSeries_target_zero C σ hSmooth L P A H i j t hx y
  have hc : Continuous (fun t : Icc δ τ => finiteChartSchurOperator P.frames (S t) u) := by
    apply continuous_pi
    intro i
    simp only [finiteChartSchurOperator, finiteChartSchurMatrix_apply]
    exact continuous_finset_sum _ (fun j _ => he i j)
  apply continuousOn_iff_continuous_restrict.mpr
  convert hc using 1
  funext t
  have ht : 0 < (t : ℝ) := hδ.trans_le t.property.1
  have ht1 := t.property.2.trans (complexFibreFrozenResidualResolventTime_le_one C σ hSmooth L P A H ED)
  have hq := (complexFibreFrozenResidualResolventTime_small C σ hSmooth L P A H ED t t.property.2).trans_lt
    (by norm_num : (1 : ℝ) / 2 < 1)
  have hcond : 0 < (t : ℝ) ∧ (t : ℝ) ≤ 1 ∧ 2 * Real.pi * b * Real.sqrt (t : ℝ) < 1 :=
    ⟨ht, ht1, hq⟩
  change Φ (t : ℝ) u = finiteChartSchurOperator P.frames (S t) u
  simp only [complexFibreFrozenResidualResolvent, dif_pos hcond, S]

theorem complexFibreFrozenResidualResolvent_continuousOn (u : P.frames → ChartL2) :
    ContinuousOn (fun t => Φ t u) (Ioc 0 τ) := by
  intro t ht
  have hc := complexFibreFrozenResidualResolvent_continuousOn_interval C σ hSmooth L P A H ED u
    (half_pos ht.1) t ⟨(half_lt_self ht.1).le, ht.2⟩
  apply hc.mono_of_mem_nhdsWithin
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (half_lt_self ht.1)),
    self_mem_nhdsWithin] with s hs hsτ
  exact ⟨hs.le, hsτ.2⟩

theorem complexFibreFrozenResidualResolvent_aestronglyMeasurable
    (u : P.frames → ChartL2) (T : ℝ) (hT : T ≤ τ) :
    AEStronglyMeasurable (fun t => Φ t u) (volume.restrict (Ioo 0 T)) :=
  ((complexFibreFrozenResidualResolvent_continuousOn C σ hSmooth L P A H ED u).mono
    (fun t ht => ⟨ht.1, ht.2.le.trans hT⟩)).aestronglyMeasurable measurableSet_Ioo

theorem complexFibreFrozenResidualResolvent_apply_norm_le
    (u : P.frames → ChartL2) {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) :
    ‖Φ t u‖ ≤ (((Fintype.card P.frames : ℝ) * (2 * b)) * ‖u‖) * (Real.sqrt t)⁻¹ := by
  have hn := (Φ t).le_opNorm u
  have hb := complexFibreFrozenResidualResolvent_norm_le C σ hSmooth L P A H ED t ht
    (htτ.trans (complexFibreFrozenResidualResolventTime_le_one C σ hSmooth L P A H ED))
    (complexFibreFrozenResidualResolventTime_small C σ hSmooth L P A H ED t htτ)
  convert hn.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg u)) using 1 <;> ring

theorem complexFibreFrozenResidualResolvent_integrableOn
    (u : P.frames → ChartL2) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ τ) :
    IntegrableOn (fun t => Φ t u) (Ioo 0 T) := by
  apply ((integrableOn_chartHeatTime_inv_sqrt hTpos).const_mul
    (((Fintype.card P.frames : ℝ) * (2 * b)) * ‖u‖)).mono'
    (complexFibreFrozenResidualResolvent_aestronglyMeasurable C σ hSmooth L P A H ED u T hT)
  exact ae_restrict_of_forall_mem measurableSet_Ioo (fun t ht =>
    complexFibreFrozenResidualResolvent_apply_norm_le C σ hSmooth L P A H ED u ht.1 (ht.2.le.trans hT))

end ArithCoh.Archimedean.UHG