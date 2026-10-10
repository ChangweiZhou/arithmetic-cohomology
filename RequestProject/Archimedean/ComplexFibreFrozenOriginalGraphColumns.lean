module

public import RequestProject.Archimedean.ComplexFibreGlobalChartGraphConvergence
public import RequestProject.Archimedean.ComplexFibreGlobalChartDbarIntegralBound
public import RequestProject.Archimedean.ComplexFibreIntegratedGraphIntegral
public import RequestProject.Archimedean.ComplexFibreFrozenReceivingColumns
public import RequestProject.Archimedean.ChartSourceFrozenDbarSchurColumns

/-! Actual frozen columns in the original closed Dolbeault graph.
The receiving input identity is proved from the larger-cutoff lift. Compact
column continuity gives Bochner integrability, while the original form/plane
dbar relation preserves cancellation and the integrable half-power estimate.
No original heat identification is used. Fresh Lean validation is required. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean

private theorem integrable_planeL2_smul_compact_continuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : ℂ → E) (T : Set ℂ) (hT : IsCompact T) (hF : Continuous F)
    (hzero : ∀ y, y ∉ T → F y = 0) (u : ChartL2) :
    Integrable (fun y : ℂ => u y • F y) := by
  obtain ⟨b, hb⟩ := hT.exists_bound_of_continuousOn hF.continuousOn
  let B := max 0 b
  have hi : Integrable (fun y => B * T.indicator (fun z => ‖u z‖) y) :=
    (integrable_compactIndicator_planeL2_norm T hT u).const_mul B
  apply hi.mono' ((Lp.aestronglyMeasurable u).smul hF.aestronglyMeasurable)
  exact Eventually.of_forall fun y => by
    by_cases hy : y ∈ T
    · rw [Set.indicator_of_mem hy, norm_smul]
      exact (mul_le_mul_of_nonneg_left ((hb y hy).trans (le_max_right _ _))
        (norm_nonneg _)).trans_eq (mul_comm _ _)
    · simp only [Set.indicator_of_notMem hy, hzero y hy, smul_zero, norm_zero, mul_zero, le_refl]

private theorem continuous_actual_source_frozen_columns {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω)
    (hApos : ∀ y ∈ Ω, 0 < A y) (hHpos : ∀ y ∈ Ω, 0 < H y)
    (ψ χ : 𝓓(Ω, ℝ)) {t : ℝ} (ht : 0 < t) :
    Continuous (fun y : ℂ => chartTestL2
      (chartSourceFrozenHeatColumn A H (postcompComplex ψ) (postcompComplex χ) t y)) := by
  let K : ℂ → ℂ → ℂ := fun x y => (chartSourceFrozenHeatKernel A ψ χ t x y : ℂ)
  have hc := continuous_chartSourceFrozenHeatKernel_slice A hA ψ χ ht
  have htarget (x y : ℂ) (hx : x ∉ tsupport ψ) : K x y = 0 := by
    simp only [K, chartSourceFrozenHeatKernel_target_zero A ψ χ t hx y, Complex.ofReal_zero]
  have hsource (x y : ℂ) (hy : y ∉ tsupport χ) : K x y = 0 := by
    simp only [K, chartSourceFrozenHeatKernel_source_zero A ψ χ t x hy, Complex.ofReal_zero]
  obtain ⟨B, hB, hb⟩ := exists_bound_compact_kernel K (tsupport ψ) (tsupport χ)
    ψ.hasCompactSupport χ.hasCompactSupport hc htarget hsource
  exact continuous_planeL2_compact_columns K _ (tsupport ψ) ψ.hasCompactSupport
    (chartSourceFrozenHeatColumn_L2_ae A H hApos hHpos ψ χ t) htarget hc hB hb

private theorem exists_source_frozen_plane_dbar_integral_bound {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (θ χ : 𝓓(Ω, ℂ)) (hχ : ∀ z, ‖χ z‖ ≤ 1) :
    ∃ b > 0, ∀ t > 0, ∀ u : ChartL2,
      ‖∫ y : ℂ, u y • chartTestL2 (chartDbar Ω (chartSourceFrozenHeatColumn A H θ χ t y))‖ ≤
        b * (1 + 1 / Real.sqrt t) * ‖u‖ := by
  refine ⟨chartSourceFrozenDbarSchurConstant A H hA hH hApos hHpos θ χ hχ,
    chartSourceFrozenDbarSchurConstant_pos A H hA hH hApos hHpos θ χ hχ, ?_⟩
  exact fun t ht u => chartSourceFrozenDbar_integral_columns_norm_le
    A H hA hH hApos hHpos θ χ hχ ht u

private theorem derivative_integral_bound_of_smul_relation
    {E G Y V Z : Type*} [AddCommMonoid E] [Module ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [MeasurableSpace Z] (μ : Measure Z)
    (F : E →ₗ[ℂ] G) (D : G →L[ℂ] Y) (p : E →ₗ[ℂ] V)
    (q : Z → E) (w : Z → ℂ) (B : ℝ)
    (hg : Integrable (fun z => w z • F (q z)) μ)
    (hr : ‖∫ z, D (F (w z • q z)) ∂μ‖ ≤ B * ‖∫ z, p (w z • q z) ∂μ‖) :
    ‖D (∫ z, w z • F (q z) ∂μ)‖ ≤ B * ‖∫ z, w z • p (q z) ∂μ‖ := by
  rw [← D.integral_comp_comm hg]
  simpa only [map_smul] using hr

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenOriginalGraphColumnsPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "X" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "Y" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth L P A H
local notation "J" => complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H

local instance frozenOriginalGraphColumnsComplex : NormedSpace ℂ G := Submodule.normedSpace _
local instance frozenOriginalGraphColumnsReal : NormedSpace ℝ G := NormedSpace.restrictScalars ℝ ℂ G
local instance frozenOriginalGraphInputReal : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
local instance frozenOriginalGraphDerivativeReal : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ ℂ Y

def complexFibreFrozenOriginalGraphColumn (j : P.frames) (t : ℝ) (y : ℂ) : G :=
  complexFibreGlobalChartGraphTest C σ hSmooth L P A H j.val
    (complexFibreFrozenHeatTestColumn C σ hSmooth L P A H j t y)

theorem complexFibreFrozenOriginalGraphColumn_input (j : P.frames) (t : ℝ) (y : ℂ) :
    J (complexFibreFrozenOriginalGraphColumn C σ hSmooth L P A H j t y) =
      complexFibreFrozenResidualReceivingMap C σ hSmooth L P A H j
        (chartTestL2 (complexFibreFrozenHeatTestColumn C σ hSmooth L P A H j t y)) := by
  rw [complexFibreFrozenOriginalGraphColumn, complexFibreGlobalChartGraphTest_input]
  exact (complexFibreGlobalChartL2Lift_largerCutoff C σ hSmooth L P A H j _
    (complexFibreFrozenHeatTestColumn_support C σ hSmooth L P A H j t y)).symm

theorem complexFibreFrozenOriginalGraphColumn_source_zero (j : P.frames) (t : ℝ) (y : ℂ)
    (hy : y ∉ tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P j)) :
    complexFibreFrozenOriginalGraphColumn C σ hSmooth L P A H j t y = 0 := by
  simp only [complexFibreFrozenOriginalGraphColumn, complexFibreFrozenHeatTestColumn,
    chartSourceFrozenHeatColumn, postcompComplex_apply, image_eq_zero_of_notMem_tsupport hy,
    Complex.ofReal_zero, zero_mul, zero_smul, map_zero]

theorem continuous_complexFibreFrozenOriginalGraphColumn (j : P.frames) {t : ℝ} (ht : 0 < t) :
    Continuous (complexFibreFrozenOriginalGraphColumn C σ hSmooth L P A H j t) := by
  let ψ := complexFibrePartitionTargetCutoff C σ hSmooth L P j
  have hcoef := continuous_actual_source_frozen_columns (A.weight j.val) (H.weight j.val)
    (A.smooth j.val) (A.positive j.val) (H.positive j.val) (chartRealCutoffSquare ψ) ψ ht
  have hd := continuous_chartSourceFrozenDbarColumns (A.weight j.val) (H.weight j.val)
    (A.smooth j.val) (A.positive j.val) (H.positive j.val)
    (postcompComplex (chartRealCutoffSquare ψ)) (postcompComplex ψ) ht
  apply continuous_iff_continuousAt.mpr
  intro y
  exact tendsto_complexFibreGlobalChartGraphTest_of_planeL2 C σ hSmooth L P A H j.val
    ψ.hasCompactSupport ψ.tsupport_subset
    (complexFibreFrozenHeatTestColumn C σ hSmooth L P A H j t)
    (complexFibreFrozenHeatTestColumn C σ hSmooth L P A H j t y)
    (complexFibreFrozenHeatTestColumn_support C σ hSmooth L P A H j t)
    (complexFibreFrozenHeatTestColumn_support C σ hSmooth L P A H j t y)
    hcoef.continuousAt hd.continuousAt

theorem integrable_complexFibreFrozenOriginalGraphColumns (j : P.frames) {t : ℝ}
    (ht : 0 < t) (u : ChartL2) :
    Integrable (fun y : ℂ => u y • complexFibreFrozenOriginalGraphColumn C σ hSmooth L P A H j t y) :=
  integrable_planeL2_smul_compact_continuous
    (complexFibreFrozenOriginalGraphColumn C σ hSmooth L P A H j t)
    (tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P j))
    (complexFibrePartitionTargetCutoff C σ hSmooth L P j).hasCompactSupport
    (continuous_complexFibreFrozenOriginalGraphColumn C σ hSmooth L P A H j ht)
    (complexFibreFrozenOriginalGraphColumn_source_zero C σ hSmooth L P A H j t) u

def complexFibreLocalFrozenOriginalGraphIntegral (j : P.frames) (t : ℝ) (u : ChartL2) : G :=
  ∫ y : ℂ, u y • complexFibreFrozenOriginalGraphColumn C σ hSmooth L P A H j t y

theorem complexFibreLocalFrozenOriginalGraphIntegral_input (j : P.frames) {t : ℝ}
    (ht : 0 < t) (u : ChartL2) :
    J (complexFibreLocalFrozenOriginalGraphIntegral C σ hSmooth L P A H j t u) =
      complexFibreFrozenResidualReceivingMap C σ hSmooth L P A H j
        (complexFibreLocalFrozenHeatOperator C σ hSmooth L P A j t u) := by
  have hg := integrable_complexFibreFrozenOriginalGraphColumns C σ hSmooth L P A H j ht u
  have hc := complexFibreFrozenHeatColumn_integrable C σ hSmooth L P A H j ht u
  rw [complexFibreLocalFrozenOriginalGraphIntegral,
    complexFibreIntegratedGraph_integral_input C σ hSmooth L P A H volume _ hg,
    complexFibreLocalFrozenHeatOperator_eq_integral_columns C σ hSmooth L P A H j ht u,
    ← (complexFibreFrozenResidualReceivingMap C σ hSmooth L P A H j).integral_comp_comm hc]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    simp only [map_smul, complexFibreFrozenOriginalGraphColumn_input]

private theorem exists_complexFibreLocalFrozenOriginalGraphIntegral_plane_bound (j : P.frames) :
    ∃ B > 0, ∀ t > 0, ∀ u : ChartL2,
      ‖D (complexFibreLocalFrozenOriginalGraphIntegral C σ hSmooth L P A H j t u)‖ ≤
        B * ‖∫ y : ℂ, u y • chartTestL2
          (chartDbar (complexFibreLineFrameTarget C σ hSmooth L j.val)
            (complexFibreFrozenHeatTestColumn C σ hSmooth L P A H j t y))‖ := by
  let ψ := complexFibrePartitionTargetCutoff C σ hSmooth L P j
  let θ := postcompComplex (chartRealCutoffSquare ψ)
  let χ := postcompComplex ψ
  obtain ⟨B, hB, hbound⟩ := exists_complexFibreGlobalChartDbar_integral_bound
    C σ hSmooth L P A H j.val ψ.hasCompactSupport ψ.tsupport_subset
  refine ⟨B, hB, ?_⟩
  intro t ht u
  let q : ℂ → 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℂ) :=
    complexFibreFrozenHeatTestColumn C σ hSmooth L P A H j t
  let v : ℂ → 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℂ) := fun y => u y • q y
  have hv (y : ℂ) : tsupport (v y) ⊆ tsupport ψ := by
    change tsupport (fun z : ℂ => u y • q y z) ⊆ tsupport ψ
    exact (tsupport_smul_subset_right (fun _ : ℂ => u y) (q y : ℂ → ℂ)).trans
      (complexFibreFrozenHeatTestColumn_support C σ hSmooth L P A H j t y)
  have hg := integrable_complexFibreFrozenOriginalGraphColumns C σ hSmooth L P A H j ht u
  have hD := (D).integrable_comp hg
  have hd := chartSourceFrozenDbar_integrable_columns (A.weight j.val) (H.weight j.val)
    (A.smooth j.val) (A.positive j.val) (H.positive j.val) θ χ ht u
  have hDv : Integrable (fun y => D (complexFibreGlobalChartGraphTest C σ hSmooth L P A H j.val (v y))) := by
    simpa only [v, q, complexFibreFrozenOriginalGraphColumn, map_smul] using hD
  have hdv : Integrable (fun y => chartTestL2
      (chartDbar (complexFibreLineFrameTarget C σ hSmooth L j.val) (v y))) := by
    simpa only [v, q, map_smul, chartTestL2_smul] using hd
  have hrelation := hbound volume v hv hDv hdv
  exact derivative_integral_bound_of_smul_relation volume
    (complexFibreGlobalChartGraphTest C σ hSmooth L P A H j.val) D
    ((chartTestL2Linear (complexFibreLineFrameTarget C σ hSmooth L j.val)).comp
      (chartDbar (complexFibreLineFrameTarget C σ hSmooth L j.val)).toLinearMap)
    q u B hg hrelation

theorem exists_complexFibreLocalFrozenOriginalGraphIntegral_derivative_bound (j : P.frames) :
    ∃ B > 0, ∀ t > 0, ∀ u : ChartL2,
      ‖D (complexFibreLocalFrozenOriginalGraphIntegral C σ hSmooth L P A H j t u)‖ ≤
        B * (1 + 1 / Real.sqrt t) * ‖u‖ := by
  obtain ⟨B, hB, hrelation⟩ := exists_complexFibreLocalFrozenOriginalGraphIntegral_plane_bound
    C σ hSmooth L P A H j
  obtain ⟨b, hb, hplane⟩ := exists_source_frozen_plane_dbar_integral_bound
    (A.weight j.val) (H.weight j.val) (A.smooth j.val) (H.smooth j.val)
    (A.positive j.val) (H.positive j.val)
    (postcompComplex (chartRealCutoffSquare (complexFibrePartitionTargetCutoff C σ hSmooth L P j)))
    (postcompComplex (complexFibrePartitionTargetCutoff C σ hSmooth L P j))
    (complexFibreFrozenResidualSourceCutoff_norm_le C σ hSmooth L P j)
  refine ⟨B * b, mul_pos hB hb, ?_⟩
  intro t ht u
  calc
    _ ≤ B * ‖∫ y : ℂ, u y • chartTestL2
        (chartDbar (complexFibreLineFrameTarget C σ hSmooth L j.val)
          (complexFibreFrozenHeatTestColumn C σ hSmooth L P A H j t y))‖ := hrelation t ht u
    _ ≤ B * ((b * (1 + 1 / Real.sqrt t)) * ‖u‖) :=
      mul_le_mul_of_nonneg_left (hplane t ht u) hB.le
    _ = _ := by ring

end ArithCoh.Archimedean
