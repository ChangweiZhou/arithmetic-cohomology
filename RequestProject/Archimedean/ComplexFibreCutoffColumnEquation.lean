module

public import RequestProject.Archimedean.ComplexFibreCutoffGraphColumns
public import RequestProject.Archimedean.ComplexFibreFrozenReceivingTestPairing
public import RequestProject.Archimedean.ComplexFibreFrozenIntegratedColumnPairing
public import RequestProject.Archimedean.ChartCompactResidualL2Continuity

/-! Attach the actual compact-column FTC to arbitrary real cutoffs θ and χ.
Only the target support must lie inside the selected receiving support.
The initial term remains the literal product θχ. The derivative is the
actual original closed-graph derivative of the constructed column integral. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology InnerProductSpace

namespace ArithCoh.Archimedean

theorem chartCutoff_complex_norm_le {Ω : Opens ℂ} (χ : 𝓓(Ω, ℝ))
    (hχ : ∀ z, ‖χ z‖ ≤ 1) : ∀ z, ‖postcompComplex χ z‖ ≤ 1 := by
  intro z
  simpa only [postcompComplex_norm] using hχ z

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance cutoffColumnEquationPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (j : P.frames)
  (θ χ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ))
  (hθ : ∀ z, ‖θ z‖ ≤ 1) (hχ : ∀ z, ‖χ z‖ ≤ 1)
  (hθsupport : tsupport θ ⊆ tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P j))
  (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)

local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth L P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H
local notation "v" => LinearEquiv.symm (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H) f
local notation "m" => innerSL ℂ (complexFibreLineL2SmoothDbar C σ hSmooth L P H A v)
local notation "F" => complexFibreReceivingTestFunctional C σ hSmooth L P A H f j
local notation "Q" => chartSourceFrozenOperatorTotal (A.weight j.val) (A.smooth j.val)
  (A.positive j.val) θ χ hθ hχ
local notation "E" => chartCompactResidualSchurFamily (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val)
  (postcompComplex θ) (postcompComplex χ) (chartCutoff_complex_norm_le χ hχ)
local notation "g" => complexFibreCutoffGraphIntegral C σ hSmooth L P A H j θ χ
local notation "q" => chartSourceFrozenHeatColumn (A.weight j.val) (H.weight j.val)
  (postcompComplex θ) (postcompComplex χ)
local notation "e" => chartSourceFrozenResidualTest (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val)
  (postcompComplex θ) (postcompComplex χ)

local instance cutoffColumnEquationGraphComplex : NormedSpace ℂ G := Submodule.normedSpace _
local instance cutoffColumnEquationGraphReal : NormedSpace ℝ G := NormedSpace.restrictScalars ℝ ℂ G

include hθsupport in
theorem complexFibreCutoffHeatOperator_chartTest_pairing
    (u : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℂ)) {t : ℝ} (ht : 0 < t) :
    F (Q t (chartTestL2 u)) =
      complexFibreFrozenChartHeatTestScalar C σ hSmooth L P A H f j.val θ χ u t := by
  rw [chartSourceFrozenOperatorTotal_pos _ _ _ _ _ _ _ ht,
    chartSourceFrozenOperator_eq_integral_columns (A.weight j.val) (H.weight j.val)
      (A.smooth j.val) (A.positive j.val) (H.positive j.val) θ χ hθ hχ ht (chartTestL2 u),
    complexFibreReceivingTestFunctional_integral_columns C σ hSmooth L P A H f j
      (q t) (chartTestL2 u)
      (fun y => (complexFibreCutoffHeatColumn_support C σ hSmooth L P A H j θ χ t y).trans hθsupport)
      (chartSourceFrozen_integrable_columns (A.weight j.val) (H.weight j.val)
        (A.smooth j.val) (A.positive j.val) (H.positive j.val) θ χ ht (chartTestL2 u))]
  apply integral_congr_ae
  filter_upwards [coeFn_chartTestL2 u] with y hy
  change _ * (chartTestL2 u : ℂ → ℂ) y = _ * u y
  rw [hy]

include hθsupport in
theorem complexFibreCutoffResidualOperator_chartTest_pairing
    (u : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℂ)) {t : ℝ} (ht : 0 < t) :
    F (E t (chartTestL2 u)) =
      complexFibreFrozenChartResidualTestScalar C σ hSmooth L P A H f j.val θ χ u t := by
  have hsupport (y : ℂ) : tsupport (e t y) ⊆
      tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P j) :=
    ((chartSourceFrozenResidualTest_support _ _ (A.smooth j.val) (H.smooth j.val)
      (A.positive j.val) (H.positive j.val) _ _ ht y).trans (postcompComplex_support θ)).trans hθsupport
  rw [chartCompactResidualSchurFamily_eq _ _ _ _ _ _ _ _ _ t ht,
    chartCompactResidualOperator_eq_integral_columns _ _ _ _ _ _ _ _ _ ht (chartTestL2 u),
    complexFibreReceivingTestFunctional_integral_columns C σ hSmooth L P A H f j
      (e t) (chartTestL2 u) hsupport
      (chartCompactResidual_integrable_columns _ _ _ _ _ _ _ _ ht (chartTestL2 u))]
  apply integral_congr_ae
  filter_upwards [coeFn_chartTestL2 u] with y hy
  change _ * (chartTestL2 u : ℂ → ℂ) y = _ * u y
  rw [hy]

theorem complexFibreCutoffGraphColumn_form (t : ℝ) (y : ℂ) :
    m (D (complexFibreCutoffGraphColumn C σ hSmooth L P A H j θ χ t y)) =
      complexFibreIntegratedFormPairing C σ hSmooth L P H
        (complexFibreOpenLineDbar C σ hSmooth L ⊤ f)
        (complexFibreOpenLineDbar C σ hSmooth L ⊤
          (complexFibreGlobalChartTestSection C σ hSmooth L j.val (q t y))) := by
  rw [complexFibreCutoffGraphColumn, complexFibreGlobalChartGraphTest_derivative]
  change ⟪complexFibreSmoothFormToL2 C σ hSmooth L P H
    (complexFibreOpenLineDbar C σ hSmooth L ⊤
      (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H v)), _⟫_ℂ = _
  rw [LinearEquiv.apply_symm_apply, complexFibreSmoothFormToL2_inner]

theorem complexFibreCutoffGraphIntegral_form_chartTest
    (u : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℂ)) {t : ℝ} (ht : 0 < t) :
    m (D (g t (chartTestL2 u))) =
      complexFibreFrozenChartFormTestScalar C σ hSmooth L P A H f j.val θ χ u t := by
  have hg := integrable_complexFibreCutoffGraphColumns C σ hSmooth L P A H j θ χ ht (chartTestL2 u)
  rw [complexFibreCutoffGraphIntegral]
  change ((m).comp D) (∫ y : ℂ, (chartTestL2 u : ℂ → ℂ) y •
    complexFibreCutoffGraphColumn C σ hSmooth L P A H j θ χ t y) = _
  rw [← ((m).comp D).integral_comp_comm hg]
  apply integral_congr_ae
  filter_upwards [coeFn_chartTestL2 u] with y hy
  simp only [ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul,
    complexFibreCutoffGraphColumn_form C σ hSmooth L P A H j θ χ f, hy, mul_comm]

include hθsupport in
theorem complexFibreCutoffHeatOperator_integrated_chartTest
    (u : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℂ)) {t : ℝ} (ht : 0 < t) :
    F (Q t (chartTestL2 u)) = F (chartTestL2 (chartSourceFrozenInitialTest θ χ u)) +
      ∫ s in Ioo 0 t, F (E s (chartTestL2 u)) - m (D (g s (chartTestL2 u))) := by
  have hζ : ∀ z ∈ tsupport θ,
      (complexFibrePartitionLargerTargetCutoff C σ hSmooth L P j : ℂ → ℝ)
        =ᶠ[𝓝 z] fun _ => 1 := by
    intro z hz
    exact (complexFibrePartitionLargerTargetCutoff_eq_one_nhds C σ hSmooth L P j).filter_mono
      (nhds_le_nhdsSet (hθsupport hz))
  have hinit := (chartSourceFrozenInitialTest_support θ χ u).trans hθsupport
  rw [complexFibreCutoffHeatOperator_chartTest_pairing C σ hSmooth L P A H j θ χ hθ hχ hθsupport f u ht,
    complexFibreReceivingTestFunctional_chartTest C σ hSmooth L P A H f j _ hinit,
    complexFibreFrozenChart_integrated_column_test_equation C σ hSmooth L P A H f j.val θ χ u
      hθ hχ (complexFibrePartitionLargerTargetCutoff C σ hSmooth L P j) hζ ht,
    intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  dsimp only
  rw [complexFibreCutoffResidualOperator_chartTest_pairing C σ hSmooth L P A H j θ χ hχ hθsupport f u hs.1,
    complexFibreCutoffGraphIntegral_form_chartTest C σ hSmooth L P A H j θ χ f u hs.1]

end ArithCoh.Archimedean
