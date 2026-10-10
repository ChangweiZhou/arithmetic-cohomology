module

public import RequestProject.Archimedean.ComplexFibreCutoffColumnEquation
public import RequestProject.Archimedean.ComplexFibreIntegratedGraphMeasurability
public import RequestProject.Archimedean.ChartL2CutoffMultiplier
public import RequestProject.Archimedean.ChartSourceFrozenL2Continuity
public import RequestProject.Archimedean.HeatStrongOperatorIntegral

/-! The received arbitrary-cutoff equation for every plane L2 input.
A compact auxiliary source cutoff equals one on supp χ, independently of
the receiving support condition on θ. The actual graph derivative and
residual half-power bounds make the time integral a bounded functional;
density then extends the proved compact-column equation, retaining θχ. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology InnerProductSpace

namespace ArithCoh.Archimedean

private theorem cutoff_integral_localized_plane_test_eq
    {Ω : Opens ℂ} (χ ρ : 𝓓(Ω, ℝ)) (hρ : ∀ y ∈ tsupport χ, ρ y = 1)
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    (c : ℂ → Z) (hc : ∀ y ∉ tsupport χ, c y = 0)
    (u : 𝓓((⊤ : Opens ℂ), ℂ)) :
    (∫ y : ℂ, (chartTestL2 (chartReceivingCutoffTestLinear ρ u) : ℂ → ℂ) y • c y) =
      ∫ y : ℂ, (chartTestL2 u : ℂ → ℂ) y • c y := by
  apply integral_congr_ae
  filter_upwards [coeFn_chartTestL2 (chartReceivingCutoffTestLinear ρ u), coeFn_chartTestL2 u]
    with y hcut hu
  rw [hcut, hu, chartReceivingCutoffTestLinear_apply]
  by_cases hy : y ∈ tsupport χ
  · rw [hρ y hy, Complex.ofReal_one, one_mul]
  · rw [hc y hy]
    simp only [smul_zero]

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance cutoffIntegratedEquationPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (j : P.frames)
  (θ χ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ))
  (hθ : ∀ z, ‖θ z‖ ≤ 1) (hχ : ∀ z, ‖χ z‖ ≤ 1)
  (hθsupport : tsupport θ ⊆ tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P j))

local notation "Ω" => complexFibreLineFrameTarget C σ hSmooth L j.val
local notation "X" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "Y" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth L P A H
local notation "J" => complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H
local notation "R" => complexFibreFrozenResidualReceivingMap C σ hSmooth L P A H j
local notation "Q" => chartSourceFrozenOperatorTotal (A.weight j.val) (A.smooth j.val)
  (A.positive j.val) θ χ hθ hχ
local notation "E" => chartCompactResidualSchurFamily (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val)
  (postcompComplex θ) (postcompComplex χ) (chartCutoff_complex_norm_le χ hχ)
local notation "M" => chartCutoffL2Multiplier θ χ hθ hχ
local notation "g" => complexFibreCutoffGraphIntegral C σ hSmooth L P A H j θ χ
local notation "e" => chartSourceFrozenResidualTest (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val)
  (postcompComplex θ) (postcompComplex χ)
local notation "ρ" => chartCompactTargetCutoff Ω (tsupport χ) χ.hasCompactSupport χ.tsupport_subset

local instance cutoffIntegratedGraphComplex : NormedSpace ℂ G := Submodule.normedSpace _
local instance cutoffIntegratedGraphReal : NormedSpace ℝ G := NormedSpace.restrictScalars ℝ ℂ G
local instance cutoffIntegratedFormReal : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ ℂ Y

include hθsupport in
theorem complexFibreCutoffGraphIntegral_input_total {t : ℝ} (ht : 0 < t) (u : ChartL2) :
    J (g t u) = R (Q t u) := by
  rw [chartSourceFrozenOperatorTotal_pos _ _ _ _ _ _ _ ht]
  exact complexFibreCutoffGraphIntegral_input C σ hSmooth L P A H j θ χ hθ hχ hθsupport ht u

def complexFibreCutoffGraphLinear (t : ℝ) (ht : 0 < t) : ChartL2 →ₗ[ℂ] G where
  toFun := g t
  map_add' u w := by
    apply complexFibreIntegratedGlobalGraphInput_injective C σ hSmooth L P A H
    simp only [map_add,
      complexFibreCutoffGraphIntegral_input_total C σ hSmooth L P A H j θ χ hθ hχ hθsupport ht]
  map_smul' c u := by
    apply complexFibreIntegratedGlobalGraphInput_injective C σ hSmooth L P A H
    simp only [map_smul, RingHom.id_apply,
      complexFibreCutoffGraphIntegral_input_total C σ hSmooth L P A H j θ χ hθ hχ hθsupport ht]

def complexFibreCutoffDerivativeOperator (t : ℝ) : ChartL2 →L[ℂ] Y :=
  if ht : 0 < t then
    let h := exists_complexFibreCutoffGraphIntegral_derivative_bound C σ hSmooth L P A H j θ χ hχ
    ((D).toLinearMap.comp
      (complexFibreCutoffGraphLinear C σ hSmooth L P A H j θ χ hθ hχ hθsupport t ht)).mkContinuous
      (Classical.choose h * (1 + 1 / Real.sqrt t))
      (fun u => (Classical.choose_spec h).2 t ht u)
  else 0

theorem complexFibreCutoffDerivativeOperator_apply {t : ℝ} (ht : 0 < t) (u : ChartL2) :
    complexFibreCutoffDerivativeOperator C σ hSmooth L P A H j θ χ hθ hχ hθsupport t u = D (g t u) := by
  simp only [complexFibreCutoffDerivativeOperator, dif_pos ht,
    LinearMap.mkContinuous_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    complexFibreCutoffGraphLinear]
  rfl

theorem exists_complexFibreCutoffDerivativeOperator_norm_bound :
    ∃ B > 0, ∀ t > 0,
      ‖complexFibreCutoffDerivativeOperator C σ hSmooth L P A H j θ χ hθ hχ hθsupport t‖ ≤
        B * (1 + (Real.sqrt t)⁻¹) := by
  obtain ⟨B, hB, hb⟩ :=
    exists_complexFibreCutoffGraphIntegral_derivative_bound C σ hSmooth L P A H j θ χ hχ
  refine ⟨B, hB, ?_⟩
  intro t ht
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [complexFibreCutoffDerivativeOperator_apply C σ hSmooth L P A H j θ χ hθ hχ hθsupport ht u]
  simpa only [one_div] using hb t ht u

include hθ hχ hθsupport in
theorem complexFibreCutoffGraphIntegral_derivative_integrableOn
    (u : ChartL2) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t => D (g t u)) (Ioo 0 r) := by
  have hc : ContinuousOn (fun t => R (Q t u)) (Ioo 0 r) := by
    apply (R).continuous.comp_continuousOn
    intro t ht
    exact (chartSourceFrozenOperatorTotal_continuousAt (A.weight j.val) (A.smooth j.val)
      (A.positive j.val) θ χ hθ hχ u ht.1).continuousWithinAt
  have hJm : AEStronglyMeasurable (fun t => J (g t u)) (volume.restrict (Ioo 0 r)) := by
    apply (hc.aestronglyMeasurable measurableSet_Ioo).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (complexFibreCutoffGraphIntegral_input_total C σ hSmooth L P A H j θ χ hθ hχ hθsupport ht.1 u).symm
  have hm : AEStronglyMeasurable (fun t => D (g t u)) (volume.restrict (Ioo 0 r)) :=
    (D).continuous.comp_aestronglyMeasurable
      ((complexFibreIntegratedGraph_aestronglyMeasurable_iff_input C σ hSmooth L P A H
        (volume.restrict (Ioo 0 r)) _).mpr hJm)
  obtain ⟨B, hB, hb⟩ := exists_complexFibreCutoffGraphIntegral_derivative_bound C σ hSmooth L P A H j θ χ hχ
  have hmajorant : IntegrableOn (fun t : ℝ => (B * ‖u‖) * (1 + (Real.sqrt t)⁻¹)) (Ioo 0 r) :=
    ((integrable_const (1 : ℝ)).add (integrableOn_chartHeatTime_inv_sqrt hr)).const_mul _
  apply hmajorant.mono' hm
  exact ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => by
    convert hb t ht.1 u using 1 <;> simp only [one_div] <;> ring

theorem complexFibreCutoffGraphIntegral_localize_plane_test
    (t : ℝ) (u : 𝓓((⊤ : Opens ℂ), ℂ)) :
    g t (chartTestL2 (chartReceivingCutoffTestLinear ρ u)) = g t (chartTestL2 u) := by
  exact cutoff_integral_localized_plane_test_eq χ ρ
    (fun y hy => chartCompactTargetCutoff_eq_one Ω (tsupport χ) χ.hasCompactSupport χ.tsupport_subset hy)
    (complexFibreCutoffGraphColumn C σ hSmooth L P A H j θ χ t)
    (complexFibreCutoffGraphColumn_source_zero C σ hSmooth L P A H j θ χ t) u

theorem complexFibreCutoffResidualFamily_localize_plane_test
    {t : ℝ} (ht : 0 < t) (u : 𝓓((⊤ : Opens ℂ), ℂ)) :
    E t (chartTestL2 (chartReceivingCutoffTestLinear ρ u)) = E t (chartTestL2 u) := by
  rw [chartCompactResidualSchurFamily_eq _ _ _ _ _ _ _ _ _ t ht,
    chartCompactResidualOperator_eq_integral_columns _ _ _ _ _ _ _ _ _ ht,
    chartCompactResidualOperator_eq_integral_columns _ _ _ _ _ _ _ _ _ ht]
  apply cutoff_integral_localized_plane_test_eq χ ρ
    (fun y hy => chartCompactTargetCutoff_eq_one Ω (tsupport χ) χ.hasCompactSupport χ.tsupport_subset hy)
    (fun y => chartTestL2 (e t y))
  intro y hy
  have hz : e t y = 0 := by
    ext x
    rw [chartSourceFrozenResidualTest_apply _ _ _ _ _ _ _ _ ht x y,
      postcompComplex_apply, image_eq_zero_of_notMem_tsupport hy]
    simp
  rw [hz]
  exact (chartTestL2Linear _).map_zero

theorem complexFibreCutoffMultiplier_localize_plane_test
    (u : 𝓓((⊤ : Opens ℂ), ℂ)) :
    chartTestL2 (chartSourceFrozenInitialTest θ χ (chartReceivingCutoffTestLinear ρ u)) =
      M (chartTestL2 u) := by
  apply Lp.ext
  filter_upwards [coeFn_chartTestL2 (chartSourceFrozenInitialTest θ χ (chartReceivingCutoffTestLinear ρ u)),
    chartCutoffL2Multiplier_ae_eq θ χ hθ hχ (chartTestL2 u), coeFn_chartTestL2 u]
    with x hi hm hu
  rw [hi, hm, hu, chartSourceFrozenInitialTest_apply, chartReceivingCutoffTestLinear_apply]
  by_cases hx : x ∈ tsupport χ
  · rw [chartCompactTargetCutoff_eq_one Ω (tsupport χ) χ.hasCompactSupport χ.tsupport_subset hx]
    simp only [Complex.ofReal_one, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx]
    simp

variable (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)

local notation "v" => LinearEquiv.symm (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H) f
local notation "m" => innerSL ℂ (complexFibreLineL2SmoothDbar C σ hSmooth L P H A v)
local notation "F" => complexFibreReceivingTestFunctional C σ hSmooth L P A H f j
local notation "DQ" => complexFibreCutoffDerivativeOperator C σ hSmooth L P A H j θ χ hθ hχ hθsupport

include hθsupport in
theorem complexFibreCutoffHeatOperator_integrated_plane_test
    (u : 𝓓((⊤ : Opens ℂ), ℂ)) {t : ℝ} (ht : 0 < t) :
    F (Q t (chartTestL2 u)) = F (M (chartTestL2 u)) +
      ∫ s in Ioo 0 t, F (E s (chartTestL2 u)) - m (D (g s (chartTestL2 u))) := by
  have hg := complexFibreCutoffGraphIntegral_localize_plane_test C σ hSmooth L P A H j θ χ t u
  have hq := congrArg (fun w : G => J w) hg
  change J (g t (chartTestL2 (chartReceivingCutoffTestLinear ρ u))) =
    J (g t (chartTestL2 u)) at hq
  rw [complexFibreCutoffGraphIntegral_input_total C σ hSmooth L P A H j θ χ hθ hχ hθsupport ht,
    complexFibreCutoffGraphIntegral_input_total C σ hSmooth L P A H j θ χ hθ hχ hθsupport ht] at hq
  have hfq : F (Q t (chartTestL2 (chartReceivingCutoffTestLinear ρ u))) =
      F (Q t (chartTestL2 u)) := by
    simp only [complexFibreReceivingTestFunctional_apply]
    rw [hq]
  rw [← hfq, complexFibreCutoffHeatOperator_integrated_chartTest
    C σ hSmooth L P A H j θ χ hθ hχ hθsupport f (chartReceivingCutoffTestLinear ρ u) ht,
    complexFibreCutoffMultiplier_localize_plane_test C σ hSmooth L P j θ χ hθ hχ u]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  dsimp only
  rw [complexFibreCutoffResidualFamily_localize_plane_test C σ hSmooth L P A H j θ χ hχ hs.1 u,
    complexFibreCutoffGraphIntegral_localize_plane_test C σ hSmooth L P A H j θ χ s u]

include hθsupport in
theorem complexFibreCutoffHeatOperator_integrated_test_allL2
    (u : ChartL2) {t : ℝ} (ht : 0 < t) :
    F (Q t u) = F (M u) +
      ∫ s in Ioo 0 t, F (E s u) - m (D (g s u)) := by
  let T := fun s => (F).comp (E s) - (m).comp (DQ s)
  have hdi (w : ChartL2) : IntegrableOn (fun s => DQ s w) (Ioo 0 t) := by
    apply (complexFibreCutoffGraphIntegral_derivative_integrableOn
      C σ hSmooth L P A H j θ χ hθ hχ hθsupport w ht).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (complexFibreCutoffDerivativeOperator_apply C σ hSmooth L P A H j θ χ hθ hχ hθsupport hs.1 w).symm
  have hei (w : ChartL2) : IntegrableOn (fun s => E s w) (Ioo 0 t) :=
    chartCompactResidualSchurFamily_integrableOn _ _ _ _ _ _ _ _ _ w ht
  have hi (w : ChartL2) : IntegrableOn (fun s => T s w) (Ioo 0 t) :=
    ((F).integrable_comp (hei w)).sub ((m).integrable_comp (hdi w))
  obtain ⟨B, hB, hb⟩ :=
    exists_complexFibreCutoffDerivativeOperator_norm_bound C σ hSmooth L P A H j θ χ hθ hχ hθsupport
  let e₀ := chartCompactResidualSchurConstant (A.weight j.val) (H.weight j.val)
    (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val)
    (postcompComplex θ) (postcompComplex χ) (chartCutoff_complex_norm_le χ hχ)
  let b := fun s : ℝ => (‖F‖ * e₀ + ‖m‖ * B) * (1 + (Real.sqrt s)⁻¹)
  have hbi : IntegrableOn b (Ioo 0 t) :=
    ((integrable_const (1 : ℝ)).add (integrableOn_chartHeatTime_inv_sqrt ht)).const_mul _
  have hbn (w : ChartL2) : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ‖T s w‖ ≤ b s * ‖w‖ := by
    apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro s hs
    have he : ‖E s‖ ≤ e₀ * (1 + (Real.sqrt s)⁻¹) := by
      rw [chartCompactResidualSchurFamily_eq _ _ _ _ _ _ _ _ _ s hs.1]
      simpa only [one_div] using chartCompactResidualOperator_norm_le
        (A.weight j.val) (H.weight j.val) (A.smooth j.val) (H.smooth j.val)
        (A.positive j.val) (H.positive j.val) (postcompComplex θ) (postcompComplex χ)
        (chartCutoff_complex_norm_le χ hχ) s hs.1
    apply ((T s).le_opNorm w).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg w)
    calc
      _ ≤ ‖(F).comp (E s)‖ + ‖(m).comp (DQ s)‖ := by
        simpa only [T, sub_eq_add_neg, ContinuousLinearMap.opNorm_neg] using
          (ContinuousLinearMap.opNorm_add_le ((F).comp (E s)) (-((m).comp (DQ s))))
      _ ≤ ‖F‖ * ‖E s‖ + ‖m‖ * ‖DQ s‖ :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ ‖F‖ * (e₀ * (1 + (Real.sqrt s)⁻¹)) + ‖m‖ * (B * (1 + (Real.sqrt s)⁻¹)) :=
        add_le_add (mul_le_mul_of_nonneg_left he (F).opNorm_nonneg)
          (mul_le_mul_of_nonneg_left (hb s hs.1) (m).opNorm_nonneg)
      _ = b s := by dsimp only [b]; ring
  have hc : Continuous (fun w : ChartL2 =>
      ∫ s in Ioo 0 t, F (E s w) - m (D (g s w))) := by
    have h := (strongIntegralOperator (volume.restrict (Ioo 0 t)) T hi b hbi hbn).continuous
    have heq : (fun w : ChartL2 => strongIntegralOperator (volume.restrict (Ioo 0 t)) T hi b hbi hbn w) =
        (fun w : ChartL2 => ∫ s in Ioo 0 t, F (E s w) - m (D (g s w))) := by
      funext w
      rw [strongIntegralOperator_apply]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      change F (E s w) - m (DQ s w) = F (E s w) - m (D (g s w))
      rw [complexFibreCutoffDerivativeOperator_apply C σ hSmooth L P A H j θ χ hθ hχ hθsupport hs.1 w]
    rw [← heq]
    exact h
  apply denseRange_chartTestL2.induction_on
    (p := fun w : ChartL2 => F (Q t w) = F (M w) +
      ∫ s in Ioo 0 t, F (E s w) - m (D (g s w))) u
  · exact isClosed_eq ((F).continuous.comp (Q t).continuous)
      (((F).continuous.comp (M).continuous).add hc)
  · exact fun w => complexFibreCutoffHeatOperator_integrated_plane_test
      C σ hSmooth L P A H j θ χ hθ hχ hθsupport f w ht

include hθsupport in
theorem complexFibreCutoffHeatOperator_integrated_energy_test
    (a : ComplexFibreLineEnergySection C σ hSmooth L P A H)
    (u : ChartL2) {t : ℝ} (ht : 0 < t) :
    ⟪complexFibreLineL2Embedding C σ hSmooth L P A H a, R (Q t u)⟫_ℂ =
      ⟪complexFibreLineL2Embedding C σ hSmooth L P A H a, R (M u)⟫_ℂ +
        ∫ s in Ioo 0 t,
          ⟪complexFibreLineL2Embedding C σ hSmooth L P A H a, R (E s u)⟫_ℂ -
            ⟪complexFibreLineL2SmoothDbar C σ hSmooth L P H A a, D (g s u)⟫_ℂ := by
  simpa only [complexFibreReceivingTestFunctional_apply, LinearEquiv.symm_apply_apply,
    innerSL_apply_apply] using
    complexFibreCutoffHeatOperator_integrated_test_allL2 C σ hSmooth L P A H j θ χ hθ hχ hθsupport
      (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H a) u ht

end ArithCoh.Archimedean
