module

public import RequestProject.Archimedean.ComplexFibreFrozenOriginalFormPairing
public import RequestProject.Archimedean.HeatStrongOperatorIntegral

/-! The genuine received local integrated equation for every plane L2 input.
Whole-plane compact tests are localized by the actual larger cutoff, which
is one on the source cutoff support. The initial action remains the literal
local psi-cubed multiplier. Density is used only after the time integral is
constructed as a bounded functional from the actual half-power estimates. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance localIntegratedAllL2PointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (j : P.frames)

local notation "X" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "Y" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth L P A H
local notation "J" => complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H
local notation "R" => complexFibreFrozenResidualReceivingMap C σ hSmooth L P A H j
local notation "Q" => complexFibreLocalFrozenHeatOperator C σ hSmooth L P A j
local notation "E" => complexFibreLocalFrozenResidualFamily C σ hSmooth L P A H j
local notation "M" => complexFibreFrozenLocalMultiplier C σ hSmooth L P j
local notation "g" => complexFibreLocalFrozenOriginalGraphIntegral C σ hSmooth L P A H j
local notation "ψ" => complexFibrePartitionTargetCutoff C σ hSmooth L P j
local notation "θ" => chartRealCutoffSquare ψ
local notation "ζ" => complexFibrePartitionLargerTargetCutoff C σ hSmooth L P j

local instance localIntegratedAllL2GraphComplex : NormedSpace ℂ G := Submodule.normedSpace _
local instance localIntegratedAllL2GraphReal : NormedSpace ℝ G := NormedSpace.restrictScalars ℝ ℂ G
local instance localIntegratedAllL2FormReal : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ ℂ Y

def complexFibreLocalFrozenGraphLinear (t : ℝ) (ht : 0 < t) : ChartL2 →ₗ[ℂ] G where
  toFun := g t
  map_add' u v := by
    apply complexFibreIntegratedGlobalGraphInput_injective C σ hSmooth L P A H
    simp only [map_add, complexFibreLocalFrozenOriginalGraphIntegral_input C σ hSmooth L P A H j ht]
  map_smul' c u := by
    apply complexFibreIntegratedGlobalGraphInput_injective C σ hSmooth L P A H
    simp only [map_smul, RingHom.id_apply,
      complexFibreLocalFrozenOriginalGraphIntegral_input C σ hSmooth L P A H j ht]

def complexFibreLocalFrozenDerivativeOperator (t : ℝ) : ChartL2 →L[ℂ] Y :=
  if ht : 0 < t then
    let h := exists_complexFibreLocalFrozenOriginalGraphIntegral_derivative_bound C σ hSmooth L P A H j
    ((D).toLinearMap.comp (complexFibreLocalFrozenGraphLinear C σ hSmooth L P A H j t ht)).mkContinuous
      (Classical.choose h * (1 + 1 / Real.sqrt t))
      (fun u => (Classical.choose_spec h).2 t ht u)
  else 0

theorem complexFibreLocalFrozenDerivativeOperator_apply {t : ℝ} (ht : 0 < t) (u : ChartL2) :
    complexFibreLocalFrozenDerivativeOperator C σ hSmooth L P A H j t u = D (g t u) := by
  simp only [complexFibreLocalFrozenDerivativeOperator, dif_pos ht,
    LinearMap.mkContinuous_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    complexFibreLocalFrozenGraphLinear]
  rfl

theorem exists_complexFibreLocalFrozenDerivativeOperator_norm_bound :
    ∃ B > 0, ∀ t > 0,
      ‖complexFibreLocalFrozenDerivativeOperator C σ hSmooth L P A H j t‖ ≤
        B * (1 + (Real.sqrt t)⁻¹) := by
  obtain ⟨B, hB, hb⟩ :=
    exists_complexFibreLocalFrozenOriginalGraphIntegral_derivative_bound C σ hSmooth L P A H j
  refine ⟨B, hB, ?_⟩
  intro t ht
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [complexFibreLocalFrozenDerivativeOperator_apply C σ hSmooth L P A H j ht u]
  simpa only [one_div] using hb t ht u

private theorem integral_localized_plane_test_eq
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    (c : ℂ → Z) (hc : ∀ y ∉ tsupport ψ, c y = 0)
    (u : 𝓓((⊤ : Opens ℂ), ℂ)) :
    (∫ y : ℂ, (chartTestL2 (chartReceivingCutoffTestLinear ζ u) : ℂ → ℂ) y • c y) =
      ∫ y : ℂ, (chartTestL2 u : ℂ → ℂ) y • c y := by
  apply integral_congr_ae
  filter_upwards [coeFn_chartTestL2 (chartReceivingCutoffTestLinear ζ u), coeFn_chartTestL2 u]
    with y hcut hu
  rw [hcut, hu, chartReceivingCutoffTestLinear_apply]
  by_cases hy : y ∈ tsupport ψ
  · rw [complexFibrePartitionLargerTargetCutoff_eq_one C σ hSmooth L P j hy,
      Complex.ofReal_one, one_mul]
  · rw [hc y hy]
    simp only [smul_zero]

theorem complexFibreLocalFrozenOriginalGraphIntegral_localize_plane_test
    (t : ℝ) (u : 𝓓((⊤ : Opens ℂ), ℂ)) :
    g t (chartTestL2 (chartReceivingCutoffTestLinear ζ u)) = g t (chartTestL2 u) := by
  exact integral_localized_plane_test_eq C σ hSmooth L P j
    (complexFibreFrozenOriginalGraphColumn C σ hSmooth L P A H j t)
    (complexFibreFrozenOriginalGraphColumn_source_zero C σ hSmooth L P A H j t) u

theorem complexFibreLocalFrozenResidualFamily_localize_plane_test
    {t : ℝ} (ht : 0 < t) (u : 𝓓((⊤ : Opens ℂ), ℂ)) :
    E t (chartTestL2 (chartReceivingCutoffTestLinear ζ u)) = E t (chartTestL2 u) := by
  rw [complexFibreLocalFrozenResidualFamily_eq C σ hSmooth L P A H j t ht,
    complexFibreLocalFrozenResidualOperator_eq_integral_columns C σ hSmooth L P A H j ht,
    complexFibreLocalFrozenResidualOperator_eq_integral_columns C σ hSmooth L P A H j ht]
  apply integral_localized_plane_test_eq C σ hSmooth L P j
    (fun y => chartTestL2 (complexFibreFrozenResidualTestColumn C σ hSmooth L P A H j t y))
  intro y hy
  have hz : complexFibreFrozenResidualTestColumn C σ hSmooth L P A H j t y = 0 := by
    ext x
    rw [complexFibreFrozenResidualTestColumn_apply C σ hSmooth L P A H j ht x y]
    exact chartCompactResidualKernel_source_zero _ _ _ _ _ _ _ _ t x
      (fun h => hy (postcompComplex_support ψ h))
  rw [hz]
  exact (chartTestL2Linear _).map_zero

theorem complexFibreLocalFrozenMultiplier_localize_plane_test
    (u : 𝓓((⊤ : Opens ℂ), ℂ)) :
    chartTestL2 (chartSourceFrozenInitialTest θ ψ (chartReceivingCutoffTestLinear ζ u)) =
      M (chartTestL2 u) := by
  apply Lp.ext
  filter_upwards [coeFn_chartTestL2 (chartSourceFrozenInitialTest θ ψ (chartReceivingCutoffTestLinear ζ u)),
    complexFibreFrozenLocalMultiplier_ae C σ hSmooth L P j (chartTestL2 u), coeFn_chartTestL2 u]
    with x hi hm hu
  rw [hi, hm, hu, chartSourceFrozenInitialTest_apply,
    chartRealCutoffSquare_apply, chartReceivingCutoffTestLinear_apply]
  by_cases hx : x ∈ tsupport ψ
  · rw [complexFibrePartitionLargerTargetCutoff_eq_one C σ hSmooth L P j hx]
    simp only [Complex.ofReal_mul, Complex.ofReal_one, one_mul]
    ring
  · rw [image_eq_zero_of_notMem_tsupport hx]
    simp

variable (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)

local notation "v" => LinearEquiv.symm (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H) f
local notation "m" => innerSL ℂ (complexFibreLineL2SmoothDbar C σ hSmooth L P H A v)
local notation "F" => complexFibreReceivingTestFunctional C σ hSmooth L P A H f j
local notation "DQ" => complexFibreLocalFrozenDerivativeOperator C σ hSmooth L P A H j

theorem complexFibreLocalFrozenHeatOperator_integrated_plane_test
    (u : 𝓓((⊤ : Opens ℂ), ℂ)) {t : ℝ} (ht : 0 < t) :
    F (Q t (chartTestL2 u)) = F (M (chartTestL2 u)) +
      ∫ s in Ioo 0 t, F (E s (chartTestL2 u)) - m (D (g s (chartTestL2 u))) := by
  have hg := complexFibreLocalFrozenOriginalGraphIntegral_localize_plane_test C σ hSmooth L P A H j t u
  have hq := congrArg (fun w : G => J w) hg
  change J (g t (chartTestL2 (chartReceivingCutoffTestLinear ζ u))) =
    J (g t (chartTestL2 u)) at hq
  rw [complexFibreLocalFrozenOriginalGraphIntegral_input C σ hSmooth L P A H j ht,
    complexFibreLocalFrozenOriginalGraphIntegral_input C σ hSmooth L P A H j ht] at hq
  have hfq : F (Q t (chartTestL2 (chartReceivingCutoffTestLinear ζ u))) =
      F (Q t (chartTestL2 u)) := by
    simp only [complexFibreReceivingTestFunctional_apply]
    rw [hq]
  rw [← hfq, complexFibreLocalFrozenHeatOperator_integrated_graph_test
    C σ hSmooth L P A H f j (chartReceivingCutoffTestLinear ζ u) ht,
    complexFibreLocalFrozenMultiplier_localize_plane_test C σ hSmooth L P j u]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  change F (E s (chartTestL2 (chartReceivingCutoffTestLinear ζ u))) -
      m (D (g s (chartTestL2 (chartReceivingCutoffTestLinear ζ u)))) =
    F (E s (chartTestL2 u)) - m (D (g s (chartTestL2 u)))
  rw [complexFibreLocalFrozenResidualFamily_localize_plane_test C σ hSmooth L P A H j hs.1 u,
    complexFibreLocalFrozenOriginalGraphIntegral_localize_plane_test C σ hSmooth L P A H j s u]

theorem complexFibreLocalFrozenHeatOperator_integrated_test_allL2
    (u : ChartL2) {t : ℝ} (ht : 0 < t) :
    F (Q t u) = F (M u) +
      ∫ s in Ioo 0 t, F (E s u) - m (D (g s u)) := by
  let T := fun s => (F).comp (E s) - (m).comp (DQ s)
  have hdi (w : ChartL2) : IntegrableOn (fun s => DQ s w) (Ioo 0 t) := by
    apply (complexFibreLocalFrozenOriginalGraphIntegral_derivative_integrableOn
      C σ hSmooth L P A H j w ht).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (complexFibreLocalFrozenDerivativeOperator_apply C σ hSmooth L P A H j hs.1 w).symm
  have hi (w : ChartL2) : IntegrableOn (fun s => T s w) (Ioo 0 t) :=
    ((F).integrable_comp (complexFibreLocalFrozenResidualFamily_integrableOn C σ hSmooth L P A H j w ht)).sub
      ((m).integrable_comp (hdi w))
  obtain ⟨B₀, hB₀, hb⟩ :=
    exists_complexFibreLocalFrozenDerivativeOperator_norm_bound C σ hSmooth L P A H j
  let e := complexFibreLocalFrozenResidualConstant C σ hSmooth L P A H j
  let b := fun s : ℝ => (‖F‖ * e + ‖m‖ * B₀) * (1 + (Real.sqrt s)⁻¹)
  have hbi : IntegrableOn b (Ioo 0 t) :=
    ((integrable_const (1 : ℝ)).add (integrableOn_chartHeatTime_inv_sqrt ht)).const_mul _
  have hbn (w : ChartL2) : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ‖T s w‖ ≤ b s * ‖w‖ := by
    apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro s hs
    have he : ‖E s‖ ≤ e * (1 + (Real.sqrt s)⁻¹) := by
      rw [complexFibreLocalFrozenResidualFamily_eq C σ hSmooth L P A H j s hs.1]
      simpa only [one_div] using complexFibreLocalFrozenResidualOperator_norm_le C σ hSmooth L P A H j s hs.1
    apply ((T s).le_opNorm w).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg w)
    calc
      _ ≤ ‖(F).comp (E s)‖ + ‖(m).comp (DQ s)‖ := norm_sub_le _ _
      _ ≤ ‖F‖ * ‖E s‖ + ‖m‖ * ‖DQ s‖ :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ ‖F‖ * (e * (1 + (Real.sqrt s)⁻¹)) + ‖m‖ * (B₀ * (1 + (Real.sqrt s)⁻¹)) :=
        add_le_add (mul_le_mul_of_nonneg_left he (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (hb s hs.1) (norm_nonneg _))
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
      rw [complexFibreLocalFrozenDerivativeOperator_apply C σ hSmooth L P A H j hs.1 w]
    rw [← heq]
    exact h
  apply denseRange_chartTestL2.induction_on
    (p := fun w : ChartL2 => F (Q t w) = F (M w) +
      ∫ s in Ioo 0 t, F (E s w) - m (D (g s w))) u
  · exact isClosed_eq ((F).continuous.comp (Q t).continuous)
      (((F).continuous.comp (M).continuous).add hc)
  · exact fun w => complexFibreLocalFrozenHeatOperator_integrated_plane_test C σ hSmooth L P A H j f w ht

end ArithCoh.Archimedean

