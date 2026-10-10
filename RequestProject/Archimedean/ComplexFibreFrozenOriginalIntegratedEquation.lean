module

public import RequestProject.Archimedean.ComplexFibreFrozenOriginalSmoothInputEquation

/-! Extend the proved compact-input equation to every original L2 input.
The time integral is a continuous linear functional because the actual
residual and original graph derivative have an integrable half-power bound.
No original weak equation is supplied as a hypothesis. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology InnerProductSpace

namespace ArithCoh.Archimedean

private theorem continuous_strongIntegral_action
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (E : Z → X →L[ℂ] Y)
    (hi : ∀ u, Integrable (fun s => E s u) μ)
    (b : Z → ℝ) (hb : Integrable b μ) (hnorm : ∀ᵐ s ∂μ, ‖E s‖ ≤ b s) :
    Continuous (fun u => ∫ s, E s u ∂μ) := by
  let L : X →ₗ[ℂ] Y :=
    { toFun := fun u => ∫ s, E s u ∂μ
      map_add' := fun u v => by
        simp only [map_add]
        exact integral_add (hi u) (hi v)
      map_smul' := fun c u => by simp only [map_smul, integral_smul, RingHom.id_apply] }
  have hL (u : X) : ‖L u‖ ≤ (∫ s, b s ∂μ) * ‖u‖ := by
    calc
      _ ≤ ∫ s, b s * ‖u‖ ∂μ := by
        apply norm_integral_le_of_norm_le (hb.mul_const ‖u‖)
        filter_upwards [hnorm] with s hs
        exact ((E s).le_opNorm u).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
      _ = _ := integral_mul_const _ _
  exact (L.mkContinuous (∫ s, b s ∂μ) hL).continuous

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenOriginalIntegratedPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "X" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "Q₀" => complexFibreFrozenHeatParametrix C σ hSmooth L P A H
local notation "DQ₀" => complexFibreFrozenHeatParametrixDerivativeOperator C σ hSmooth L P A H
local notation "E₀" => complexFibreFrozenResidualOperatorTotal C σ hSmooth L P A H
local notation "emb" => complexFibreLineL2Embedding C σ hSmooth L P A H
local notation "ds" => complexFibreLineL2SmoothDbar C σ hSmooth L P H A

theorem complexFibreFrozenHeatParametrix_integrated_test
    (v : ComplexFibreLineEnergySection C σ hSmooth L P A H) (u : X) {t : ℝ} (ht : 0 < t) :
    ⟪emb v, Q₀ t u⟫_ℂ = ⟪emb v, u⟫_ℂ +
      ∫ s in Ioo 0 t, -⟪ds v, DQ₀ s u⟫_ℂ + ⟪emb v, E₀ s u⟫_ℂ := by
  let ℓ := innerSL ℂ (emb v)
  let m := innerSL ℂ (ds v)
  let F := fun s => ℓ.comp (E₀ s) - m.comp (DQ₀ s)
  have hi (w : X) : IntegrableOn (fun s => F s w) (Ioo 0 t) := by
    exact (ℓ.integrable_comp
      (complexFibreFrozenResidualOperatorTotal_integrableOn C σ hSmooth L P A H w ht)).sub
        (m.integrable_comp
          (complexFibreFrozenHeatParametrixDerivativeOperator_integrableOn C σ hSmooth L P A H w ht))
  obtain ⟨B, hB, hb⟩ := exists_complexFibreFrozenHeatParametrixDerivativeOperator_norm_bound C σ hSmooth L P A H
  let e := complexFibreFrozenResidualConstant C σ hSmooth L P A H
  have he : 0 < e := complexFibreFrozenResidualConstant_pos C σ hSmooth L P A H
  let b := fun s : ℝ => (‖ℓ‖ * e + ‖m‖ * B) * (1 + (Real.sqrt s)⁻¹)
  have hbi : IntegrableOn b (Ioo 0 t) :=
    ((integrable_const (1 : ℝ)).add (integrableOn_chartHeatTime_inv_sqrt ht)).const_mul _
  have hbn : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ‖F s‖ ≤ b s := by
    apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro s hs
    calc
      _ ≤ ‖ℓ.comp (E₀ s)‖ + ‖m.comp (DQ₀ s)‖ := by
        simpa only [F, sub_eq_add_neg, ContinuousLinearMap.opNorm_neg] using
          (ContinuousLinearMap.opNorm_add_le
            (f := ℓ.comp (E₀ s)) (g := -(m.comp (DQ₀ s))))
      _ ≤ ‖ℓ‖ * ‖E₀ s‖ + ‖m‖ * ‖DQ₀ s‖ :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ ‖ℓ‖ * (e * (1 + (Real.sqrt s)⁻¹)) + ‖m‖ * (B * (1 + (Real.sqrt s)⁻¹)) := by
        apply add_le_add
        · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          simpa only [one_div] using complexFibreFrozenResidualOperatorTotal_norm_le C σ hSmooth L P A H hs.1
        · exact mul_le_mul_of_nonneg_left (hb s hs.1) (norm_nonneg _)
      _ = _ := by dsimp [b]; ring
  have hc : Continuous (fun w : X => ∫ s in Ioo 0 t,
      -⟪ds v, DQ₀ s w⟫_ℂ + ⟪emb v, E₀ s w⟫_ℂ) := by
    have h := continuous_strongIntegral_action (volume.restrict (Ioo 0 t)) F hi b hbi hbn
    simpa only [F, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, sub_eq_add_neg, add_comm] using h
  apply (complexFibreLineL2Embedding_denseRange C σ hSmooth L P A H).induction_on
    (p := fun w : X => ⟪emb v, Q₀ t w⟫_ℂ = ⟪emb v, w⟫_ℂ +
      ∫ s in Ioo 0 t, -⟪ds v, DQ₀ s w⟫_ℂ + ⟪emb v, E₀ s w⟫_ℂ) u
  · exact isClosed_eq (ℓ.continuous.comp (Q₀ t).continuous) (ℓ.continuous.add hc)
  · exact fun a => complexFibreFrozenHeatParametrix_integrated_test_smoothInput C σ hSmooth L P A H v a ht

theorem complexFibreFrozenHeatParametrix_integrated_graph_test
    (v : ComplexFibreLineEnergySection C σ hSmooth L P A H) (u : X) {t : ℝ} (ht : 0 < t) :
    ⟪emb v, Q₀ t u⟫_ℂ = ⟪emb v, u⟫_ℂ +
      ∫ s in Ioo 0 t,
        -⟪ds v, complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H
          (complexFibreFrozenHeatParametrixOriginalGraph C σ hSmooth L P A H s u)⟫_ℂ +
            ⟪emb v, E₀ s u⟫_ℂ := by
  rw [complexFibreFrozenHeatParametrix_integrated_test C σ hSmooth L P A H v u ht]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  dsimp only
  rw [complexFibreFrozenHeatParametrixDerivativeOperator_apply C σ hSmooth L P A H hs.1 u]

end ArithCoh.Archimedean
