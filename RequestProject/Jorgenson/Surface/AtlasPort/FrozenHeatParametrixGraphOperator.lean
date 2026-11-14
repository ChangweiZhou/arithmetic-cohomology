module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenHeatParametrixDomain
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedGraphMeasurability
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenHeatParametrixContinuity
public import RequestProject.Archimedean.ChartHeatTimeConvolution

/-! The constructed Q0 graph acts boundedly on every original L2 input.
Linearity follows from injectivity of the actual input inclusion, and the
operator bound is the already derived graph bound. The time derivative
family is zero-extended outside positive times and genuinely integrable. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory Filter

open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

local notation "X" => ComplexFibreLineL2 𝔛 P A H
local notation "Y" => ComplexFibreFormL2 𝔛 P H
local notation "G" => complexFibreIntegratedGlobalGraph 𝔛 P A H
local notation "J" => complexFibreIntegratedGlobalGraphInput 𝔛 P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H
local notation "Q₀" => complexFibreFrozenHeatParametrix 𝔛 P A H
local notation "G₀" => complexFibreFrozenHeatParametrixOriginalGraph 𝔛 P A H

local instance frozenGraphOperatorComplex : NormedSpace ℂ G := Submodule.normedSpace _
local instance frozenGraphOperatorReal : NormedSpace ℝ G := NormedSpace.restrictScalars ℝ ℂ G
local instance frozenGraphOperatorInputReal : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
local instance frozenGraphOperatorDerivativeReal : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ ℂ Y

def complexFibreFrozenHeatParametrixGraphLinear (t : ℝ) (ht : 0 < t) : X →ₗ[ℂ] G where
  toFun := G₀ t
  map_add' u v := by
    apply complexFibreIntegratedGlobalGraphInput_injective 𝔛 P A H
    simp only [map_add, complexFibreFrozenHeatParametrixOriginalGraph_input 𝔛 P A H ht]
  map_smul' c u := by
    apply complexFibreIntegratedGlobalGraphInput_injective 𝔛 P A H
    simp only [map_smul, RingHom.id_apply,
      complexFibreFrozenHeatParametrixOriginalGraph_input 𝔛 P A H ht]

def complexFibreFrozenHeatParametrixGraphOperator (t : ℝ) (ht : 0 < t) : X →L[ℂ] G :=
  let h := exists_complexFibreFrozenHeatParametrixOriginalGraph_derivative_bound 𝔛 P A H
  let B := Classical.choose h
  (complexFibreFrozenHeatParametrixGraphLinear 𝔛 P A H t ht).mkContinuous
    (complexFibreFrozenHeatParametrixBound 𝔛 P A H + B * (1 + 1 / Real.sqrt t)) (by
      intro u
      have hb := (Classical.choose_spec h).2 t ht u
      calc
        _ ≤ ‖J (G₀ t u)‖ + ‖D (G₀ t u)‖ :=
          complexFibreIntegratedGraph_norm_le_components 𝔛 P A H _
        _ ≤ complexFibreFrozenHeatParametrixBound 𝔛 P A H * ‖u‖ +
            B * (1 + 1 / Real.sqrt t) * ‖u‖ := by
          rw [complexFibreFrozenHeatParametrixOriginalGraph_input 𝔛 P A H ht u]
          exact add_le_add (((Q₀ t).le_opNorm u).trans (mul_le_mul_of_nonneg_right
            (complexFibreFrozenHeatParametrix_norm_le 𝔛 P A H t) (norm_nonneg _))) hb
        _ = _ := by ring)

@[simp] theorem complexFibreFrozenHeatParametrixGraphOperator_apply (t : ℝ) (ht : 0 < t) (u : X) :
    complexFibreFrozenHeatParametrixGraphOperator 𝔛 P A H t ht u = G₀ t u := rfl

def complexFibreFrozenHeatParametrixDerivativeOperator (t : ℝ) : X →L[ℂ] Y :=
  if ht : 0 < t then (D).comp (complexFibreFrozenHeatParametrixGraphOperator 𝔛 P A H t ht)
    else 0

theorem complexFibreFrozenHeatParametrixDerivativeOperator_apply
    {t : ℝ} (ht : 0 < t) (u : X) :
    complexFibreFrozenHeatParametrixDerivativeOperator 𝔛 P A H t u = D (G₀ t u) := by
  simp only [complexFibreFrozenHeatParametrixDerivativeOperator, dif_pos ht,
    ContinuousLinearMap.comp_apply, complexFibreFrozenHeatParametrixGraphOperator_apply]

theorem exists_complexFibreFrozenHeatParametrixDerivativeOperator_norm_bound :
    ∃ B > 0, ∀ t > 0,
      ‖complexFibreFrozenHeatParametrixDerivativeOperator 𝔛 P A H t‖ ≤
        B * (1 + (Real.sqrt t)⁻¹) := by
  obtain ⟨B, hB, hb⟩ := exists_complexFibreFrozenHeatParametrixOriginalGraph_derivative_bound 𝔛 P A H
  refine ⟨B, hB, ?_⟩
  intro t ht
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [complexFibreFrozenHeatParametrixDerivativeOperator_apply 𝔛 P A H ht u]
  simpa only [one_div] using hb t ht u

theorem complexFibreFrozenHeatParametrixDerivativeOperator_integrableOn
    (u : X) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t => complexFibreFrozenHeatParametrixDerivativeOperator 𝔛 P A H t u)
      (Ioo 0 r) := by
  have hJm : AEStronglyMeasurable (fun t => J (G₀ t u)) (volume.restrict (Ioo 0 r)) := by
    apply (complexFibreFrozenHeatParametrix_aestronglyMeasurable 𝔛 P A H u r).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (complexFibreFrozenHeatParametrixOriginalGraph_input 𝔛 P A H ht.1 u).symm
  have hd : AEStronglyMeasurable (fun t => D (G₀ t u)) (volume.restrict (Ioo 0 r)) :=
    (D).continuous.comp_aestronglyMeasurable
      ((complexFibreIntegratedGraph_aestronglyMeasurable_iff_input 𝔛 P A H
        (volume.restrict (Ioo 0 r)) _).mpr hJm)
  obtain ⟨B, hB, hb⟩ := exists_complexFibreFrozenHeatParametrixOriginalGraph_derivative_bound 𝔛 P A H
  have hmajorant : IntegrableOn (fun t : ℝ => (B * ‖u‖) * (1 + (Real.sqrt t)⁻¹)) (Ioo 0 r) :=
    ((integrable_const (1 : ℝ)).add (integrableOn_chartHeatTime_inv_sqrt hr)).const_mul _
  have hi : IntegrableOn (fun t => D (G₀ t u)) (Ioo 0 r) := by
    apply hmajorant.mono' hd
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => by
      convert hb t ht.1 u using 1 <;> simp only [one_div] <;> ring
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (complexFibreFrozenHeatParametrixDerivativeOperator_apply 𝔛 P A H ht.1 u).symm

end ArithCoh.Archimedean.AtlasPort