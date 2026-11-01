module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenReceivedIntegratedEquation
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenHeatParametrixGraphOperator
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenResidualTimeIntegral

/-! Attach the accepted compact-input form scalar to the actual original
graph integral. Both the form and residual time integrals are derived from
the constructed operators and their half-power bounds. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory Filter

open scoped ContDiff Distributions Topology InnerProductSpace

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

local instance originalFormPairingGraphComplex : NormedSpace ℂ G := Submodule.normedSpace _
local instance originalFormPairingGraphReal : NormedSpace ℝ G := NormedSpace.restrictScalars ℝ ℂ G
local instance originalFormPairingDerivativeReal : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ ℂ Y

theorem complexFibreLocalFrozenOriginalGraphIntegral_derivative_integrableOn
    (j : P.frames) (u : ChartL2) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t => D (complexFibreLocalFrozenOriginalGraphIntegral 𝔛 P A H j t u))
      (Ioo 0 r) := by
  let g := fun t => complexFibreLocalFrozenOriginalGraphIntegral 𝔛 P A H j t u
  have hc : ContinuousOn (fun t => complexFibreFrozenResidualReceivingMap 𝔛 P A H j
      (complexFibreLocalFrozenHeatOperator 𝔛 P A j t u)) (Ioo 0 r) := by
    apply (complexFibreFrozenResidualReceivingMap 𝔛 P A H j).continuous.comp_continuousOn
    intro t ht
    exact (chartSourceFrozenOperatorTotal_continuousAt (A.weight j.val) (A.smooth j.val)
      (A.positive j.val) (chartRealCutoffSquare (complexFibrePartitionTargetCutoff 𝔛 P j))
      (complexFibrePartitionTargetCutoff 𝔛 P j)
      (complexFibrePartitionTargetCutoffSquare_norm_le 𝔛 P j)
      (complexFibrePartitionTargetCutoff_norm_le 𝔛 P j) u ht.1).continuousWithinAt
  have hJm : AEStronglyMeasurable (fun t => J (g t)) (volume.restrict (Ioo 0 r)) := by
    apply (hc.aestronglyMeasurable measurableSet_Ioo).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (complexFibreLocalFrozenOriginalGraphIntegral_input 𝔛 P A H j ht.1 u).symm
  have hm : AEStronglyMeasurable (fun t => D (g t)) (volume.restrict (Ioo 0 r)) :=
    (D).continuous.comp_aestronglyMeasurable
      ((complexFibreIntegratedGraph_aestronglyMeasurable_iff_input 𝔛 P A H
        (volume.restrict (Ioo 0 r)) _).mpr hJm)
  obtain ⟨B, hB, hb⟩ := exists_complexFibreLocalFrozenOriginalGraphIntegral_derivative_bound 𝔛 P A H j
  have hmajorant : IntegrableOn (fun t : ℝ => (B * ‖u‖) * (1 + (Real.sqrt t)⁻¹)) (Ioo 0 r) :=
    ((integrable_const (1 : ℝ)).add (integrableOn_chartHeatTime_inv_sqrt hr)).const_mul _
  apply hmajorant.mono' hm
  exact ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => by
    convert hb t ht.1 u using 1 <;> simp only [one_div] <;> ring

theorem complexFibreLocalFrozenResidualFamily_integrableOn
    (j : P.frames) (u : ChartL2) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t => complexFibreLocalFrozenResidualFamily 𝔛 P A H j t u) (Ioo 0 r) :=
  chartCompactResidualSchurFamily_integrableOn _ _ _ _ _ _ _ _ _ u hr

variable (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (j : P.frames)

local notation "v" => LinearEquiv.symm (complexFibreLineEnergySectionEquiv 𝔛 P A H) f
local notation "m" => innerSL ℂ (complexFibreLineL2SmoothDbar 𝔛 P H A v)
local notation "ψ" => complexFibrePartitionTargetCutoff 𝔛 P j
local notation "θ" => chartRealCutoffSquare ψ
local notation "F" => complexFibreReceivingTestFunctional 𝔛 P A H f j

theorem complexFibreFrozenOriginalGraphColumn_form (t : ℝ) (y : ℂ) :
    m (D (complexFibreFrozenOriginalGraphColumn 𝔛 P A H j t y)) =
      complexFibreIntegratedFormPairing 𝔛 P H
        (complexFibreOpenLineDbar 𝔛 ⊤ f)
        (complexFibreOpenLineDbar 𝔛 ⊤
          (complexFibreGlobalChartTestSection 𝔛 j.val
            (complexFibreFrozenHeatTestColumn 𝔛 P A H j t y))) := by
  rw [complexFibreFrozenOriginalGraphColumn, complexFibreGlobalChartGraphTest_derivative]
  change ⟪complexFibreSmoothFormToL2 𝔛 P H
    (complexFibreOpenLineDbar 𝔛 ⊤
      (complexFibreLineEnergySectionEquiv 𝔛 P A H v)), _⟫_ℂ = _
  rw [LinearEquiv.apply_symm_apply, complexFibreSmoothFormToL2_inner]

theorem complexFibreLocalFrozenOriginalGraphIntegral_form_chartTest
    (u : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℂ)) {t : ℝ} (ht : 0 < t) :
    m (D (complexFibreLocalFrozenOriginalGraphIntegral 𝔛 P A H j t (chartTestL2 u))) =
      complexFibreFrozenChartFormTestScalar 𝔛 P A H f j.val θ ψ u t := by
  have hg := integrable_complexFibreFrozenOriginalGraphColumns 𝔛 P A H j ht (chartTestL2 u)
  rw [complexFibreLocalFrozenOriginalGraphIntegral]
  change ((m).comp D) (∫ y : ℂ, (chartTestL2 u : ℂ → ℂ) y •
    complexFibreFrozenOriginalGraphColumn 𝔛 P A H j t y) = _
  rw [← ((m).comp D).integral_comp_comm hg]
  apply integral_congr_ae
  filter_upwards [coeFn_chartTestL2 u] with y hy
  simp only [ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul,
    complexFibreFrozenOriginalGraphColumn_form 𝔛 P A H f j, hy]
  rw [mul_comm]
  rfl

theorem complexFibreLocalFrozenHeatOperator_integrated_graph_test
    (u : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℂ)) {t : ℝ} (ht : 0 < t) :
    F (complexFibreLocalFrozenHeatOperator 𝔛 P A j t (chartTestL2 u)) =
      F (chartTestL2 (chartSourceFrozenInitialTest θ ψ u)) +
        ∫ s in Ioo 0 t,
          F (complexFibreLocalFrozenResidualFamily 𝔛 P A H j s (chartTestL2 u)) -
            m (D (complexFibreLocalFrozenOriginalGraphIntegral 𝔛 P A H j s (chartTestL2 u))) := by
  rw [complexFibreLocalFrozenHeatOperator_integrated_received_test 𝔛 P A H f j u ht,
    intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  dsimp only
  rw [dif_pos hs.1, complexFibreLocalFrozenResidualFamily_eq 𝔛 P A H j s hs.1,
    complexFibreLocalFrozenOriginalGraphIntegral_form_chartTest 𝔛 P A H f j u hs.1]

end ArithCoh.Archimedean.AtlasPort