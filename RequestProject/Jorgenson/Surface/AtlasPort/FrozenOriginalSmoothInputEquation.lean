module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenOriginalFormPairing

/-! Sum the actual compact chart equations on original smooth inputs.
Their finite coordinates are genuine partition coefficient tests, and the
literal psi-cubed initial multiplier fixes those coordinates. The resulting
form term is the derivative in the actual original closed graph. -/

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
local notation "D" => complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H
local notation "Q₀" => complexFibreFrozenHeatParametrix 𝔛 P A H
local notation "DQ₀" => complexFibreFrozenHeatParametrixDerivativeOperator 𝔛 P A H
local notation "E₀" => complexFibreFrozenResidualOperatorTotal 𝔛 P A H
local notation "emb" => complexFibreLineL2Embedding 𝔛 P A H
local notation "ds" => complexFibreLineL2SmoothDbar 𝔛 P H A

theorem chartSourceFrozenInitialTest_partitionCoefficient (j : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    chartSourceFrozenInitialTest
      (chartRealCutoffSquare (complexFibrePartitionTargetCutoff 𝔛 P j))
      (complexFibrePartitionTargetCutoff 𝔛 P j)
      (complexFibrePartitionCoefficientTest 𝔛 P j f) =
        complexFibrePartitionCoefficientTest 𝔛 P j f := by
  ext z
  rw [chartSourceFrozenInitialTest_apply, chartRealCutoffSquare_apply]
  by_cases hz : z ∈ tsupport (complexFibrePartitionCoefficientTest 𝔛 P j f)
  · rw [complexFibrePartitionTargetCutoff_eq_one 𝔛 P j
      (complexFibrePartitionCoefficientTest_tsupport 𝔛 P j f hz)]
    simp
  · rw [image_eq_zero_of_notMem_tsupport hz]
    simp

theorem complexFibreFrozenHeatParametrix_integrated_test_smoothInput
    (v a : ComplexFibreLineEnergySection 𝔛 P A H) {t : ℝ} (ht : 0 < t) :
    ⟪emb v, Q₀ t (emb a)⟫_ℂ = ⟪emb v, emb a⟫_ℂ +
      ∫ s in Ioo 0 t, -⟪ds v, DQ₀ s (emb a)⟫_ℂ + ⟪emb v, E₀ s (emb a)⟫_ℂ := by
  classical
  let f := complexFibreLineEnergySectionEquiv 𝔛 P A H v
  let u := fun j : P.frames => complexFibrePartitionCoefficientTest 𝔛 P j
    (complexFibreLineEnergySectionEquiv 𝔛 P A H a)
  let F := fun j : P.frames => complexFibreReceivingTestFunctional 𝔛 P A H f j
  let m := innerSL ℂ (ds v)
  let q := fun j : P.frames => F j (complexFibreLocalFrozenHeatOperator 𝔛 P A j t (chartTestL2 (u j)))
  let e := fun j : P.frames => fun s => F j
    (complexFibreLocalFrozenResidualFamily 𝔛 P A H j s (chartTestL2 (u j)))
  let d := fun j : P.frames => fun s => m
    (D (complexFibreLocalFrozenOriginalGraphIntegral 𝔛 P A H j s (chartTestL2 (u j))))
  have heq (j : P.frames) : q j = F j (chartTestL2 (u j)) + ∫ s in Ioo 0 t, e j s - d j s := by
    have h := complexFibreLocalFrozenHeatOperator_integrated_graph_test 𝔛 P A H f j (u j) ht
    rw [chartSourceFrozenInitialTest_partitionCoefficient] at h
    simpa only [q, e, d, F, f, m, LinearEquiv.symm_apply_apply] using h
  have hei (j : P.frames) : IntegrableOn (e j) (Ioo 0 t) :=
    (F j).integrable_comp (complexFibreLocalFrozenResidualFamily_integrableOn 𝔛 P A H j _ ht)
  have hdi (j : P.frames) : IntegrableOn (d j) (Ioo 0 t) :=
    m.integrable_comp (complexFibreLocalFrozenOriginalGraphIntegral_derivative_integrableOn
      𝔛 P A H j _ ht)
  have hq : (∑ j : P.frames, q j) = ⟪emb v, Q₀ t (emb a)⟫_ℂ := by
    simp only [q, F, f, complexFibreReceivingTestFunctional_apply, LinearEquiv.symm_apply_apply,
      complexFibreFrozenHeatParametrix, ContinuousLinearMap.comp_apply,
      complexFibreLineL2FiniteCoordinates_coe, complexFibreFiniteChartSynthesis_apply,
      complexFibreFrozenChartDiagonal_apply, inner_sum, complexFibreFrozenResidualReceivingMap] <;> rfl
  have hi : (∑ j : P.frames, F j (chartTestL2 (u j))) = ⟪emb v, emb a⟫_ℂ := by
    conv_rhs => rw [← complexFibreFiniteChartSynthesis_coordinates_coe 𝔛 P A H a]
    simp only [F, f, complexFibreReceivingTestFunctional_apply, LinearEquiv.symm_apply_apply,
      complexFibreLineL2FiniteCoordinates_coe, complexFibreFiniteChartSynthesis_apply,
      inner_sum, complexFibreFrozenResidualReceivingMap] <;> rfl
  have he (s : ℝ) : (∑ j : P.frames, e j s) = ⟪emb v, E₀ s (emb a)⟫_ℂ := by
    simp only [e, F, f, complexFibreReceivingTestFunctional_apply, LinearEquiv.symm_apply_apply,
      complexFibreFrozenResidualOperatorTotal_apply, complexFibreLineL2FiniteCoordinates_coe,
      complexFibreFiniteChartSynthesis_apply, inner_sum, complexFibreFrozenResidualReceivingMap] <;> rfl
  have hd (s : ℝ) (hs : 0 < s) : (∑ j : P.frames, d j s) = ⟪ds v, DQ₀ s (emb a)⟫_ℂ := by
    rw [complexFibreFrozenHeatParametrixDerivativeOperator_apply 𝔛 P A H hs,
      complexFibreFrozenHeatParametrixOriginalGraph, complexFibreLineL2FiniteCoordinates_coe]
    simp only [d, m, map_sum, inner_sum] <;> rfl
  rw [← hq, ← hi]
  calc
    _ = (∑ j : P.frames, F j (chartTestL2 (u j))) +
        ∑ j : P.frames, ∫ s in Ioo 0 t, e j s - d j s := by
      simp_rw [heq]
      exact Finset.sum_add_distrib
    _ = (∑ j : P.frames, F j (chartTestL2 (u j))) +
        ∫ s in Ioo 0 t, ∑ j : P.frames, (e j s - d j s) := by
      congr 1
      exact (integral_finset_sum Finset.univ
        (fun j _ => (hei j).sub (hdi j))).symm
    _ = _ := by
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      dsimp only
      rw [Finset.sum_sub_distrib, he s, hd s hs.1]
      ring

end ArithCoh.Archimedean.AtlasPort