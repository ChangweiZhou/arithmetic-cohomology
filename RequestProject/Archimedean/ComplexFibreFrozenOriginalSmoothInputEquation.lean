module

public import RequestProject.Archimedean.ComplexFibreFrozenOriginalFormPairing

/-! Sum the actual compact chart equations on original smooth inputs.
Their finite coordinates are genuine partition coefficient tests, and the
literal psi-cubed initial multiplier fixes those coordinates. The resulting
form term is the derivative in the actual original closed graph. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenSmoothInputEquationPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "X" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "Y" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H
local notation "Q₀" => complexFibreFrozenHeatParametrix C σ hSmooth L P A H
local notation "DQ₀" => complexFibreFrozenHeatParametrixDerivativeOperator C σ hSmooth L P A H
local notation "E₀" => complexFibreFrozenResidualOperatorTotal C σ hSmooth L P A H
local notation "emb" => complexFibreLineL2Embedding C σ hSmooth L P A H
local notation "ds" => complexFibreLineL2SmoothDbar C σ hSmooth L P H A

theorem chartSourceFrozenInitialTest_partitionCoefficient (j : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    chartSourceFrozenInitialTest
      (chartRealCutoffSquare (complexFibrePartitionTargetCutoff C σ hSmooth L P j))
      (complexFibrePartitionTargetCutoff C σ hSmooth L P j)
      (complexFibrePartitionCoefficientTest C σ hSmooth L P j f) =
        complexFibrePartitionCoefficientTest C σ hSmooth L P j f := by
  ext z
  rw [chartSourceFrozenInitialTest_apply, chartRealCutoffSquare_apply]
  by_cases hz : z ∈ tsupport (complexFibrePartitionCoefficientTest C σ hSmooth L P j f)
  · rw [complexFibrePartitionTargetCutoff_eq_one C σ hSmooth L P j
      (complexFibrePartitionCoefficientTest_tsupport C σ hSmooth L P j f hz)]
    simp
  · rw [image_eq_zero_of_notMem_tsupport hz]
    simp

theorem complexFibreFrozenHeatParametrix_integrated_test_smoothInput
    (v a : ComplexFibreLineEnergySection C σ hSmooth L P A H) {t : ℝ} (ht : 0 < t) :
    ⟪emb v, Q₀ t (emb a)⟫_ℂ = ⟪emb v, emb a⟫_ℂ +
      ∫ s in Ioo 0 t, -⟪ds v, DQ₀ s (emb a)⟫_ℂ + ⟪emb v, E₀ s (emb a)⟫_ℂ := by
  classical
  let f := complexFibreLineEnergySectionEquiv C σ hSmooth L P A H v
  let u := fun j : P.frames => complexFibrePartitionCoefficientTest C σ hSmooth L P j
    (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H a)
  let F := fun j : P.frames => complexFibreReceivingTestFunctional C σ hSmooth L P A H f j
  let m := innerSL ℂ (ds v)
  let q := fun j : P.frames => F j (complexFibreLocalFrozenHeatOperator C σ hSmooth L P A j t (chartTestL2 (u j)))
  let e := fun j : P.frames => fun s => F j
    (complexFibreLocalFrozenResidualFamily C σ hSmooth L P A H j s (chartTestL2 (u j)))
  let d := fun j : P.frames => fun s => m
    (D (complexFibreLocalFrozenOriginalGraphIntegral C σ hSmooth L P A H j s (chartTestL2 (u j))))
  have heq (j : P.frames) : q j = F j (chartTestL2 (u j)) + ∫ s in Ioo 0 t, e j s - d j s := by
    have h := complexFibreLocalFrozenHeatOperator_integrated_graph_test C σ hSmooth L P A H f j (u j) ht
    rw [chartSourceFrozenInitialTest_partitionCoefficient] at h
    simpa only [q, e, d, F, f, m, LinearEquiv.symm_apply_apply] using h
  have hei (j : P.frames) : IntegrableOn (e j) (Ioo 0 t) :=
    (F j).integrable_comp (complexFibreLocalFrozenResidualFamily_integrableOn C σ hSmooth L P A H j _ ht)
  have hdi (j : P.frames) : IntegrableOn (d j) (Ioo 0 t) :=
    m.integrable_comp (complexFibreLocalFrozenOriginalGraphIntegral_derivative_integrableOn
      C σ hSmooth L P A H j _ ht)
  have hq : (∑ j : P.frames, q j) = ⟪emb v, Q₀ t (emb a)⟫_ℂ := by
    simp only [q, F, f, complexFibreReceivingTestFunctional_apply, LinearEquiv.symm_apply_apply,
      complexFibreFrozenHeatParametrix, ContinuousLinearMap.comp_apply,
      complexFibreLineL2FiniteCoordinates_coe, complexFibreFiniteChartSynthesis_apply,
      complexFibreFrozenChartDiagonal_apply, inner_sum, complexFibreFrozenResidualReceivingMap] <;> rfl
  have hi : (∑ j : P.frames, F j (chartTestL2 (u j))) = ⟪emb v, emb a⟫_ℂ := by
    conv_rhs => rw [← complexFibreFiniteChartSynthesis_coordinates_coe C σ hSmooth L P A H a]
    simp only [F, f, complexFibreReceivingTestFunctional_apply, LinearEquiv.symm_apply_apply,
      complexFibreLineL2FiniteCoordinates_coe, complexFibreFiniteChartSynthesis_apply,
      inner_sum, complexFibreFrozenResidualReceivingMap] <;> rfl
  have he (s : ℝ) : (∑ j : P.frames, e j s) = ⟪emb v, E₀ s (emb a)⟫_ℂ := by
    simp only [e, F, f, complexFibreReceivingTestFunctional_apply, LinearEquiv.symm_apply_apply,
      complexFibreFrozenResidualOperatorTotal_apply, complexFibreLineL2FiniteCoordinates_coe,
      complexFibreFiniteChartSynthesis_apply, inner_sum, complexFibreFrozenResidualReceivingMap] <;> rfl
  have hd (s : ℝ) (hs : 0 < s) : (∑ j : P.frames, d j s) = ⟪ds v, DQ₀ s (emb a)⟫_ℂ := by
    rw [complexFibreFrozenHeatParametrixDerivativeOperator_apply C σ hSmooth L P A H hs,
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

end ArithCoh.Archimedean
