module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenReceivingTestPairing
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenIntegratedColumnPairing

/-! Fresh original-carrier attachment of the compact-input integrated equation.
The heat and residual scalar terms are the genuine received Schur operators.
The initial coefficient remains the actual ψ³ multiplier. The form term is
still the source integral of genuine original smooth dbar pairings; its graph
attachment is a subsequent producer, not an assumption in this identity. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory Filter

open scoped ContDiff Distributions Topology InnerProductSpace

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
  (j : P.frames)

local notation "ψ" => complexFibrePartitionTargetCutoff 𝔛 P j
local notation "θ" => chartRealCutoffSquare ψ
local notation "F" => complexFibreReceivingTestFunctional 𝔛 P A H f j

/-- The actual received heat operator agrees with the smooth source-column
scalar used in the already proved original integrated equation. -/
theorem complexFibreReceivingTestFunctional_localHeat_chartTest
    (u : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℂ))
    {t : ℝ} (ht : 0 < t) :
    F (complexFibreLocalFrozenHeatOperator 𝔛 P A j t (chartTestL2 u)) =
      complexFibreFrozenChartHeatTestScalar 𝔛 P A H f j.val θ ψ u t := by
  rw [complexFibreReceivingTestFunctional_apply,
    complexFibreLocalFrozenHeatOperator_received_test 𝔛 P A H f j ht]
  apply integral_congr_ae
  filter_upwards [coeFn_chartTestL2 u] with y hy
  change _ * (chartTestL2 u : ℂ → ℂ) y = _ * u y
  rw [hy, complexFibreFrozenHeatTestColumn]

/-- The actual received residual operator has the matching source-column
scalar, including its true area-line density normalization. -/
theorem complexFibreReceivingTestFunctional_localResidual_chartTest
    (u : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℂ))
    {t : ℝ} (ht : 0 < t) :
    F (complexFibreLocalFrozenResidualOperator 𝔛 P A H j t ht (chartTestL2 u)) =
      complexFibreFrozenChartResidualTestScalar 𝔛 P A H f j.val θ ψ u t := by
  rw [complexFibreReceivingTestFunctional_apply,
    complexFibreLocalFrozenResidualOperator_received_test 𝔛 P A H f j ht]
  apply integral_congr_ae
  filter_upwards [coeFn_chartTestL2 u] with y hy
  change _ * (chartTestL2 u : ℂ → ℂ) y = _ * u y
  rw [hy, complexFibreFrozenResidualTestColumn]

/-- The integrated original smooth-test equation now attached to the literal
received heat and residual operators, for every compact smooth plane input. -/
theorem complexFibreLocalFrozenHeatOperator_integrated_received_test
    (u : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℂ))
    {t : ℝ} (ht : 0 < t) :
    F (complexFibreLocalFrozenHeatOperator 𝔛 P A j t (chartTestL2 u)) =
      F (chartTestL2 (chartSourceFrozenInitialTest θ ψ u)) +
      ∫ s in (0 : ℝ)..t,
        (if hs : 0 < s then
          F (complexFibreLocalFrozenResidualOperator 𝔛 P A H j s hs (chartTestL2 u))
        else 0) -
        complexFibreFrozenChartFormTestScalar 𝔛 P A H f j.val θ ψ u s := by
  have hζ : ∀ z ∈ tsupport θ,
      (complexFibrePartitionLargerTargetCutoff 𝔛 P j : ℂ → ℝ)
        =ᶠ[𝓝 z] fun _ => 1 := by
    intro z hz
    exact (complexFibrePartitionLargerTargetCutoff_eq_one_nhds 𝔛 P j).filter_mono
      (nhds_le_nhdsSet (chartRealCutoffSquare_support ψ hz))
  have hinit : tsupport (chartSourceFrozenInitialTest θ ψ u) ⊆ tsupport ψ :=
    (chartSourceFrozenInitialTest_support θ ψ u).trans (chartRealCutoffSquare_support ψ)
  rw [complexFibreReceivingTestFunctional_localHeat_chartTest 𝔛 P A H f j u ht,
    complexFibreReceivingTestFunctional_chartTest 𝔛 P A H f j _ hinit]
  rw [complexFibreFrozenChart_integrated_column_test_equation 𝔛 P A H f j.val θ ψ u
    (complexFibrePartitionTargetCutoffSquare_norm_le 𝔛 P j)
    (complexFibrePartitionTargetCutoff_norm_le 𝔛 P j)
    (complexFibrePartitionLargerTargetCutoff 𝔛 P j) hζ ht]
  congr 1
  apply intervalIntegral.integral_congr_ae
  exact Eventually.of_forall fun s hs => by
    rw [uIoc_of_le ht.le] at hs
    rw [dif_pos hs.1,
      complexFibreReceivingTestFunctional_localResidual_chartTest 𝔛 P A H f j u hs.1]

end ArithCoh.Archimedean.AtlasPort