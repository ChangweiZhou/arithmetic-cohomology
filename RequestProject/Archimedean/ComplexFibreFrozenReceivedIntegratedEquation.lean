module

public import RequestProject.Archimedean.ComplexFibreFrozenReceivingTestPairing
public import RequestProject.Archimedean.ComplexFibreFrozenIntegratedColumnPairing

/-! Fresh original-carrier attachment of the compact-input integrated equation.
The heat and residual scalar terms are the genuine received Schur operators.
The initial coefficient remains the actual ψ³ multiplier. The form term is
still the source integral of genuine original smooth dbar pairings; its graph
attachment is a subsequent producer, not an assumption in this identity. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenReceivedIntegratedPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
  (j : P.frames)

local notation "ψ" => complexFibrePartitionTargetCutoff C σ hSmooth L P j
local notation "θ" => chartRealCutoffSquare ψ
local notation "F" => complexFibreReceivingTestFunctional C σ hSmooth L P A H f j

/-- The actual received heat operator agrees with the smooth source-column
scalar used in the already proved original integrated equation. -/
theorem complexFibreReceivingTestFunctional_localHeat_chartTest
    (u : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℂ))
    {t : ℝ} (ht : 0 < t) :
    F (complexFibreLocalFrozenHeatOperator C σ hSmooth L P A j t (chartTestL2 u)) =
      complexFibreFrozenChartHeatTestScalar C σ hSmooth L P A H f j.val θ ψ u t := by
  rw [complexFibreReceivingTestFunctional_apply,
    complexFibreLocalFrozenHeatOperator_received_test C σ hSmooth L P A H f j ht]
  apply integral_congr_ae
  filter_upwards [coeFn_chartTestL2 u] with y hy
  change _ * (chartTestL2 u : ℂ → ℂ) y = _ * u y
  rw [hy, complexFibreFrozenHeatTestColumn]

/-- The actual received residual operator has the matching source-column
scalar, including its true area-line density normalization. -/
theorem complexFibreReceivingTestFunctional_localResidual_chartTest
    (u : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℂ))
    {t : ℝ} (ht : 0 < t) :
    F (complexFibreLocalFrozenResidualOperator C σ hSmooth L P A H j t ht (chartTestL2 u)) =
      complexFibreFrozenChartResidualTestScalar C σ hSmooth L P A H f j.val θ ψ u t := by
  rw [complexFibreReceivingTestFunctional_apply,
    complexFibreLocalFrozenResidualOperator_received_test C σ hSmooth L P A H f j ht]
  apply integral_congr_ae
  filter_upwards [coeFn_chartTestL2 u] with y hy
  change _ * (chartTestL2 u : ℂ → ℂ) y = _ * u y
  rw [hy, complexFibreFrozenResidualTestColumn]

/-- The integrated original smooth-test equation now attached to the literal
received heat and residual operators, for every compact smooth plane input. -/
theorem complexFibreLocalFrozenHeatOperator_integrated_received_test
    (u : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℂ))
    {t : ℝ} (ht : 0 < t) :
    F (complexFibreLocalFrozenHeatOperator C σ hSmooth L P A j t (chartTestL2 u)) =
      F (chartTestL2 (chartSourceFrozenInitialTest θ ψ u)) +
      ∫ s in (0 : ℝ)..t,
        (if hs : 0 < s then
          F (complexFibreLocalFrozenResidualOperator C σ hSmooth L P A H j s hs (chartTestL2 u))
        else 0) -
        complexFibreFrozenChartFormTestScalar C σ hSmooth L P A H f j.val θ ψ u s := by
  have hζ : ∀ z ∈ tsupport θ,
      (complexFibrePartitionLargerTargetCutoff C σ hSmooth L P j : ℂ → ℝ)
        =ᶠ[𝓝 z] fun _ => 1 := by
    intro z hz
    exact (complexFibrePartitionLargerTargetCutoff_eq_one_nhds C σ hSmooth L P j).filter_mono
      (nhds_le_nhdsSet (chartRealCutoffSquare_support ψ hz))
  have hinit : tsupport (chartSourceFrozenInitialTest θ ψ u) ⊆ tsupport ψ :=
    (chartSourceFrozenInitialTest_support θ ψ u).trans (chartRealCutoffSquare_support ψ)
  rw [complexFibreReceivingTestFunctional_localHeat_chartTest C σ hSmooth L P A H f j u ht,
    complexFibreReceivingTestFunctional_chartTest C σ hSmooth L P A H f j _ hinit]
  rw [complexFibreFrozenChart_integrated_column_test_equation C σ hSmooth L P A H f j.val θ ψ u
    (complexFibrePartitionTargetCutoffSquare_norm_le C σ hSmooth L P j)
    (complexFibrePartitionTargetCutoff_norm_le C σ hSmooth L P j)
    (complexFibrePartitionLargerTargetCutoff C σ hSmooth L P j) hζ ht]
  congr 1
  apply intervalIntegral.integral_congr_ae
  exact Eventually.of_forall fun s hs => by
    rw [uIoc_of_le ht.le] at hs
    rw [dif_pos hs.1,
      complexFibreReceivingTestFunctional_localResidual_chartTest C σ hSmooth L P A H f j u hs.1]

end ArithCoh.Archimedean
