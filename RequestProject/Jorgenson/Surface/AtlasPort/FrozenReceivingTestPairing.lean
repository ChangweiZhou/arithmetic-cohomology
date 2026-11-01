module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenReceivingColumns
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! New original-carrier scalar attachment of the actual Schur columns.
The genuine larger receiving cutoff is removed on each proved column support.
A fixed original smooth test then commutes with the Bochner integral through
its actual continuous inner-product functional. Fresh Lean validation is
required; the original weighted pairing and the column integral are not
assumed to agree. -/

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

/-- The actual original smooth test composed with the genuine receiving map. -/
def complexFibreReceivingTestFunctional (j : P.frames) : ChartL2 →L[ℂ] ℂ :=
  (innerSL ℂ (complexFibreLineL2Embedding 𝔛 P A H
    ((complexFibreLineEnergySectionEquiv 𝔛 P A H).symm f))).comp
      (complexFibreFrozenResidualReceivingMap 𝔛 P A H j)

theorem complexFibreReceivingTestFunctional_apply (j : P.frames) (u : ChartL2) :
    complexFibreReceivingTestFunctional 𝔛 P A H f j u =
      ⟪complexFibreLineL2Embedding 𝔛 P A H
          ((complexFibreLineEnergySectionEquiv 𝔛 P A H).symm f),
        complexFibreFrozenResidualReceivingMap 𝔛 P A H j u⟫_ℂ := rfl

/-- On a supported compact test, ζ cancels in the original completion. -/
theorem complexFibreReceivingTestFunctional_chartTest (j : P.frames)
    (u : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℂ))
    (hu : tsupport u ⊆ tsupport (complexFibrePartitionTargetCutoff 𝔛 P j)) :
    complexFibreReceivingTestFunctional 𝔛 P A H f j (chartTestL2 u) =
      complexFibreIntegratedLinePairing 𝔛 P A H f
        (complexFibreGlobalChartTestSection 𝔛 j.val u) := by
  rw [complexFibreReceivingTestFunctional_apply]
  change ⟪_, complexFibreGlobalChartL2Lift 𝔛 P A H j
    (complexFibrePartitionLargerTargetCutoff 𝔛 P j) (chartTestL2 u)⟫_ℂ = _
  rw [complexFibreGlobalChartL2Lift_largerCutoff 𝔛 P A H j u hu,
    complexFibreLineL2Embedding_inner]
  simp only [LinearEquiv.apply_symm_apply]

/-- Genuine column integrability implies integrability of its original test
pairing, through the actual bounded receiving functional. -/
theorem complexFibreReceivingTestFunctional_columns_integrable (j : P.frames)
    (q : ℂ → 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℂ))
    (w : ℂ → ℂ)
    (hq : ∀ y, tsupport (q y) ⊆
      tsupport (complexFibrePartitionTargetCutoff 𝔛 P j))
    (hi : Integrable (fun y : ℂ => w y • chartTestL2 (q y))) :
    Integrable (fun y : ℂ =>
      complexFibreIntegratedLinePairing 𝔛 P A H f
        (complexFibreGlobalChartTestSection 𝔛 j.val (q y)) * w y) := by
  apply ((complexFibreReceivingTestFunctional 𝔛 P A H f j).integrable_comp hi).congr
  exact Eventually.of_forall fun y => by
    dsimp only
    rw [map_smul, complexFibreReceivingTestFunctional_chartTest 𝔛 P A H f j (q y) (hq y)]
    simp only [smul_eq_mul, mul_comm]

/-- The actual original pairing commutes with an integrable column family. -/
theorem complexFibreReceivingTestFunctional_integral_columns (j : P.frames)
    (q : ℂ → 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℂ))
    (w : ℂ → ℂ)
    (hq : ∀ y, tsupport (q y) ⊆
      tsupport (complexFibrePartitionTargetCutoff 𝔛 P j))
    (hi : Integrable (fun y : ℂ => w y • chartTestL2 (q y))) :
    complexFibreReceivingTestFunctional 𝔛 P A H f j
        (∫ y : ℂ, w y • chartTestL2 (q y)) =
      ∫ y : ℂ, complexFibreIntegratedLinePairing 𝔛 P A H f
        (complexFibreGlobalChartTestSection 𝔛 j.val (q y)) * w y := by
  rw [← (complexFibreReceivingTestFunctional 𝔛 P A H f j).integral_comp_comm hi]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    dsimp only
    rw [map_smul, complexFibreReceivingTestFunctional_chartTest 𝔛 P A H f j (q y) (hq y)]
    simp only [smul_eq_mul, mul_comm]

/-- Scalar testing of the literal received frozen heat operator, for every
plane L2 input, is the source integral of the original smooth column pairing. -/
theorem complexFibreLocalFrozenHeatOperator_received_test (j : P.frames)
    {t : ℝ} (ht : 0 < t) (u : ChartL2) :
    ⟪complexFibreLineL2Embedding 𝔛 P A H
        ((complexFibreLineEnergySectionEquiv 𝔛 P A H).symm f),
      complexFibreFrozenResidualReceivingMap 𝔛 P A H j
        (complexFibreLocalFrozenHeatOperator 𝔛 P A j t u)⟫_ℂ =
      ∫ y : ℂ, complexFibreIntegratedLinePairing 𝔛 P A H f
        (complexFibreGlobalChartTestSection 𝔛 j.val
          (complexFibreFrozenHeatTestColumn 𝔛 P A H j t y)) * u y := by
  rw [complexFibreLocalFrozenHeatOperator_eq_integral_columns 𝔛 P A H j ht u]
  exact complexFibreReceivingTestFunctional_integral_columns 𝔛 P A H f j
    (complexFibreFrozenHeatTestColumn 𝔛 P A H j t) u
    (complexFibreFrozenHeatTestColumn_support 𝔛 P A H j t)
    (complexFibreFrozenHeatColumn_integrable 𝔛 P A H j ht u)

/-- The same exact attachment for the actual weighted residual operator. -/
theorem complexFibreLocalFrozenResidualOperator_received_test (j : P.frames)
    {t : ℝ} (ht : 0 < t) (u : ChartL2) :
    ⟪complexFibreLineL2Embedding 𝔛 P A H
        ((complexFibreLineEnergySectionEquiv 𝔛 P A H).symm f),
      complexFibreFrozenResidualReceivingMap 𝔛 P A H j
        (complexFibreLocalFrozenResidualOperator 𝔛 P A H j t ht u)⟫_ℂ =
      ∫ y : ℂ, complexFibreIntegratedLinePairing 𝔛 P A H f
        (complexFibreGlobalChartTestSection 𝔛 j.val
          (complexFibreFrozenResidualTestColumn 𝔛 P A H j t y)) * u y := by
  rw [complexFibreLocalFrozenResidualOperator_eq_integral_columns 𝔛 P A H j ht u]
  exact complexFibreReceivingTestFunctional_integral_columns 𝔛 P A H f j
    (complexFibreFrozenResidualTestColumn 𝔛 P A H j t) u
    (complexFibreFrozenResidualTestColumn_support 𝔛 P A H j ht)
    (complexFibreFrozenResidualColumn_integrable 𝔛 P A H j ht u)

end ArithCoh.Archimedean.AtlasPort