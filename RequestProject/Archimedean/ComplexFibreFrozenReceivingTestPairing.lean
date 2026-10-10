module

public import RequestProject.Archimedean.ComplexFibreFrozenReceivingColumns
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! New original-carrier scalar attachment of the actual Schur columns.
The genuine larger receiving cutoff is removed on each proved column support.
A fixed original smooth test then commutes with the Bochner integral through
its actual continuous inner-product functional. Fresh Lean validation is
required; the original weighted pairing and the column integral are not
assumed to agree. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenReceivingTestPairingPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)

/-- The actual original smooth test composed with the genuine receiving map. -/
def complexFibreReceivingTestFunctional (j : P.frames) : ChartL2 →L[ℂ] ℂ :=
  (innerSL ℂ (complexFibreLineL2Embedding C σ hSmooth L P A H
    ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm f))).comp
      (complexFibreFrozenResidualReceivingMap C σ hSmooth L P A H j)

theorem complexFibreReceivingTestFunctional_apply (j : P.frames) (u : ChartL2) :
    complexFibreReceivingTestFunctional C σ hSmooth L P A H f j u =
      ⟪complexFibreLineL2Embedding C σ hSmooth L P A H
          ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm f),
        complexFibreFrozenResidualReceivingMap C σ hSmooth L P A H j u⟫_ℂ := rfl

/-- On a supported compact test, ζ cancels in the original completion. -/
theorem complexFibreReceivingTestFunctional_chartTest (j : P.frames)
    (u : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℂ))
    (hu : tsupport u ⊆ tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P j)) :
    complexFibreReceivingTestFunctional C σ hSmooth L P A H f j (chartTestL2 u) =
      complexFibreIntegratedLinePairing C σ hSmooth L P A H f
        (complexFibreGlobalChartTestSection C σ hSmooth L j.val u) := by
  rw [complexFibreReceivingTestFunctional_apply]
  change ⟪_, complexFibreGlobalChartL2Lift C σ hSmooth L P A H j
    (complexFibrePartitionLargerTargetCutoff C σ hSmooth L P j) (chartTestL2 u)⟫_ℂ = _
  rw [complexFibreGlobalChartL2Lift_largerCutoff C σ hSmooth L P A H j u hu,
    complexFibreLineL2Embedding_inner]
  simp only [LinearEquiv.apply_symm_apply]

/-- Genuine column integrability implies integrability of its original test
pairing, through the actual bounded receiving functional. -/
theorem complexFibreReceivingTestFunctional_columns_integrable (j : P.frames)
    (q : ℂ → 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℂ))
    (w : ℂ → ℂ)
    (hq : ∀ y, tsupport (q y) ⊆
      tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P j))
    (hi : Integrable (fun y : ℂ => w y • chartTestL2 (q y))) :
    Integrable (fun y : ℂ =>
      complexFibreIntegratedLinePairing C σ hSmooth L P A H f
        (complexFibreGlobalChartTestSection C σ hSmooth L j.val (q y)) * w y) := by
  apply ((complexFibreReceivingTestFunctional C σ hSmooth L P A H f j).integrable_comp hi).congr
  exact Eventually.of_forall fun y => by
    dsimp only
    rw [map_smul, complexFibreReceivingTestFunctional_chartTest C σ hSmooth L P A H f j (q y) (hq y)]
    simp only [smul_eq_mul, mul_comm]

/-- The actual original pairing commutes with an integrable column family. -/
theorem complexFibreReceivingTestFunctional_integral_columns (j : P.frames)
    (q : ℂ → 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℂ))
    (w : ℂ → ℂ)
    (hq : ∀ y, tsupport (q y) ⊆
      tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P j))
    (hi : Integrable (fun y : ℂ => w y • chartTestL2 (q y))) :
    complexFibreReceivingTestFunctional C σ hSmooth L P A H f j
        (∫ y : ℂ, w y • chartTestL2 (q y)) =
      ∫ y : ℂ, complexFibreIntegratedLinePairing C σ hSmooth L P A H f
        (complexFibreGlobalChartTestSection C σ hSmooth L j.val (q y)) * w y := by
  rw [← (complexFibreReceivingTestFunctional C σ hSmooth L P A H f j).integral_comp_comm hi]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    dsimp only
    rw [map_smul, complexFibreReceivingTestFunctional_chartTest C σ hSmooth L P A H f j (q y) (hq y)]
    simp only [smul_eq_mul, mul_comm]

/-- Scalar testing of the literal received frozen heat operator, for every
plane L2 input, is the source integral of the original smooth column pairing. -/
theorem complexFibreLocalFrozenHeatOperator_received_test (j : P.frames)
    {t : ℝ} (ht : 0 < t) (u : ChartL2) :
    ⟪complexFibreLineL2Embedding C σ hSmooth L P A H
        ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm f),
      complexFibreFrozenResidualReceivingMap C σ hSmooth L P A H j
        (complexFibreLocalFrozenHeatOperator C σ hSmooth L P A j t u)⟫_ℂ =
      ∫ y : ℂ, complexFibreIntegratedLinePairing C σ hSmooth L P A H f
        (complexFibreGlobalChartTestSection C σ hSmooth L j.val
          (complexFibreFrozenHeatTestColumn C σ hSmooth L P A H j t y)) * u y := by
  rw [complexFibreLocalFrozenHeatOperator_eq_integral_columns C σ hSmooth L P A H j ht u]
  exact complexFibreReceivingTestFunctional_integral_columns C σ hSmooth L P A H f j
    (complexFibreFrozenHeatTestColumn C σ hSmooth L P A H j t) u
    (complexFibreFrozenHeatTestColumn_support C σ hSmooth L P A H j t)
    (complexFibreFrozenHeatColumn_integrable C σ hSmooth L P A H j ht u)

/-- The same exact attachment for the actual weighted residual operator. -/
theorem complexFibreLocalFrozenResidualOperator_received_test (j : P.frames)
    {t : ℝ} (ht : 0 < t) (u : ChartL2) :
    ⟪complexFibreLineL2Embedding C σ hSmooth L P A H
        ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm f),
      complexFibreFrozenResidualReceivingMap C σ hSmooth L P A H j
        (complexFibreLocalFrozenResidualOperator C σ hSmooth L P A H j t ht u)⟫_ℂ =
      ∫ y : ℂ, complexFibreIntegratedLinePairing C σ hSmooth L P A H f
        (complexFibreGlobalChartTestSection C σ hSmooth L j.val
          (complexFibreFrozenResidualTestColumn C σ hSmooth L P A H j t y)) * u y := by
  rw [complexFibreLocalFrozenResidualOperator_eq_integral_columns C σ hSmooth L P A H j ht u]
  exact complexFibreReceivingTestFunctional_integral_columns C σ hSmooth L P A H f j
    (complexFibreFrozenResidualTestColumn C σ hSmooth L P A H j t) u
    (complexFibreFrozenResidualTestColumn_support C σ hSmooth L P A H j ht)
    (complexFibreFrozenResidualColumn_integrable C σ hSmooth L P A H j ht u)

end ArithCoh.Archimedean
