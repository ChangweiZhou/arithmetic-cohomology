module

public import RequestProject.Archimedean.ComplexFibreReceivedLocalDefectColumns
public import RequestProject.Archimedean.ComplexFibreFrozenCorrectedCountedSemigroup

/-! The actual counted heat operator applied to a received local-defect
column is the analysis of the genuine original heat action. Its literal
spatial convolution formula retains every receiving coefficient. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance receivedLocalDefectHeatColumnsPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local instance receivedLocalDefectHeatColumnsIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "μ₀" => finiteChartPlaneMeasure P.frames
local notation "U" => finiteChartPlaneL2FromArray P.frames
local notation "V" => finiteChartPlaneL2ToArray P.frames
local notation "Co" => complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
local notation "R₀" => complexFibreFiniteChartSynthesis C σ hSmooth L P A H
local notation "M" => complexFibreFrozenChartMultiplier C σ hSmooth L P
local notation "Heat" => complexFibreIntegratedHeatReal C σ hSmooth L P A H
local notation "S" => complexFibreFrozenCorrectedCountedSchur C σ hSmooth L P A H
local notation "Hk" => complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P A H
local notation "τg" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H

theorem complexFibreFrozenCorrectedCountedSchur_coordinates
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τg)
    (v : ComplexFibreLineL2 C σ hSmooth L P A H) :
    (S t ht htτ).operator (U (Co v)) = U (Co (Heat t v)) := by
  rw [complexFibreFrozenCorrectedCountedSchur_eq_integratedHeat_comp
    C σ hSmooth L P A H ht htτ]
  change U (Co (Heat t (R₀ (M (V (U (Co v))))))) = _
  have hVU : V (U (Co v)) = Co v := by
    funext i
    exact finiteChartPlaneL2Slice_assemble P.frames (Co v) i
  rw [hVU, complexFibreFrozenChartMultiplier_coordinates,
    complexFibreFiniteChartSynthesis_coordinates]

variable (j : P.frames)
  (ψ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ))
  (hψ : ∀ z, ‖ψ z‖ ≤ 1)

local notation "R" => complexFibreFrozenResidualReceivingMap C σ hSmooth L P A H j
local notation "τl" => chartHeatLocalResidualResolventTime (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ
local notation "Fcol" => chartHeatLocalDefectColumn (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ
local notation "Fk" => complexFibreReceivedLocalDefectKernel C σ hSmooth L P A H j ψ
local notation "Fc" => complexFibreReceivedLocalDefectColumn C σ hSmooth L P A H j ψ hψ

theorem complexFibreReceivedLocalDefectHeatColumn_eq_counted
    {r s : ℝ} (hr : 0 < r) (hrτ : r ≤ τg) (hs : 0 < s) (hsτ : s ≤ τl) (y : ℂ) :
    U (Co (Heat r (R (Fcol s hs hsτ y)))) =
      (S r hr hrτ).operator (Fc s hs hsτ y) := by
  exact (complexFibreFrozenCorrectedCountedSchur_coordinates C σ hSmooth L P A H hr hrτ
    (R (Fcol s hs hsτ y))).symm

theorem complexFibreReceivedLocalDefectHeatColumn_ae_eq_integral
    {r s : ℝ} (hr : 0 < r) (hrτ : r ≤ τg) (hs : 0 < s) (hsτ : s ≤ τl) (y : ℂ) :
    (U (Co (Heat r (R (Fcol s hs hsτ y)))) : P.frames × ℂ → ℂ) =ᵐ[μ₀]
      fun x => ∫ z, Hk r x z * Fk s z y ∂μ₀ := by
  rw [complexFibreReceivedLocalDefectHeatColumn_eq_counted C σ hSmooth L P A H j ψ hψ
    hr hrτ hs hsτ y]
  refine (complexFibreFrozenCorrectedCountedSchur_ae_eq_integral C σ hSmooth L P A H
    r hr hrτ (Fc s hs hsτ y)).trans ?_
  exact Filter.Eventually.of_forall fun x => integral_congr_ae <| by
    filter_upwards [complexFibreReceivedLocalDefectColumn_ae_eq C σ hSmooth L P A H j ψ hψ
      s hs hsτ y] with z hz
    rw [hz]

end ArithCoh.Archimedean
