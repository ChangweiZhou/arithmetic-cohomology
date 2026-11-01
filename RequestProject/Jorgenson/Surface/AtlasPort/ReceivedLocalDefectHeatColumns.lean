module

public import RequestProject.Jorgenson.Surface.AtlasPort.ReceivedLocalDefectColumns
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenCorrectedCountedSemigroup

/-! The actual counted heat operator applied to a received local-defect
column is the analysis of the genuine original heat action. Its literal
spatial convolution formula retains every receiving coefficient. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

local instance receivedLocalDefectHeatColumnsIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "μ₀" => finiteChartPlaneMeasure P.frames
local notation "U" => finiteChartPlaneL2FromArray P.frames
local notation "V" => finiteChartPlaneL2ToArray P.frames
local notation "Co" => complexFibreLineL2FiniteCoordinates 𝔛 P A H
local notation "R₀" => complexFibreFiniteChartSynthesis 𝔛 P A H
local notation "M" => complexFibreFrozenChartMultiplier 𝔛 P
local notation "Heat" => complexFibreIntegratedHeatReal 𝔛 P A H
local notation "S" => complexFibreFrozenCorrectedCountedSchur 𝔛 P A H
local notation "Hk" => complexFibreFrozenCorrectedCountedKernel 𝔛 P A H
local notation "τg" => complexFibreFrozenResidualResolventTime 𝔛 P A H

theorem complexFibreFrozenCorrectedCountedSchur_coordinates
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τg)
    (v : ComplexFibreLineL2 𝔛 P A H) :
    (S t ht htτ).operator (U (Co v)) = U (Co (Heat t v)) := by
  rw [complexFibreFrozenCorrectedCountedSchur_eq_integratedHeat_comp
    𝔛 P A H ht htτ]
  change U (Co (Heat t (R₀ (M (V (U (Co v))))))) = _
  have hVU : V (U (Co v)) = Co v := by
    funext i
    exact finiteChartPlaneL2Slice_assemble P.frames (Co v) i
  rw [hVU, complexFibreFrozenChartMultiplier_coordinates,
    complexFibreFiniteChartSynthesis_coordinates]

variable (j : P.frames)
  (ψ : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℝ))
  (hψ : ∀ z, ‖ψ z‖ ≤ 1)

local notation "R" => complexFibreFrozenResidualReceivingMap 𝔛 P A H j
local notation "τl" => chartHeatLocalResidualResolventTime (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ
local notation "Fcol" => chartHeatLocalDefectColumn (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ
local notation "Fk" => complexFibreReceivedLocalDefectKernel 𝔛 P A H j ψ
local notation "Fc" => complexFibreReceivedLocalDefectColumn 𝔛 P A H j ψ hψ

theorem complexFibreReceivedLocalDefectHeatColumn_eq_counted
    {r s : ℝ} (hr : 0 < r) (hrτ : r ≤ τg) (hs : 0 < s) (hsτ : s ≤ τl) (y : ℂ) :
    U (Co (Heat r (R (Fcol s hs hsτ y)))) =
      (S r hr hrτ).operator (Fc s hs hsτ y) := by
  exact (complexFibreFrozenCorrectedCountedSchur_coordinates 𝔛 P A H hr hrτ
    (R (Fcol s hs hsτ y))).symm

theorem complexFibreReceivedLocalDefectHeatColumn_ae_eq_integral
    {r s : ℝ} (hr : 0 < r) (hrτ : r ≤ τg) (hs : 0 < s) (hsτ : s ≤ τl) (y : ℂ) :
    (U (Co (Heat r (R (Fcol s hs hsτ y)))) : P.frames × ℂ → ℂ) =ᵐ[μ₀]
      fun x => ∫ z, Hk r x z * Fk s z y ∂μ₀ := by
  rw [complexFibreReceivedLocalDefectHeatColumn_eq_counted 𝔛 P A H j ψ hψ
    hr hrτ hs hsτ y]
  refine (complexFibreFrozenCorrectedCountedSchur_ae_eq_integral 𝔛 P A H
    r hr hrτ (Fc s hs hsτ y)).trans ?_
  exact Filter.Eventually.of_forall fun x => integral_congr_ae <| by
    filter_upwards [complexFibreReceivedLocalDefectColumn_ae_eq 𝔛 P A H j ψ hψ
      s hs hsτ y] with z hz
    rw [hz]

end ArithCoh.Archimedean.AtlasPort