module

public import RequestProject.Mumford.OriginalFrameGaugePullbackCore
public import RequestProject.Mumford.OriginalChartGaugeLinearCore
public import RequestProject.ProjectiveTwists.ChartSectionMultiplicationCore

/-! Actual original pulled-back chart sections and multiplication square. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory
open ArithCoh.Curves ArithCoh.Geom ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor
namespace ArithCoh.Mumford.OriginalFrameSquare

section ActualGeometricPullback

variable {X Y : Scheme.{0}} (f : Y ⟶ X)
  {F : X.Modules} {ι : Type}
  (U : ι → X.Opens)
  (A B : ∀ i, ModuleTrivialOn F (U i))

/-- The ACTUAL original omega chart change after geometric pullback,
now as a map on *whole compatible tuples*, not just one coordinate. -/
noncomputable def pullbackFrameChartGaugeMap (W : Y.Opens) :
    ChartSec (fun i => f ⁻¹ᵁ U i)
      (pullbackCocycle f (lineFrameCocycle U B)) W
      →ₗ[Γ(Y, W)]
    ChartSec (fun i => f ⁻¹ᵁ U i)
      (pullbackCocycle f (lineFrameCocycle U A)) W :=
  chartGaugeLinearMap
    (pullbackCocycle f (lineFrameCocycle U B))
    (pullbackCocycle f (lineFrameCocycle U A))
    (pullbackFrameGauge f U A B)
    (pullbackFrameGauge_cocycle f U A B) W

/-- The corresponding ACTUAL omega-squared product-cocycle section map
is induced by the SQUARE of the original geometric frame gauge.
No independent omega-squared trivialization is introduced. -/
noncomputable def pullbackFrameSquareChartGaugeMap (W : Y.Opens) :
    ChartSec (fun i => f ⁻¹ᵁ U i)
      (productChartCocycle
        (pullbackCocycle f (lineFrameCocycle U B))
        (pullbackCocycle f (lineFrameCocycle U B))) W
      →ₗ[Γ(Y, W)]
    ChartSec (fun i => f ⁻¹ᵁ U i)
      (productChartCocycle
        (pullbackCocycle f (lineFrameCocycle U A))
        (pullbackCocycle f (lineFrameCocycle U A))) W :=
  chartGaugeLinearMap
    (productChartCocycle
      (pullbackCocycle f (lineFrameCocycle U B))
      (pullbackCocycle f (lineFrameCocycle U B)))
    (productChartCocycle
      (pullbackCocycle f (lineFrameCocycle U A))
      (pullbackCocycle f (lineFrameCocycle U A)))
    (fun i => (pullbackFrameGauge f U A B i) ^ 2)
    (by
      intro i j
      simpa only [map_pow] using pullbackFrameGauge_squared_cocycle f U A B i j) W

/-- The TRUE, WHOLE-SECTION multiplication square under change of
original frame. Each multiplication is the repository's previously
constructed `Geom.chartSecMul` on genuine compatible chart sections.

The squared gauge is not postulated: it was obtained from the original
omega frame, pulled back by f, and proved to satisfy the product
cocycle. This is the fixed-cover B-linear multiplication diagram
needed for geometric finite-norm naturality. -/
theorem pullbackFrameChartGauge_mul
    (W : Y.Opens)
    (s t : ChartSec (fun i => f ⁻¹ᵁ U i)
      (pullbackCocycle f (lineFrameCocycle U B)) W) :
    pullbackFrameSquareChartGaugeMap f U A B W
      (chartSecMul (fun _ _ => rfl) s t) =
    chartSecMul (fun _ _ => rfl)
      (pullbackFrameChartGaugeMap f U A B W s)
      (pullbackFrameChartGaugeMap f U A B W t) := by
  apply ChartSec.ext'
  intro i
  change
    resO inf_le_right ((pullbackFrameGauge f U A B i) ^ 2) *
      (s.1 i * t.1 i) =
    (resO inf_le_right (pullbackFrameGauge f U A B i) * s.1 i) *
      (resO inf_le_right (pullbackFrameGauge f U A B i) * t.1 i)
  rw [map_pow]
  ring

end ActualGeometricPullback

end ArithCoh.Mumford.OriginalFrameSquare
