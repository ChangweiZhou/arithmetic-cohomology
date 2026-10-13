module

public import RequestProject.Mumford.OriginalOmegaDivisorGaugePullback
public import RequestProject.Mumford.OriginalChartGaugeLinearCore
public import RequestProject.ProjectiveTwists.PNTwistMultiplication

/-!
# Genuine section-tuple multiplication square under original frame gauge

This module closes the fixed-cover, SECTION-LEVEL part of the norm
multiplication naturality obligation. It DOES NOT assume a commuting
norm/determinant square.

For actual cocycles g,h on the same cover, a gauge v satisfying the
literal cocycle equation h_ij v_j = v_i g_ij sends the true compatible
section tuples for g to those for h. We first construct that real
linear map from the source's `ChartSec` submodule, not a formal
abstract map.

We then take the specific gauge produced by the two ORIGINAL
invertible-sheaf frames A,B and pulled back along an actual scheme
morphism f. The earlier `pullbackFrameGauge_cocycle` proves the
required input from original geometry. Its square produces the
corresponding true map between product-cocycle chart sections.
On ALL compatible section tuples s,t, these maps satisfy the
actual componentwise multiplication diagram

   gauge_{u²}( chartSecMul_B(s,t) )
      = chartSecMul_A( gauge_u(s), gauge_u(t) ).

This is an equality in a genuine module of global sections, not
merely equality of scalar coefficients or Picard classes. For the
original Cartier divisor, take f=E.ι and the existing omega frames.

Remaining independent problems: identify these chart-tuple maps with
`originalOmegaAtlasSectionChange` and the independently constructed
squared sheaf change under unrelated covers; compare actual S6
integral determinant ideals with localized finite exterior lines;
glue norm ratios globally; construct Mumford-13 and prove its orders.

SOURCE-ONLY candidate; NO Lean/Lake compilation or axiom audit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory
open ArithCoh.Geom ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor

namespace ArithCoh.Mumford.OriginalFrameSquare

/-! Generic gauge maps are re-exported from `OriginalChartGaugeLinearCore`. -/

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
    (pullbackFrameGauge_squared_cocycle f U A B) W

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
