module

public import RequestProject.Mumford.OriginalOmegaDivisorGaugePullback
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

section GaugeLinearMaps

variable {Y : Scheme.{0}} {ι : Type}
  {V : ι → Y.Opens}
  (g h : ChartCocycle V)
  (v : ∀ i, Γ(Y, V i))
  (hv : ∀ i j,
    h.transition i j * resO inf_le_right (v j) =
      resO inf_le_left (v i) * g.transition i j)

/-- Multiply the i-th coordinate of a TRUE section of the g-chart
module by the actual local coefficient v_i. The defining cocycle
condition is used to PROVE that the new tuple is a true h-section. -/
def chartGaugeLinearMap (W : Y.Opens) :
    ChartSec V g W →ₗ[Γ(Y, W)] ChartSec V h W where
  toFun s := ⟨fun i => resO inf_le_right (v i) * s.1 i, by
    intro i j
    change
      resO (twoChart_le₁ (V i) (V j) W)
        (resO inf_le_right (v i) * s.1 i) =
      resO (twoChart_le₃ (V i) (V j) W) (h.transition i j) *
        resO (twoChart_le₂ (V i) (V j) W)
          (resO inf_le_right (v j) * s.1 j)
    have hvW := congrArg
      (resO (twoChart_le₃ (V i) (V j) W)) (hv i j)
    simp only [map_mul, resO_resO] at hvW
    simp only [map_mul, resO_resO]
    rw [s.compat i j]
    calc
      _ = (resO _ (v i) * resO _ (g.transition i j)) *
            resO _ (s.1 j) := by ring
      _ = (resO _ (h.transition i j) * resO _ (v j)) *
            resO _ (s.1 j) := by rw [← hvW]
      _ = _ := by ring⟩
  map_add' s t := by
    apply ChartSec.ext'
    intro i
    change
      resO inf_le_right (v i) * (s.1 i + t.1 i) =
      resO inf_le_right (v i) * s.1 i +
        resO inf_le_right (v i) * t.1 i
    ring
  map_smul' r s := by
    apply ChartSec.ext'
    intro i
    change
      resO inf_le_right (v i) *
        (resO inf_le_left r * s.1 i) =
      resO inf_le_left r *
        (resO inf_le_right (v i) * s.1 i)
    ring

/-- The new section map has precisely its declared ORIGINAL local
coordinate multiplier. It does not introduce a quotient determinant
scalar or rely on a Picard equality. -/
@[simp] theorem chartGaugeLinearMap_component (W : Y.Opens)
    (s : ChartSec V g W) (i : ι) :
    (chartGaugeLinearMap g h v hv W s).1 i =
      resO inf_le_right (v i) * s.1 i := rfl

end GaugeLinearMaps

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
