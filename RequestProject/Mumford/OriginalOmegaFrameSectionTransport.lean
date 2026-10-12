module

public import RequestProject.Mumford.OriginalOmegaFrameSquareCoherence
public import RequestProject.DRR.Divisor.AffineChartSections

/-!
# Actual frame-induced chart-section isomorphism and its product coefficient

The original one-line frame comparison is not merely a relation between
transition functions: the true sheaf isomorphisms
`lineFrameIso U A hU` and `lineFrameIso U B hU` construct an
honest isomorphism of chart MODULE SHEAVES on the same original curve.

Here we evaluate that isomorphism on actual global/local sections and
derive its exact coordinate formula using
`lineFrameMap_coordinates` and `lineTransition_apply`.
At every chart i, the map is multiplication by the forced original
frame gauge u_i, not by an arbitrary scalar.

The final theorem proves the same normalized coordinate identity for
a PAIR of actual chart sections.  The output is transformed by u_i²,
exactly matching the proven omega-squared cocycle. This is the
local-coordinate multiplication square that the global divisor norm
comparison must realize. The complete global norm and Mumford-13
isomorphisms are not asserted.

Source-only. NO Lean/Lake compilation or axiom audit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory
open ArithCoh.Geom ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor

namespace ArithCoh.Mumford.OriginalFrameSquare

variable {X : Scheme.{0}} {F : X.Modules} {ι : Type}
  (U : ι → X.Opens)
  (A B : ∀ i, ModuleTrivialOn F (U i))
  (hU : (⨆ i, U i) = ⊤)

/-- This *actual chart-sheaf map* goes from the B frame presentation
to the A frame presentation through the SAME original sheaf F.
It is induced by `lineFrameIso`; no chart scalar is chosen. -/
noncomputable def originalFrameChartSectionEquiv (W : X.Opens) :
    ChartSec U (lineFrameCocycle U B) W ≃ₗ[Γ(X, W)]
      ChartSec U (lineFrameCocycle U A) W :=
  appLinearEquiv
    ((lineFrameIso U B hU) ≪≫ (lineFrameIso U A hU).symm) W

/-- On actual original chart sections the forced local gauge is
exactly `A_i(B_i^{-1}(1))`.  The formula is proved from the two
literal original sheaf maps and their genuine local coordinates. -/
theorem originalFrameChartSectionEquiv_coordinate
    (W : X.Opens) (i : ι) (hi : W ≤ U i)
    (s : ChartSec U (lineFrameCocycle U B) W) :
    chartSections (lineFrameCocycle U A) i hi
      (originalFrameChartSectionEquiv U A B hU W s) =
    resO hi (frameGauge U A B i) *
      chartSections (lineFrameCocycle U B) i hi s := by
  let φA := lineFrameIso U A hU
  let φB := lineFrameIso U B hU
  have hsame :
      φA.hom.app W (originalFrameChartSectionEquiv U A B hU W s) =
        φB.hom.app W s := by
    change φA.hom.app W (φA.inv.app W (φB.hom.app W s)) =
      φB.hom.app W s
    rw [← Scheme.Modules.Hom.comp_app, φA.inv_hom_id]
    rfl
  have ha := lineFrameMap_coordinates U A hU i W hi
    (originalFrameChartSectionEquiv U A B hU W s)
  have hb := lineFrameMap_coordinates U B hU i W hi s
  calc
    chartSections (lineFrameCocycle U A) i hi
      (originalFrameChartSectionEquiv U A B hU W s) =
        (A i).e W hi (φA.hom.app W
          (originalFrameChartSectionEquiv U A B hU W s)) := ha.symm
    _ = (A i).e W hi (φB.hom.app W s) := by rw [hsame]
    _ = lineTransition (A i) (B i) W hi hi *
        (B i).e W hi (φB.hom.app W s) :=
      lineTransition_apply (A i) (B i) W hi hi (φB.hom.app W s)
    _ = resO hi (frameGauge U A B i) *
        chartSections (lineFrameCocycle U B) i hi s := by
      rw [← hb]
      change lineTransition (A i) (B i) W hi hi *
        chartSections (lineFrameCocycle U B) i hi s =
        resO hi (lineTransition (A i) (B i) (U i) le_rfl le_rfl) *
          chartSections (lineFrameCocycle U B) i hi s
      rw [lineTransition_res (A i) (B i)
        (U i) W le_rfl le_rfl hi]

/-- The true map between B- and A-chart sections changes
their PRODUCT by precisely the SQUARE of the same local frame unit,
and no other factor.  This is the chart-section endpoint required
for the local norm multiplication naturality test. -/
theorem originalFrameChartSectionEquiv_product_coordinate
    (W : X.Opens) (i : ι) (hi : W ≤ U i)
    (s t : ChartSec U (lineFrameCocycle U B) W) :
    chartSections (lineFrameCocycle U A) i hi
        (originalFrameChartSectionEquiv U A B hU W s) *
      chartSections (lineFrameCocycle U A) i hi
        (originalFrameChartSectionEquiv U A B hU W t) =
      (resO hi (frameGauge U A B i)) ^ 2 *
        (chartSections (lineFrameCocycle U B) i hi s *
          chartSections (lineFrameCocycle U B) i hi t) := by
  rw [originalFrameChartSectionEquiv_coordinate U A B hU W i hi s,
    originalFrameChartSectionEquiv_coordinate U A B hU W i hi t]
  ring

end ArithCoh.Mumford.OriginalFrameSquare
