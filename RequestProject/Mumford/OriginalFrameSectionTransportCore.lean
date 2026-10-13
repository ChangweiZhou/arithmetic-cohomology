module

public import RequestProject.Mumford.OriginalFrameGaugeCore
public import RequestProject.RelativeCanonical.LineRepresentationCore
public import RequestProject.DRR.Divisor.H0LinearSectionsCore

/-! Exact original actual-frame geometry, isolated from broad S6 imports. -/
@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory
open ArithCoh.Curves ArithCoh.Geom ArithCoh.RelativeCanonical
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
    exact (appLinearEquiv φA W).apply_symm_apply _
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
      exact congrArg₂ (fun x y : Γ(X, W) => x * y)
        (lineTransition_res (A i) (B i) (U i) W le_rfl le_rfl hi).symm hb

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
