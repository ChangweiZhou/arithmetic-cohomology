module

public import RequestProject.Mumford.OriginalOmegaDivisorChartGaugeEquiv
public import RequestProject.Mumford.OriginalOmegaFrameSectionTransport
public import RequestProject.DRR.Divisor.PullbackChart

/-!
# G1.9 — ORIGINAL frame gauge as a genuine morphism of chart module sheaves

The older finite norm proof produces a SAME-COVER gauge on
whole chart-section modules. The original S6 atlas comparison,
however, comes from an isomorphism of the intrinsic sheaf.
To identify the two, we must compare morphisms on the
actual module sheaf, NOT just exterior determinant classes.

For cocycles g,h on the same cover U and true gauge sections u_i
satisfying h_ij*u_j = u_i*g_ij, the previously checked
`chartGaugeLinearMap` is defined on every open W by
  (u · s)_i := (u_i)|_(W∩U_i) * s_i.
This module constructs the ACTUAL `Scheme.Modules` sheaf map
with those components, proves its naturality under W'≤W and
its precise value on each native original `chartUnitFrame`.

For two ACTUAL frames A_i,B_i of one original line sheaf F,
the map from B-coordinates to A-coordinates is equal as a
SHEAF morphism to
   (lineFrameIso U B hU).hom ≫ (lineFrameIso U A hU).inv.
No arbitrary scalar or norm is part of this statement.

This gives the original-curve map needed for the middle
Cartier pullback square. To conclude that the previously
constructed original `pullbackFrameChartGaugeEquiv` on E
is the canonical original S6 atlas arrow still requires
the naturality of the native `pullbackChartIso` under
this REAL gauge sheaf morphism. The next module addresses
that exact adjunction comparison.

SOURCE-ONLY CANDIDATES; no Lean compilation/Lake/CI.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor
open ArithCoh.Mumford.OriginalFrameSquare

namespace ArithCoh.Mumford.OriginalS6Divisor

section ActualSheafGauge

variable {Y : Scheme.{0}} {ι : Type}
  {V : ι → Y.Opens}
  (g h : ChartCocycle V)
  (u : ∀ i, Γ(Y, V i))
  (hu : ∀ i j,
    h.transition i j * resO inf_le_right (u j) =
      resO inf_le_left (u i) * g.transition i j)

/-- Actual chart gauge changes commute with restriction of
REAL compatible sections, for every open W'≤W. -/
theorem chartGaugeLinearMap_res
    {W W' : Y.Opens} (hw : W' ≤ W)
    (s : ChartSec V g W) :
    chartRes hw (chartGaugeLinearMap g h u hu W s) =
      chartGaugeLinearMap g h u hu W' (chartRes hw s) := by
  apply ChartSec.ext'
  intro i
  change
    resO (inf_le_inf hw le_rfl)
      (resO inf_le_right (u i) * s.1 i) =
    resO inf_le_right (u i) *
      resO (inf_le_inf hw le_rfl) (s.1 i)
  simp only [map_mul, resO_resO]

/-- This is a TRUE module-SHEAF morphism on the original
scheme Y, not merely the map on Γ(Y,top). -/
noncomputable def chartGaugeSheafHom :
    chartModule V g ⟶ chartModule V h :=
  ⟨{ app := fun W => ModuleCat.ofHom (chartGaugeLinearMap g h u hu W.unop)
     naturality := fun {W W'} f => by
       ext s
       exact (chartGaugeLinearMap_res g h u hu f.unop.le s).symm }⟩

/-- The original sheaf map applies exactly the original
local gauge to every compatible chart section. -/
@[simp] theorem chartGaugeSheafHom_app
    (W : Y.Opens) (s : ChartSec V g W) :
    (chartGaugeSheafHom g h u hu).app W s =
      chartGaugeLinearMap g h u hu W s := rfl

/-- On the ORIGINAL chart frame e_i, the gauge sheaf map
has the EXACT coefficient u_i, no auxiliary unit.

This is the local-frame endpoint used by the native
pullback/pushforward adjunction. -/
theorem chartGaugeSheafHom_chartUnitFrame
    (i : ι) :
    (chartGaugeSheafHom g h u hu).app (V i)
      (chartUnitFrame g i) =
        u i • chartUnitFrame h i := by
  apply (chartSections h i le_rfl).injective
  change
    (chartSections h i le_rfl)
       (chartGaugeLinearMap g h u hu (V i)
         (chartUnitFrame g i)) =
     (chartSections h i le_rfl)
       (u i • chartUnitFrame h i)
  rw [map_smul]
  simp only [chartSections_apply, chartGaugeLinearMap_component,
    ChartSec.smul_apply, chartUnitFrame]
  simp [chartSections_chartUnitFrame]

end ActualSheafGauge

section OriginalGeometricFrameGauge

variable {X : Scheme.{0}} {F : X.Modules} {ι : Type}
  (U : ι → X.Opens)
  (A B : ∀ i, ModuleTrivialOn F (U i))
  (hU : (⨆ i, U i) = ⊤)

/-- Native original geometric B→A frame change as a
morphism of actual chart-module SHEAVES.
Its gauge elements come from the original frame maps. -/
noncomputable def originalFrameChartGaugeSheafHom :
    chartModule U (lineFrameCocycle U B) ⟶
      chartModule U (lineFrameCocycle U A) :=
  chartGaugeSheafHom (lineFrameCocycle U B)
    (lineFrameCocycle U A) (frameGauge U A B)
    (frameGauge_cocycle U A B)

/-- This gauge sheaf morphism is EXACTLY the native
original lineFrameIso map through the SAME sheaf F,
and therefore no arbitrary scalar appears in its
intrinsic geometric normalization. -/
theorem originalFrameChartGaugeSheafHom_eq_intrinsic :
    originalFrameChartGaugeSheafHom U A B =
      (lineFrameIso U B hU).hom ≫
        (lineFrameIso U A hU).inv := by
  ext W s
  apply ChartSec.ext'
  intro i
  let Z : X.Opens := W ⊓ U i
  have hs := originalFrameChartSectionEquiv_coordinate
    U A B hU Z i inf_le_right (chartRes inf_le_left s)
  have hrest :
      ((lineFrameIso U B hU).hom ≫
        (lineFrameIso U A hU).inv).app Z
          (chartRes inf_le_left s) =
      chartRes inf_le_left
        (((lineFrameIso U B hU).hom ≫
          (lineFrameIso U A hU).inv).app W s) := by
    rw [app_moduleRes]
  simp only [chartSections_apply, chartRes_apply,
    resO_resO, resO_refl] at hs
  rw [hrest] at hs
  change resO inf_le_right (frameGauge U A B i) * s.1 i =
      (((lineFrameIso U B hU).hom ≫
        (lineFrameIso U A hU).inv).app W s).1 i
  exact hs

end OriginalGeometricFrameGauge

end ArithCoh.Mumford.OriginalS6Divisor
