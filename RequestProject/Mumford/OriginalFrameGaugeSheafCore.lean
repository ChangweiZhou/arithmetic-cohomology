module

public import RequestProject.Mumford.OriginalChartGaugeLinearCore
public import RequestProject.Mumford.OriginalFrameSectionTransportCore
public import RequestProject.DRR.Divisor.PullbackChartCore

/-! UNCOMPILED exact original actual frame-gauge sheaf map. -/
@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Curves ArithCoh.Geom ArithCoh.RelativeCanonical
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
  change resO (le_inf le_rfl le_rfl)
      (resO inf_le_right (u i) * (chartUnitFrame g i).1 i) =
    u i • chartSections h i le_rfl (chartUnitFrame h i)
  rw [map_mul, resO_resO, resO_refl]
  change u i * chartSections g i le_rfl (chartUnitFrame g i) =
    u i • chartSections h i le_rfl (chartUnitFrame h i)
  simp only [chartUnitFrame, LinearEquiv.apply_symm_apply, smul_eq_mul]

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
  apply chartModule_hom_ext (lineFrameCocycle U B) hU
  intro i
  rw [originalFrameChartGaugeSheafHom, chartGaugeSheafHom_chartUnitFrame]
  apply (chartSections (lineFrameCocycle U A) i le_rfl).injective
  rw [map_smul]
  change frameGauge U A B i •
      chartSections (lineFrameCocycle U A) i le_rfl
        (chartUnitFrame (lineFrameCocycle U A) i) =
    chartSections (lineFrameCocycle U A) i le_rfl
      (originalFrameChartSectionEquiv U A B hU (U i)
        (chartUnitFrame (lineFrameCocycle U B) i))
  rw [originalFrameChartSectionEquiv_coordinate]
  simp only [chartUnitFrame, LinearEquiv.apply_symm_apply, resO_refl, smul_eq_mul]

end OriginalGeometricFrameGauge

end ArithCoh.Mumford.OriginalS6Divisor
