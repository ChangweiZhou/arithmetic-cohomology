module

public import RequestProject.Mumford.OriginalS6MiddleGaugeSheafMap
public import RequestProject.Mumford.OriginalS6NativePullbackChartRefinementSquare

/-!
# G1.9 — native pullbackChartIso is natural under ORIGINAL frame gauge

The middle atlas-change arrow is not a cover restriction: it is
a change of ACTUAL trivializing frame A_i ↔ B_i of the SAME
original omega sheaf on an unchanged cover U.

Earlier modules constructed:
* `originalFrameChartGaugeSheafHom U A B`, the genuine map
  from B-chart sheaf to A-chart sheaf, proved to equal the
  original intrinsic `lineFrameIso(U,B);lineFrameIso(U,A)^-1`;
* its ACTUAL coefficient formula `frameGauge U A B i`;
* `pullbackFrameChartGaugeMap`, built with original
  pulled-back gauge `f.app(U_i)(frameGauge_i)`;
* the NATIVE original `pullbackChartIso`, defined by the
  genuine module-sheaf pullback/pushforward adjunction and
  the canonical chartUnitFrame images.

This file proves the exact SAME-COVER naturality square,
NOT a norm-line comparison or a selected geometric scalar:

  pullbackChartIso(B); gauge_Y(B→A)
     = f^*(gauge_X(B→A)); pullbackChartIso(A).

First, form the actual gauge sheaf morphism on Y and
prove the equality of the TWO original pushforward
adjoints by `chartModule_hom_ext`: both maps take each
actual B-chartUnitFrame to

  f.app(U_i)(frameGauge U A B i) • pulledA_chartUnitFrame_i.

There is no missing factor. The native adjunction then
transposes that equality into the required map of ACTUAL
O_Y-module sheaves.

The result is for arbitrary f:Y→X, so it attaches to
the original Cartier immersion E.ι without extra rank,
flatness, or generic-fibre assumptions.

Remaining G1.9: specialize to the ORIGINAL S6 canonical
Cartier atlas sheaf iso for omega and its actual tensor
square, then compare the real B_v-section frame maps and
compose the three positive norm squares.

SOURCE-ONLY CANDIDATE; no Lean/Lake compilation or CI.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor
open ArithCoh.Mumford.OriginalFrameSquare

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {X Y : Scheme.{0}} (f : Y ⟶ X)
  {F : X.Modules} {ι : Type}
  (U : ι → X.Opens)
  (A B : ∀ i, ModuleTrivialOn F (U i))
  (hU : (⨆ i, U i) = ⊤)

/-- The ACTUAL change-of-frame sheaf morphism on the target Y,
defined directly from the same original gauge after applying
the original structure-sheaf map f.app. -/
noncomputable def originalPulledFrameGaugeSheafHom :
    chartModule (fun i => f ⁻¹ᵁ U i)
      (pullbackCocycle f (lineFrameCocycle U B)) ⟶
    chartModule (fun i => f ⁻¹ᵁ U i)
      (pullbackCocycle f (lineFrameCocycle U A)) :=
  chartGaugeSheafHom
    (pullbackCocycle f (lineFrameCocycle U B))
    (pullbackCocycle f (lineFrameCocycle U A))
    (pullbackFrameGauge f U A B)
    (pullbackFrameGauge_cocycle f U A B)

/-- The actual target gauge sheaf map agrees with the
already constructed SAME original `pullbackFrameChartGaugeMap`
on every open W, including the original finite Cartier E.
No new gauge is inserted. -/
theorem originalPulledFrameGaugeSheafHom_app
    (W : Y.Opens)
    (s : ChartSec (fun i => f ⁻¹ᵁ U i)
      (pullbackCocycle f (lineFrameCocycle U B)) W) :
    (originalPulledFrameGaugeSheafHom f U A B).app W s =
      pullbackFrameChartGaugeMap f U A B W s := rfl

/-- The key ORIGINAL pushforward-adjunction equality,
proved by checking the SAME target f^#(u_i) coefficient
on EVERY native chartUnitFrame. This is the actual
frame calculation missing from previous refinement proofs. -/
theorem originalPullbackChartAdj_frameGauge_natural :
    (pullbackChartAdj f (lineFrameCocycle U B) hU) ≫
      (Scheme.Modules.pushforward f).map
        (originalPulledFrameGaugeSheafHom f U A B) =
    (originalFrameChartGaugeSheafHom U A B) ≫
      (pullbackChartAdj f (lineFrameCocycle U A) hU) := by
  let gB := lineFrameCocycle U B
  let gA := lineFrameCocycle U A
  let rhoX := originalFrameChartGaugeSheafHom U A B
  let rhoY := originalPulledFrameGaugeSheafHom f U A B
  apply chartModule_hom_ext gB hU
  intro i
  have hb :
      (pullbackChartAdj f gB hU).app (U i)
        (chartUnitFrame gB i) =
      chartUnitFrame (pullbackCocycle f gB) i :=
    chartMap_app_chartUnitFrame U gB
      ((Scheme.Modules.pushforward f).obj
        (chartModule (fun j => f ⁻¹ᵁ U j)
          (pullbackCocycle f gB)))
      hU (fun j => chartUnitFrame (pullbackCocycle f gB) j)
      (pushforwardFrame_compat f gB) i
  have ha :
      (pullbackChartAdj f gA hU).app (U i)
        (chartUnitFrame gA i) =
      chartUnitFrame (pullbackCocycle f gA) i :=
    chartMap_app_chartUnitFrame U gA
      ((Scheme.Modules.pushforward f).obj
        (chartModule (fun j => f ⁻¹ᵁ U j)
          (pullbackCocycle f gA)))
      hU (fun j => chartUnitFrame (pullbackCocycle f gA) j)
      (pushforwardFrame_compat f gA) i
  have hx :
      rhoX.app (U i) (chartUnitFrame gB i) =
        frameGauge U A B i • chartUnitFrame gA i :=
    chartGaugeSheafHom_chartUnitFrame gB gA
      (frameGauge U A B) (frameGauge_cocycle U A B) i
  have hy :
      rhoY.app (f ⁻¹ᵁ U i)
        (chartUnitFrame (pullbackCocycle f gB) i) =
        pullbackFrameGauge f U A B i •
          chartUnitFrame (pullbackCocycle f gA) i :=
    chartGaugeSheafHom_chartUnitFrame
      (pullbackCocycle f gB) (pullbackCocycle f gA)
      (pullbackFrameGauge f U A B)
      (pullbackFrameGauge_cocycle f U A B) i
  change
    rhoY.app (f ⁻¹ᵁ U i)
      ((pullbackChartAdj f gB hU).app (U i)
        (chartUnitFrame gB i)) =
    (pullbackChartAdj f gA hU).app (U i)
      (rhoX.app (U i) (chartUnitFrame gB i))
  rw [hb, hx, hy, Scheme.Modules.Hom.app_smul, ha]
  rfl

/-- **G1.9 original canonical middle gauge naturality.**
The TRUE native pulled-back original chart sheaf maps commute
with the FORCED original frame gauge, at every original
scheme morphism f, with the exact original scalar f^# u_i.

This is an equality in the category of actual module
sheaves on Y and does not postulate an exterior norm map. -/
theorem originalPullbackChartIso_frameGauge_natural :
    (pullbackChartIso f (lineFrameCocycle U B) hU).hom ≫
      originalPulledFrameGaugeSheafHom f U A B =
    (Scheme.Modules.pullback f).map
      (originalFrameChartGaugeSheafHom U A B) ≫
      (pullbackChartIso f (lineFrameCocycle U A) hU).hom := by
  let J := Scheme.Modules.pullbackPushforwardAdjunction f
  apply (J.homEquiv _ _).injective
  change (J.homEquiv _ _)
      ((pullbackChartHom f (lineFrameCocycle U B) hU) ≫
        originalPulledFrameGaugeSheafHom f U A B) =
    (J.homEquiv _ _)
      ((Scheme.Modules.pullback f).map
        (originalFrameChartGaugeSheafHom U A B) ≫
          pullbackChartHom f (lineFrameCocycle U A) hU)
  rw [J.homEquiv_naturality_right,
      J.homEquiv_naturality_left]
  exact originalPullbackChartAdj_frameGauge_natural f U A B hU

end ArithCoh.Mumford.OriginalS6Divisor
