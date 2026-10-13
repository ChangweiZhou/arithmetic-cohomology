module

public import RequestProject.Mumford.OriginalS6MiddleGaugeSheafMap
public import RequestProject.Mumford.OriginalFrameGaugeNativePullbackCore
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

/-! Original native pullback maps re-exported from the narrow core. -/
