module

public import RequestProject.Mumford.OriginalOmegaDivisorChartGaugeEquiv
public import RequestProject.Mumford.OriginalFrameGaugeSheafCore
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

/-! Original maps are re-exported from `OriginalFrameGaugeSheafCore`. -/
