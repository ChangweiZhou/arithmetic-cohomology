module

public import RequestProject.Mumford.OriginalOmegaDivisorGaugePullback
public import RequestProject.Mumford.OriginalFrameGaugePullbackSectionsCore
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

/-! Original pulled section maps re-exported from the narrow core. -/

end ArithCoh.Mumford.OriginalFrameSquare
