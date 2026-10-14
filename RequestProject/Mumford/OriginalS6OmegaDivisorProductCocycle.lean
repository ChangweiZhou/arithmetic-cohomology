module

public import RequestProject.Mumford.OriginalOmegaChartProductCore

public import RequestProject.Mumford.OriginalS6OmegaDivisorFrameSquare
public import RequestProject.Mumford.OriginalOmegaDivisorChartGaugeEquiv

/-!
# Original Cartier divisor: literal squared cocycle and genuine chart multiplication

The `originalOmegaSquaredCocycle` for the original relative curve was
formed by pulling back the tensor-square cocycle BEFORE taking its
product of divisor chart sections. The normalized finite-divisor
multiplication map, by contrast, uses the product of the TWO pulled-back
omega cocycles. The existing geometric
`pullbackCocycle_product_transition` proves these are the SAME
actual chart cocycle, not merely isomorphic line bundles.

This file promotes that transition equality to equality of the full
`ChartCocycle` structures using the existing
`DRR.Divisor.chartCocycle_ext`. In particular the full
omega-squared quotient module in the original S6 comparison can be
rewritten literally as the target of
`Geom.chartSecMul` for the true original omega divisor chart
sections, with no added line comparison or generic scalar.

It additionally records the map-on-pure-tensors formula for the
PRE-EXISTING `originalOmegaChartMultiplication` map. The source and
target are the real S6-associated finite-divisor chart sections,
not an abstract Picard-class model.

The other required step is to identify the squared original sheaf
atlas-change map with the genuine squared-gauge map and prove the
full commuting norm determinant diagram across all covers and
localizations. Mumford-13 and its metric remain separate.

Uncompiled source candidate, with NO Lean/Lake/CI or axiom audit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Geom ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

end ArithCoh.Mumford.OriginalS6Divisor

/-! Uncompiled compatibility facade; original imports retained and exact product-cocycle/pure-tensor declarations re-exported from the focused core. -/
