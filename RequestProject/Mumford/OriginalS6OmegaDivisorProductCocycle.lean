module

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

/-- The original squared dualizing-sheaf chart is LITERALLY the
product cocycle on the same true finite-divisor cover.
Proved from actual transition equations, not a chosen isomorphism
between two independently postulated line bundles. -/
theorem originalOmegaSquaredCocycle_eq_product :
    originalOmegaSquaredCocycle C E a =
      productChartCocycle (originalOmegaCocycle C E a)
        (originalOmegaCocycle C E a) := by
  apply chartCocycle_ext
  intro i j
  exact originalOmegaChartProduct_transitions C E a i j

/-- The original geometric section-multiplication equivalence
on omega|E with itself is, on EVERY pure tensor, exactly the
underlying existing `chartSecMul` (coordinatewise product)
on the actual finite-divisor chart sections. The target cocycle
is identified by the preceding true geometric theorem. -/
theorem originalOmegaChartMultiplication_tmul
    (s t : RestrictScalars (𝓞 K) Γ(E.D, ⊤)
      Γ(chartModule (originalDivisorOpens C E a)
        (originalOmegaCocycle C E a), ⊤)) :
    originalOmegaChartMultiplication C E a
      (s ⊗ₜ[Γ(E.D, ⊤)] t) =
      chartSecMul (originalOmegaChartProduct_transitions C E a) s t := by
  rfl

end ArithCoh.Mumford.OriginalS6Divisor
