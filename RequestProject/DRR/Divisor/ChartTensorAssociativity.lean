module

public import RequestProject.DRR.Divisor.ChartTensorSwapNormalization

/-!
# Original three-factor chart multiplication is strictly associative

The frame-derived `tensorAssocLineIso` is built from two
opposite parenthesizations of original `chartTensorIso`,
whose sheafification normalization is already proved by
`SerreLambda.chartTensorIso_section`.

The actual original coordinate multiplication is associative
on EVERY chart overlap, without assuming that the corresponding
two chart cocycles are definitionally equal:

  (g*h)*k  and  g*(h*k)

have corresponding chart product transitions related by literal
ring associativity. Both nested chart multiplication maps
land in the SAME original chart line with cocycle
`(g*h)*k`. Their equality is proved componentwise on
genuine compatible chart sections.

This is the exact local multiplication relation needed to
normalize the global frame-derived threefold tensor associator
against the canonical sheafification associator.

It is not the final global sheaf associator theorem; no
H¹/graded determinant/Quillen comparison is claimed.
No Lean compilation or axiom audit executed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.Geom ArithCoh.RelativeCanonical

namespace ArithCoh.DRR.Divisor

variable {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens}
  (g h k : ChartCocycle U)

/-- The ORIGINAL chart-section products satisfy strict
threefold associativity when both parenthesizations are
interpreted in the same geometric target chart cocycle.
No identification of Picard classes, generic basis or scalar
normalization is part of this theorem. -/
theorem chartTensorProductSections_assoc
    {W : X.Opens} (x : ChartSec U g W)
    (y : ChartSec U h W) (z : ChartSec U k W) :
    chartSecMul
      (g'' := productChartCocycle (productChartCocycle g h) k)
      (fun _ _ => rfl)
      (chartSecMul (g'' := productChartCocycle g h)
        (fun _ _ => rfl) x y) z =
    chartSecMul (g := g) (g' := productChartCocycle h k)
      (g'' := productChartCocycle (productChartCocycle g h) k)
      (fun _ _ => mul_assoc _ _ _) x
      (chartSecMul (g'' := productChartCocycle h k)
        (fun _ _ => rfl) y z) := by
  apply ChartSec.ext'
  intro i
  simp only [chartSecMul_apply]
  exact mul_assoc _ _ _

end ArithCoh.DRR.Divisor
