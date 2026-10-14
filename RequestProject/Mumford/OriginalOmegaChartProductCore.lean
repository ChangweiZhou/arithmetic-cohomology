module

public import RequestProject.Mumford.OriginalOmegaDivisorChartsCore

/-! Literal original product cocycle and the existing multiplication on pure tensors. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Geom ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.DRR.HorizontalIteration
open ArithCoh.DRR.MumfordCanonicalDivisor
open scoped TensorProduct
attribute [local instance] RestrictScalars.moduleOrig
namespace ArithCoh.Mumford.OriginalS6Divisor
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

local instance originalOmegaProductCartierAlgebra : Algebra (𝓞 K) Γ(E.D, ⊤) := (baseHom (E.ι ≫ C.f)).toAlgebra

/-- The original squared adjunction-line chart is LITERALLY the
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
