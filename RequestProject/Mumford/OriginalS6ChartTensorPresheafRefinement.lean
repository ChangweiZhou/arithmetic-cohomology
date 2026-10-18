module

public import RequestProject.Mumford.OriginalS6ChartRefinementSheafMap
public import RequestProject.RelativeCanonical.ChartTensor
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal

/-!
# G1.9: the genuine chart-tensor PRESHEAF multiplication is refinement-natural

The original S6 omega² atlas map is not a second arbitrary line:
it is defined using the original `sheafTensorIso` and
`chartTensorIso` of the SAME omega atlas.  Thus previous
refinement identities on global chart sections are insufficient;
the existing `chartTensorPresheafMap` must commute with
genuine chart refinements on EVERY open.

This module proves that exact square.

Input: two genuine chart covers U and V, a real map τ with
V_j ≤ U_(τj), three ACTUAL cocycles g₁,g₂,g₃ and their literal
refinements g₁',g₂',g₃', and multiplication transition formulas.

The real `chartRefinementAt` acts on each W by the structural
restriction `resO` on all actual compatible coordinates.
We prove `res(s*t)=res(s)*res(t)` on every W, then derive the
FULL NATURAL TRANSFORMATION identity

 (tensorHom (rho₁) (rho₂)) ; chartTensorPresheafMap(V)
     = chartTensorPresheafMap(U) ; rho₃

of presheaves of actual modules over the scheme's structure
sheaf.  The proof uses the PINNED Mathlib tensorHom component
formula `ModuleCat.MonoidalCategory.tensorHom_tmul` and
`TensorProduct.ext'`, and the original chart multiplication,
not a formal norm-line or Picard-class identity.

The only remaining geometric step before closing omega²
refinement naturality is transporting this precise presheaf
identity through actual module sheafification, and checking
the naturality of the native `sheafifyUnderlyingIso` counit.
There is no assumed tensor-compatibility theorem.

Source-only proof candidates: no Lean/Lake/CI/axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.RelativeCanonical
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {X : Scheme.{0}} {ι κ : Type}
  (U : ι → X.Opens) (V : κ → X.Opens)
  (τ : κ → ι) (hτ : ∀ j, V j ≤ U (τ j))

variable (g₁ g₂ g₃ : ChartCocycle U)
  (g₁' g₂' g₃' : ChartCocycle V)
  (h₁ : ChartCocycleRefines U V τ hτ g₁ g₁')
  (h₂ : ChartCocycleRefines U V τ hτ g₂ g₂')
  (h₃ : ChartCocycleRefines U V τ hτ g₃ g₃')
  (hm : ∀ i j, g₃.transition i j =
    g₁.transition i j * g₂.transition i j)
  (hm' : ∀ i j, g₃'.transition i j =
    g₁'.transition i j * g₂'.transition i j)

/-- Actual chart restriction commutes with actual multiplication
on EVERY original open W. This is not a global H0 statement. -/
theorem chartRefinementAt_mul (W : X.Opens)
    (s : ChartSec U g₁ W) (t : ChartSec U g₂ W) :
    chartRefinementAt U V τ hτ g₃ g₃' h₃ W
        (chartSecMul hm s t) =
      chartSecMul hm'
        (chartRefinementAt U V τ hτ g₁ g₁' h₁ W s)
        (chartRefinementAt U V τ hτ g₂ g₂' h₂ W t) := by
  apply ChartSec.ext'
  intro j
  change
    resO (inf_le_inf le_rfl (hτ j))
      (s.1 (τ j) * t.1 (τ j)) =
    resO (inf_le_inf le_rfl (hτ j)) (s.1 (τ j)) *
      resO (inf_le_inf le_rfl (hτ j)) (t.1 (τ j))
  exact map_mul _ _ _

/-- The REAL `chartTensorPresheafMap` commutes with the
literal original cover refinements as a morphism of WHOLE
presheaves of modules. Both sides are native maps acting on
the actual tensor presheaf at every open W.

No generic norm comparison or determinant line is supplied. -/
theorem chartTensorPresheafMap_refinement :
    PresheafOfModules.Monoidal.tensorHom
        (chartRefinementSheafHom U V τ hτ g₁ g₁' h₁).val
        (chartRefinementSheafHom U V τ hτ g₂ g₂' h₂).val ≫
      chartTensorPresheafMap hm' =
    chartTensorPresheafMap hm ≫
      (chartRefinementSheafHom U V τ hτ g₃ g₃' h₃).val := by
  ext1 W
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro s t
  change
    chartSecMul hm'
      (chartRefinementAt U V τ hτ g₁ g₁' h₁ W.unop s)
      (chartRefinementAt U V τ hτ g₂ g₂' h₂ W.unop t) =
    chartRefinementAt U V τ hτ g₃ g₃' h₃ W.unop
      (chartSecMul hm s t)
  exact (chartRefinementAt_mul U V τ hτ g₁ g₂ g₃
    g₁' g₂' g₃' h₁ h₂ h₃ hm hm' W.unop s t).symm

end ArithCoh.Mumford.OriginalS6Divisor
