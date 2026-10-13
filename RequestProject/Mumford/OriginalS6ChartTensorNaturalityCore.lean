module

public import RequestProject.Mumford.OriginalS6ChartTensorSheafRefinement
public import RequestProject.RelativeCanonical.ChartTensor

/-!
# G1.9 — native chartTensorIso naturality from an ACTUAL presheaf square

The earlier G1.9 outer refinement proof transported a specific
coordinatewise chart product square through the ACTUAL module
sheafification functor. The original same-cover frame gauge
requires the SAME mechanism with a DIFFERENT concrete sheaf
morphism, not with a cover-refinement map.

Here the specific sheafification computation is isolated once
for ANY actual morphisms of chart-module sheaves

  u1 : Chart_U(g1) → Chart_V(h1),
  u2 : Chart_U(g2) → Chart_V(h2),
  u3 : Chart_U(g3) → Chart_V(h3),

under one explicitly stated square involving the PRE-EXISTING
`chartTensorPresheafMap` of the genuine chart multiplication.
The conclusion is an equality of the REAL SHEAFIFIED tensor
comparison `chartTensorIso`, including the native
`sheafifyUnderlyingIso` counit.

The premise is deliberately the original concrete PRESHEAF
multiplication square, NOT the desired sheaf/norm map square.
We will discharge that premise for the original omega frame
gauge in the next module using ACTUAL chart sections, pure
tensor extensionality and the true squared gauge u_i².

This provides a focused reusable sheafification endpoint,
without constructing any new norm or Mumford isomorphism.

UNCOMPILED SOURCE CANDIDATE. No Lean/Lake/CI/axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.RelativeCanonical
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {X : Scheme.{0}}
  {ι κ : Type}
  {U : ι → X.Opens} {V : κ → X.Opens}
  {g1 g2 g3 : ChartCocycle U}
  {h1 h2 h3 : ChartCocycle V}
  (mU : ∀ i j, g3.transition i j =
    g1.transition i j * g2.transition i j)
  (mV : ∀ i j, h3.transition i j =
    h1.transition i j * h2.transition i j)
  (c1 : chartModule U g1 ⟶ chartModule V h1)
  (c2 : chartModule U g2 ⟶ chartModule V h2)
  (c3 : chartModule U g3 ⟶ chartModule V h3)
  (coverU : (⨆ i, U i) = ⊤)
  (coverV : (⨆ j, V j) = ⊤)

/-- Promote one TRUE original tensor-PRESHEAF square to
naturality of the native SHEAFIFIED chart tensor map.
The input square is at the *source level*, not a presupposed
line isomorphism or positive determinant map. -/
theorem chartTensorIso_natural_of_presheaf
    (h : PresheafOfModules.Monoidal.tensorHom c1.val c2.val ≫
        chartTensorPresheafMap mV =
      chartTensorPresheafMap mU ≫ c3.val) :
    sheafTensorMap c1 c2 ≫
        (chartTensorIso mV coverV).hom =
      (chartTensorIso mU coverU).hom ≫ c3 := by
  let S := PresheafOfModules.sheafification
    (𝟙 X.ringCatSheaf.val)
  have hC := sheafifyUnderlyingIso_natural c3
  change
    (S.map (PresheafOfModules.Monoidal.tensorHom c1.val c2.val)) ≫
      (S.map (chartTensorPresheafMap mV) ≫
        (sheafifyUnderlyingIso (chartModule V h3)).hom) =
    (S.map (chartTensorPresheafMap mU) ≫
        (sheafifyUnderlyingIso (chartModule U g3)).hom) ≫ c3
  rw [← Category.assoc, ← S.map_comp, h,
    S.map_comp, Category.assoc, hC]
  simp only [Category.assoc]

end ArithCoh.Mumford.OriginalS6Divisor
