module

public import RequestProject.Mumford.OriginalS6ChartTensorSheafRefinement
public import RequestProject.Mumford.OriginalS6LineFrameRefinementSheafIdentity
public import RequestProject.RelativeCanonical.TensorLocalFrames

/-!
# G1.9: SAME original line-sheaf squared-chart presentation is refinement-natural

For the ORIGINAL dualizing sheaf F, the omega² chart model is
NOT an independently selected line: the native construction is

    sheafTensor(F,F)
       -- sheafTensorIso (lineFrameIso(U,A))^-1 -->
    sheafTensor(Chart_U(A), Chart_U(A))
       -- chartTensorIso (actual product cocycle) -->
    Chart_U(A²).

The H8D frontier requires showing this SAME two-step map is
natural under REAL restriction of the original frames from U_i
to V_j ≤ U_(τj), and not merely comparing the squared
transition functions in Pic(X).

The previous module now proves
`chartTensorIso_refinement_natural` on ACTUAL sheafified
tensor objects, from original presheaf multiplication and
the native sheafification counit.

This module proves the complementary `sheafTensorIso`
naturality on genuine lineFrameIso maps. Because
`chartRefinementSheafHom_lineFrameIso` identified the REAL
refinement with `fU.hom ≫ fV.inv`, the tensor square of
`fU.inv` followed by tensor square of the actual
refinement IS EXACTLY the tensor square of `fV.inv`.

Combining that identity with actual chartTensorIso
refinement naturality establishes the complete canonical
squared-chart comparison

    squareChartIso(U,A).hom ; rho_sq(U,V)
       = squareChartIso(V,A|V).hom

as an equality of genuine O_X-module sheaf MORPHISMS.

This is the exact original geometric statement needed
for BOTH outer omega² arrows before taking the pullback
to the original finite-flat Cartier divisor E.

No norm line, generic Mumford section, Picard-class comparison
or arbitrary tensor isomorphism is assumed or supplied.
Source-only candidate: no Lean/Lake/CI or axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

section OriginalSquaredSheafFrames

variable {X : Scheme.{0}} {F : X.Modules}
  {ι κ : Type}
  (U : ι → X.Opens) (V : κ → X.Opens)
  (τ : κ → ι) (hτ : ∀ j, V j ≤ U (τ j))
  (A : ∀ i, ModuleTrivialOn F (U i))
  (hU : (⨆ i, U i) = ⊤) (hV : (⨆ j, V j) = ⊤)

private abbrev AV : ∀ j, ModuleTrivialOn F (V j) :=
  fun j => (A (τ j)).mono (hτ j)

/-- EXACT original construction for a squared line's chart:
the SAME genuine line-frame isomorphism is tensored with
itself and then multiplied using the actual sheafified chart
product, not a separately chosen squared bundle. -/
noncomputable def originalLineFrameSquareChartIso
    {η : Type} (W : η → X.Opens)
    (B : ∀ i, ModuleTrivialOn F (W i))
    (hW : (⨆ i, W i) = ⊤) :
    sheafTensor F F ≅
      chartModule W
        (productChartCocycle (lineFrameCocycle W B)
          (lineFrameCocycle W B)) :=
  sheafTensorIso (lineFrameIso W B hW).symm
    (lineFrameIso W B hW).symm ≪≫
      chartTensorIso (fun _ _ => rfl) hW

/-- The genuine `sheafTensorIso` change of the SAME original
line is strictly natural under its real frame restriction.
It contains no determinant, Picard class or free-module
comparison and uses native tensor sheaf functoriality. -/
theorem originalLineFrameSquareTensor_refinement :
    sheafTensorMap
      (lineFrameIso U A hU).inv
      (lineFrameIso U A hU).inv ≫
      sheafTensorMap
        (chartRefinementSheafHom U V τ hτ
          (lineFrameCocycle U A)
          (lineFrameCocycle V (AV U V τ hτ A))
          (lineFrameCocycle_refines_original U V τ hτ A))
        (chartRefinementSheafHom U V τ hτ
          (lineFrameCocycle U A)
          (lineFrameCocycle V (AV U V τ hτ A))
          (lineFrameCocycle_refines_original U V τ hτ A)) =
      sheafTensorMap
        (lineFrameIso V (AV U V τ hτ A) hV).inv
        (lineFrameIso V (AV U V τ hτ A) hV).inv := by
  let fU := lineFrameIso U A hU
  let fV := lineFrameIso V (AV U V τ hτ A) hV
  let rho := chartRefinementSheafHom U V τ hτ
    (lineFrameCocycle U A)
    (lineFrameCocycle V (AV U V τ hτ A))
    (lineFrameCocycle_refines_original U V τ hτ A)
  have hr : rho = fU.hom ≫ fV.inv :=
    chartRefinementSheafHom_lineFrameIso U V τ hτ A hU hV
  have hcomp : fU.inv ≫ rho = fV.inv := by
    rw [hr]
    simp [Category.assoc]
  rw [← sheafTensorMap_comp, hcomp]

/-- **G1.9 squared original sheaf/refinement naturality.**
The ACTUAL omega² chart sheaf presentation (sheafTensorIso
then chartTensorIso) commutes with restriction to smaller
original affine frame opens, with exact normalizing scalar 1.

The squared refinement is the concrete
`chartRefinementSheafHom` of the true PRODUCT cocycle.
This is an equality of full SHEAF MORPHISMS and retains the
original tensor-square and grading conventions. -/
theorem originalLineFrameSquareChartIso_refinement :
    (originalLineFrameSquareChartIso U A hU).hom ≫
      chartRefinementSheafHom U V τ hτ
        (productChartCocycle (lineFrameCocycle U A)
          (lineFrameCocycle U A))
        (productChartCocycle
          (lineFrameCocycle V (AV U V τ hτ A))
          (lineFrameCocycle V (AV U V τ hτ A)))
        (productChartCocycle_refines_original
          U V τ hτ
          (lineFrameCocycle U A) (lineFrameCocycle U A)
          (lineFrameCocycle V (AV U V τ hτ A))
          (lineFrameCocycle V (AV U V τ hτ A))
          (lineFrameCocycle_refines_original U V τ hτ A)
          (lineFrameCocycle_refines_original U V τ hτ A)) =
    (originalLineFrameSquareChartIso
      V (AV U V τ hτ A) hV).hom := by
  let rho := chartRefinementSheafHom U V τ hτ
    (lineFrameCocycle U A)
    (lineFrameCocycle V (AV U V τ hτ A))
    (lineFrameCocycle_refines_original U V τ hτ A)
  let rhoSq := chartRefinementSheafHom U V τ hτ
    (productChartCocycle (lineFrameCocycle U A)
      (lineFrameCocycle U A))
    (productChartCocycle
      (lineFrameCocycle V (AV U V τ hτ A))
      (lineFrameCocycle V (AV U V τ hτ A)))
    (productChartCocycle_refines_original U V τ hτ
      (lineFrameCocycle U A) (lineFrameCocycle U A)
      (lineFrameCocycle V (AV U V τ hτ A))
      (lineFrameCocycle V (AV U V τ hτ A))
      (lineFrameCocycle_refines_original U V τ hτ A)
      (lineFrameCocycle_refines_original U V τ hτ A))
  have hChart :
      sheafTensorMap rho rho ≫
        (chartTensorIso (fun _ _ => rfl) hV).hom =
      (chartTensorIso (fun _ _ => rfl) hU).hom ≫ rhoSq :=
    chartTensorIso_refinement_natural
      U V τ hτ
      (lineFrameCocycle U A)
      (lineFrameCocycle U A)
      (productChartCocycle (lineFrameCocycle U A)
        (lineFrameCocycle U A))
      (lineFrameCocycle V (AV U V τ hτ A))
      (lineFrameCocycle V (AV U V τ hτ A))
      (productChartCocycle
        (lineFrameCocycle V (AV U V τ hτ A))
        (lineFrameCocycle V (AV U V τ hτ A)))
      (lineFrameCocycle_refines_original U V τ hτ A)
      (lineFrameCocycle_refines_original U V τ hτ A)
      (productChartCocycle_refines_original U V τ hτ
        (lineFrameCocycle U A) (lineFrameCocycle U A)
        (lineFrameCocycle V (AV U V τ hτ A))
        (lineFrameCocycle V (AV U V τ hτ A))
        (lineFrameCocycle_refines_original U V τ hτ A)
        (lineFrameCocycle_refines_original U V τ hτ A))
      (fun _ _ => rfl) (fun _ _ => rfl) hU hV
  have hTensor :=
    originalLineFrameSquareTensor_refinement
      U V τ hτ A hU hV
  change
    (sheafTensorMap (lineFrameIso U A hU).inv
      (lineFrameIso U A hU).inv ≫
        (chartTensorIso (fun _ _ => rfl) hU).hom) ≫ rhoSq =
    (sheafTensorMap
      (lineFrameIso V (AV U V τ hτ A) hV).inv
      (lineFrameIso V (AV U V τ hτ A) hV).inv ≫
        (chartTensorIso (fun _ _ => rfl) hV).hom)
  rw [Category.assoc, ← hChart, ← Category.assoc, hTensor]

end OriginalSquaredSheafFrames

end ArithCoh.Mumford.OriginalS6Divisor
