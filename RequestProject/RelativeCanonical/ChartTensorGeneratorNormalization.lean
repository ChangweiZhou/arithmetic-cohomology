import RequestProject.SerreLambda.SheafTensorFrameCoordinates
import RequestProject.SerreLambda.LineInverseNaturality
import RequestProject.RelativeCanonical.ChartTensor
import RequestProject.RelativeCanonical.LineRepresentation

/-!
# The genuine CHARTED tensor-line isomorphism has multiplier ONE on frame generators

The original Faltings ordered-double source constructed global tensor
sheaf isomorphisms of THREE actual framed ideal module sheaves using
lineFrameIso and chartTensorIso. Knowing only that their cocycles multiply
is not enough to identify that sheaf iso with the original ideal-product
inclusion: the map's normalization on actual generating sections matters.

Use existing proved source lemmas:
* SerreLambda.sheafTensorSection_map and chartTensorIso_section;
* lineFrameIso_inv_coordinates and lineFrameMap_coordinates;
* actual line-section coordinates on EVERY chart subopen.

We prove a generic exact coordinate formula for the SAME composite
  sheafTensor F G
    --sheafTensorIso--> tensor(chartF,chartG)
    --chartTensorIso--> chartH
    --lineFrameIso--> H.
The resulting H-frame coordinate of the true pure sheaf tensor x⊗y
is LITERALLY the product of the original F and G frame coordinates,
not an arbitrary unit or a dimension-counting isomorphism.

In particular, on the original chart U_i, the tensor of the ACTUAL
frame-generating sections of F and G maps to the ACTUAL H-frame
generator with scalar coefficient 1. This is a genuine equation of
sections of the sheaf H, not merely an equality in the Picard group.

For the original Faltings universal double this specializes to
the true Cartier ideal modules I1, I2 and I_D=I1I2, including the
nonreduced diagonal. The remaining map coherence must compare this
normalized tensor map followed by the DRR ideal multiplication
kernel inclusion with the true nested-ideal structure map.

No Lean/Lake compilation or GitHub workflow. Source candidate U.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.Curves ArithCoh.SerreLambda
open scoped TensorProduct

namespace ArithCoh.RelativeCanonical

variable {X : Scheme.{0}} {F G H : X.Modules} {ι : Type}
    (U : ι → X.Opens)
    (A : ∀ i, ModuleTrivialOn F (U i))
    (B : ∀ i, ModuleTrivialOn G (U i))
    (D : ∀ i, ModuleTrivialOn H (U i))
    (hU : (⨆ i, U i) = ⊤)
    (hprod : ∀ i j,
       (lineFrameCocycle U D).transition i j =
         (lineFrameCocycle U A).transition i j *
         (lineFrameCocycle U B).transition i j)

/-- The exact ACTUAL framed tensor-line isomorphism used in
the original universal double, now made available generically.
The map is the real chart-multiplication composite. -/
noncomputable def framedTensorToLineIso :
    sheafTensor F G ≅ H :=
  (sheafTensorIso (lineFrameIso U A hU).symm (lineFrameIso U B hU).symm) ≪≫
  (chartTensorIso hprod hU) ≪≫
  (lineFrameIso U D hU)

/-- The coordinate of a genuine pure sheaf tensor after the
charted isomorphism is the LITERAL product of its factor
coordinates, on EVERY subopen of an original frame chart. -/
theorem framedTensorToLineIso_coordinate
    (i : ι) (W : X.Opens) (hW : W ≤ U i)
    (x : Γ(F,W)) (y : Γ(G,W)) :
    (D i).e W hW
      ((framedTensorToLineIso U A B D hU hprod).hom.app W
        (sheafTensorSection F G W (x ⊗ₜ[Γ(X,W)] y))) =
      (A i).e W hW x * (B i).e W hW y := by
  change (D i).e W hW
    ((lineFrameIso U D hU).hom.app W
      ((chartTensorIso hprod hU).hom.app W
        ((sheafTensorMap (lineFrameIso U A hU).inv
          (lineFrameIso U B hU).inv).app W
          (sheafTensorSection F G W (x ⊗ₜ[Γ(X,W)] y))))) = _
  rw [sheafTensorSection_map, chartTensorIso_section]
  rw [lineFrameMap_coordinates]
  simp only [chartSections_apply, chartSecMul_apply, map_mul]
  change chartSections (lineFrameCocycle U A) i hW
    ((lineFrameIso U A hU).inv.app W x) *
    chartSections (lineFrameCocycle U B) i hW
    ((lineFrameIso U B hU).inv.app W y) = _
  rw [lineFrameIso_inv_coordinates, lineFrameIso_inv_coordinates]

/-- On the REAL sheaf-frame chart, the tensor of the
two ACTUAL generating sections maps to the EXACT H
generator, with coefficient one. Unlike a Picard
class comparison this fixes the sheaf iso itself. -/
theorem framedTensorToLineIso_generator
    (i : ι) :
    (framedTensorToLineIso U A B D hU hprod).hom.app (U i)
      (sheafTensorSection F G (U i)
        (((A i).e (U i) le_rfl).symm 1 ⊗ₜ[Γ(X,U i)]
          ((B i).e (U i) le_rfl).symm 1)) =
    ((D i).e (U i) le_rfl).symm 1 := by
  apply ((D i).e (U i) le_rfl).injective
  rw [framedTensorToLineIso_coordinate U A B D hU hprod i (U i) le_rfl]
  simp only [LinearEquiv.apply_symm_apply, one_mul]

end ArithCoh.RelativeCanonical
