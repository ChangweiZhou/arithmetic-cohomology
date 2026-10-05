module

public import RequestProject.SerreLambda.LineInverseCoherence
public import RequestProject.SerreLambda.SheafTensorFrameCoordinates
public import RequestProject.SerreLambda.SheafTensorSectionExt

/-! The original sheaf-tensor evaluation, not only its chart pairing, is
preserved by the independently constructed inverse-line map. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.RelativeCanonical ArithCoh.Geom ArithCoh.Curves
open scoped TensorProduct
namespace ArithCoh.SerreLambda
variable {X : Scheme.{0}}

/-- The original tensor evaluation is exactly the prescribed original
positive/inverse section pairing on pure section tensors. -/
theorem lineInverseEvaluation_section (L : X.Modules) (hL : LocallyRankOne L)
    (W : X.Opens) (x : Γ(L, W)) (y : Γ(lineInverse L hL, W)) :
    (lineInverseEvaluation L hL).hom.app W
      (sheafTensorSection L (lineInverse L hL) W (x ⊗ₜ[Γ(X, W)] y)) =
        (lineInverseSectionPairing L hL).app W x y := by
  let U := lineInverseCover L hL
  let A := lineInverseOriginalCoordinates L hL
  let hU := lineInverseCover_covers L hL
  change (chartOneIso U (chartCocycleOne U) (fun _ _ => rfl) hU).hom.app W
    ((chartTensorIso (fun i j => (lineFrameCocycle_inverse_transition U A i j).symm) hU).hom.app W
      ((sheafTensorMap (lineFrameIso U A hU).inv (𝟙 (lineInverseOfFrames U A))).app W
        (sheafTensorSection L (lineInverseOfFrames U A) W (x ⊗ₜ[Γ(X, W)] y)))) = _
  rw [sheafTensorSection_map]
  exact congrArg (fun s : ChartSec U (chartCocycleOne U) W =>
    (chartOneIso U (chartCocycleOne U) (fun _ _ => rfl) hU).hom.app W s)
      (chartTensorIso_section (g := lineFrameCocycle U A)
        (g' := inverseLineFrameCocycle U A) (g'' := chartCocycleOne U)
        (fun i j => (lineFrameCocycle_inverse_transition U A i j).symm) hU W
        ((lineFrameIso U A hU).inv.app W x) y)

/-- The inverse-line morphism is adjoint to the original source morphism
under the original tensor evaluation isomorphisms, as a genuine sheaf square. -/
theorem lineInverseMap_tensor_evaluation {L L' : X.Modules}
    (hL : LocallyRankOne L) (hL' : LocallyRankOne L') (f : L ⟶ L') :
    sheafTensorMap (𝟙 L) (lineInverseMap hL hL' f) ≫ (lineInverseEvaluation L hL).hom =
      sheafTensorMap f (𝟙 (lineInverse L' hL')) ≫ (lineInverseEvaluation L' hL').hom := by
  apply sheafTensorSection_hom_ext
  intro W x y
  have hLeft := sheafTensorSection_map (𝟙 L) (lineInverseMap hL hL' f) W x y
  have hRight := sheafTensorSection_map f (𝟙 (lineInverse L' hL')) W x y
  have hEvalLeft := lineInverseEvaluation_section L hL W x
    ((lineInverseMap hL hL' f).app W y)
  have hEvalRight := lineInverseEvaluation_section L' hL' W (f.app W x) y
  have hPair := lineInverseMap_evaluation hL hL' f W x y
  exact (congrArg (fun z : Γ(sheafTensor L (lineInverse L hL), W) =>
    (lineInverseEvaluation L hL).hom.app W z) hLeft).trans
      (hEvalLeft.trans (hPair.trans (hEvalRight.symm.trans
        (congrArg (fun z : Γ(sheafTensor L' (lineInverse L' hL'), W) =>
          (lineInverseEvaluation L' hL').hom.app W z) hRight).symm)))

end ArithCoh.SerreLambda
