import RequestProject.SerreLambda.LineInverseCoherence
import RequestProject.SerreLambda.SheafTensorFrameCoordinatesCore
import RequestProject.SerreLambda.SheafTensorSectionCore
import Lean.Util.CollectAxioms

/- Unchanged first-declaration prefix of the accepted LineInverseEvaluationNaturality
source at revision 868295142f2171d99ca747acc42b32e15d655e9b. Header alone uses
already-built Core owners. No later tensor-naturality theorem is included. -/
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

end ArithCoh.SerreLambda

#print axioms ArithCoh.SerreLambda.lineInverseEvaluation_section
