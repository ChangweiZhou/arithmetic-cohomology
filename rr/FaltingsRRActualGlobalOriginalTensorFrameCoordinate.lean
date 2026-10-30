import FaltingsRRActualGlobalCartierCanonicalTensorMetric
import FaltingsRRActualGlobalOriginalOmegaFrameCoordinate

/-! The SAME actual tensor frame, before point pullback. Immediate consumer:
canonical native point coordinate = original residue point coordinate,then
published native Gram and arithmetic determinant degree. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Geom ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Jorgenson.OmegaAdjKaehler ArithCoh.Mumford.ExternalTensorOpenIso
open ArithCoh.Jorgenson.DeligneDualLine
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction.OriginalTensorFrameCoordinate
private theorem tensorCoordinate_compare {X : Scheme.{0}} {F G : X.Modules}
    (hF : LocallyRankOne F) (hG : LocallyRankOne G)
    {ι : Type} (U : ι → X.Opens)
    (A : ∀ i, ModuleTrivialOn F (U i)) (B : ∀ i, ModuleTrivialOn G (U i))
    (hU : (⨆ i, U i) = ⊤) (i : ι)
    (A' : ModuleTrivialOn F (U i)) (B' : ModuleTrivialOn G (U i))
    (W : X.Opens) (hW : W ≤ U i)
    (hA : ∀ z, A'.e W hW z = (A i).e W hW z)
    (hB : ∀ z, B'.e W hW z = (B i).e W hW z)
    (s : Γ(sheafTensor F G,W)) :
    (tensorFrame hF hG A' B').e W hW s = tensorLineCoordinate U A B hU i W hW s := by
  let e := tensorLineCoordinate U A B hU i W hW
  let f := (tensorFrame hF hG A' B').e W hW
  let u := sheafTensorSection F G W
    (((A i).e W hW).symm 1 ⊗ₜ[Γ(X,W)] ((B i).e W hW).symm 1)
  have he : e u = 1 := by
    dsimp only [e,u]
    rw [tensorLineCoordinate_tmul,LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply,mul_one]
  have hf : f u = 1 := by
    dsimp only [f,u]
    rw [tensorFrame_tmul,hA,hB,LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply,mul_one]
  have hs : s = e s • u := by
    apply e.injective
    rw [map_smul,he,smul_eq_mul,mul_one]
  have h := congrArg f hs
  simpa only [map_smul,hf,smul_eq_mul,mul_one] using h

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : ArithCoh.DRR.Divisor.RelEffCartierDivisor C.f)

def actualRootResidueTensorFrame (k : actualResidueFrameIndex C) :
    ModuleTrivialOn (actualHorizontalResidueLine C E) (actualResidueFrameOpen C E k) :=
  tensorFrame (omegaAdj_locallyRankOne C)
    (lineInverse_locallyRankOne (immersionIdealSheaf E.ι) E.cartier)
    ((omegaAdjFrame C k.1 k.2.1).mono inf_le_left)
    ((CanonicalCartierTensor.inverseCoordinates C E k.2.2).mono inf_le_right)

/-- WHOLE original N-frame equals the actual tensor of SAME global-e raw
omega frame and canonical inverse-Cartier frame; no comparison is assumed. -/
theorem actualOriginalTensorCoordinate_rootFrame (k : actualResidueFrameIndex C)
    (W : C.X.Opens) (hW : W ≤ actualResidueFrameOpen C E k)
    (s : Γ(actualHorizontalResidueLine C E,W)) :
    (actualRootResidueTensorFrame C E k).e W hW s =
      (actualHorizontalResidueCoordinates C E k).e W hW s :=
  tensorCoordinate_compare (omegaAdj_locallyRankOne C)
    (lineInverse_locallyRankOne (immersionIdealSheaf E.ι) E.cartier)
    (actualResidueFrameOpen C E) (actualResidueOmegaCoordinates C E)
    (actualResidueInverseCoordinates C E) (actualResidueFrameOpen_covers C E) k
    ((omegaAdjFrame C k.1 k.2.1).mono inf_le_left)
    ((CanonicalCartierTensor.inverseCoordinates C E k.2.2).mono inf_le_right) W hW
    (fun z => OriginalOmegaFrameCoordinate.actualOriginalOmegaCoordinate_rootFrame C E k W hW z)
    (fun _ => rfl) s

end ArithCoh.Faltings.RiemannRochConstruction.OriginalTensorFrameCoordinate
