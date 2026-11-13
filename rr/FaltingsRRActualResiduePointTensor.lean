import FaltingsRRActualResidueSupportFramePoint
import RequestProject.Archimedean.OriginalTensorPullbackNormalization

/-! The actual omegaAdj/Cartier point tensor arrow, immediately consumed by
SAME-global-e residue metric comparison. Both factors are original sheaf
pullbacks; no tensor compatibility, scalar, or isometry premise is supplied. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.DRR.Divisor ArithCoh.SerreLambda
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction
private theorem residueTensorIso_app_cancel {X : Scheme.{0}} {F G H : X.Modules}
    (e : F ≅ G) (t : G ⟶ H) (W : X.Opens) (s : Γ(G,W)) :
    (e.hom ≫ t).app W (e.inv.app W s) = t.app W s := by
  change t.app W (e.hom.app W (e.inv.app W s)) = _
  have he : e.hom.app W (e.inv.app W s) = s :=
    congrArg (fun q => q.app W s) e.inv_hom_id
  rw [he]

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (σ : K →+* ℂ) (i : actualHorizontalResidueSupportIndex C E σ)

/-- SAME original residue restriction at its produced support point,then the
canonical composition and original omegaAdj/inverse-Cartier tensor frames. -/
def actualHorizontalResiduePointTensorIso :
    (Scheme.Modules.pullback (actualHorizontalResidueDivisorPoint C E σ i)).obj
      (actualHorizontalResidueRestriction C E) ≅
    sheafTensor
      ((Scheme.Modules.pullback (actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι)).obj (omegaAdj C))
      ((Scheme.Modules.pullback (actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι)).obj
        (lineInverse (immersionIdealSheaf E.ι) E.cartier)) :=
  (Scheme.Modules.pullbackComp (actualHorizontalResidueDivisorPoint C E σ i) E.ι).app
      (actualHorizontalResidueLine C E) ≪≫
    originalTensorPullbackIso (actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι)
      (actualResidueFrameOpen C E) (actualResidueOmegaCoordinates C E)
      (actualResidueInverseCoordinates C E) (actualResidueFrameOpen_covers C E)

/-- On actual original sections this SAME tensor arrow sends the genuine
composite-pullback unit to the tensor of the two genuine pullback units.
This is an equality of original sheaf sections,not a chosen scalar. -/
theorem actualHorizontalResiduePointTensorIso_section
    (k : actualResidueFrameIndex C) (W : C.X.Opens)
    (hW : W ≤ actualResidueFrameOpen C E k)
    (x : Γ(omegaAdj C,W))
    (y : Γ(lineInverse (immersionIdealSheaf E.ι) E.cartier,W)) :
    let f := actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι
    let η := (Scheme.Modules.pullbackPushforwardAdjunction f).unit
    (actualHorizontalResiduePointTensorIso C E σ i).hom.app (f ⁻¹ᵁ W)
      (((Scheme.Modules.pullbackComp (actualHorizontalResidueDivisorPoint C E σ i) E.ι).inv.app
        (actualHorizontalResidueLine C E)).app (f ⁻¹ᵁ W)
        ((η.app (actualHorizontalResidueLine C E)).app W
          (sheafTensorSection (omegaAdj C) (lineInverse (immersionIdealSheaf E.ι) E.cartier) W (x ⊗ₜ[Γ(C.X,W)] y)))) =
    sheafTensorSection ((Scheme.Modules.pullback f).obj (omegaAdj C))
      ((Scheme.Modules.pullback f).obj (lineInverse (immersionIdealSheaf E.ι) E.cartier)) (f ⁻¹ᵁ W)
      (((η.app (omegaAdj C)).app W x) ⊗ₜ[Γ(Spec (CommRingCat.of ℂ),f ⁻¹ᵁ W)]
        ((η.app (lineInverse (immersionIdealSheaf E.ι) E.cartier)).app W y)) := by
  dsimp only
  let e := (Scheme.Modules.pullbackComp (actualHorizontalResidueDivisorPoint C E σ i) E.ι).app
    (actualHorizontalResidueLine C E)
  let T := originalTensorPullbackIso (actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι)
    (actualResidueFrameOpen C E) (actualResidueOmegaCoordinates C E)
    (actualResidueInverseCoordinates C E) (actualResidueFrameOpen_covers C E)
  have h := originalTensorPullbackIso_unit_tmul
    (actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι)
    (actualResidueFrameOpen C E) (actualResidueOmegaCoordinates C E)
    (actualResidueInverseCoordinates C E) (actualResidueFrameOpen_covers C E) k W hW x y
  exact (residueTensorIso_app_cancel e T.hom _ _).trans h
end ArithCoh.Faltings.RiemannRochConstruction
