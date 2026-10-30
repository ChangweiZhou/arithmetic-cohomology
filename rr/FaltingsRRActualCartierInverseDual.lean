import FaltingsRRActualResidueCartierPointEvaluation
import RequestProject.Vasiu.ModuleDualFrames
import RequestProject.SerreLambda.LineInverseCoherence

/-! The actual inverse-Cartier line is the canonical sheaf dual under SAME
original evaluation. Immediate consumer: canonical O(E) dual metric on the
second actual omegaAdj(E) tensor factor; no duality/isometry premise. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField
open AlgebraicGeometry.Scheme.Modules
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Geom ArithCoh.DRR.Divisor
namespace ArithCoh.Faltings.RiemannRochConstruction
namespace CartierInverseDual
private theorem coordinates_frame {X : Scheme.{0}} (F : X.Modules) (U : X.Opens)
    (A : ModuleTrivialOn F U) : IsFrameOn ((A.e U le_rfl).symm 1) U := by
  intro W hW _
  have hres : F.presheaf.map (homOfLE hW).op ((A.e U le_rfl).symm 1) =
      (A.e W hW).symm 1 := by
    simpa only [resO,map_one] using ModuleTrivialOn.symm_res A U W le_rfl hW (1 : Γ(X,U))
  rw [hres]
  have he (r : Γ(X,W)) : A.e W hW (r • (A.e W hW).symm 1) = r := by
    rw [LinearEquiv.map_smul,LinearEquiv.apply_symm_apply]
    exact mul_one r
  constructor
  · intro r t h
    exact (he r).symm.trans ((congrArg (A.e W hW) h).trans (he t))
  · intro z
    exact ⟨A.e W hW z,(A.e W hW).injective (he _)⟩

private def dualPairing {X : Scheme.{0}} (L : X.Modules) : LineSectionPairing L (dual L) where
  app W := (show Γ(dual L,W) →ₗ[Γ(X,W)] (Γ(L,W) →ₗ[Γ(X,W)] Γ(X,W)) from
    { toFun := localHomEval
      map_add' := by intro x y; ext z; rfl
      map_smul' := by intro a x; ext z; exact localHomEval_smul a x z }).flip
  res U W h s f := by
    exact (LocalLinearHom.app_naturality (show LocalLinearHom L (SheafOfModules.unit X.ringCatSheaf) U from f)
      (Over.homMk (homOfLE h) : Over.mk (homOfLE h) ⟶ Over.mk (𝟙 U)) s).symm

private theorem frame_spans {X : Scheme.{0}} (F : X.Modules) (U : X.Opens)
    (s : Γ(F,U)) (hs : IsFrameOn s U) (x : Γ(F,U)) : ∃ a : Γ(X,U), a • s = x := by
  obtain ⟨a,ha⟩ := (hs.bijective (le_refl U) (le_refl U)).surjective x
  have hi : F.presheaf.map (homOfLE (le_refl U)).op s = s := by
    change F.presheaf.map (𝟙 (op U)) s = s
    exact ConcreteCategory.congr_hom (F.presheaf.map_id (op U)) s
  exact ⟨a,by simpa only [hi] using ha⟩

private theorem eval_bijective {X : Scheme.{0}} (L : X.Modules) (U : X.Opens)
    (s : Γ(L,U)) (hs : IsFrameOn s U) :
    Function.Bijective (fun f : Γ(dual L,U) => localHomEval f s) := by
  have he (a : Γ(X,U)) : localHomEval (a • dualFrame s hs) s = a := by
    rw [localHomEval_smul,dualFrame_eval_frame,smul_eq_mul,mul_one]
  constructor
  · intro f g h
    obtain ⟨a,rfl⟩ := frame_spans (dual L) U (dualFrame s hs) (isFrameOn_dualFrame s hs) f
    obtain ⟨b,rfl⟩ := frame_spans (dual L) U (dualFrame s hs) (isFrameOn_dualFrame s hs) g
    change localHomEval (a • dualFrame s hs) s = localHomEval (b • dualFrame s hs) s at h
    rw [he,he] at h
    rw [h]
  · intro a
    change Γ(X,U) at a
    exact ⟨a • dualFrame s hs,he a⟩
end CartierInverseDual
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)

/-- Constructed from actual canonical sheaf-dual evaluation on every open. -/
def actualCartierDualToInverse :
    dual (immersionIdealSheaf E.ι) ⟶ lineInverse (immersionIdealSheaf E.ι) E.cartier :=
  pairingToLineInverseHom (immersionIdealSheaf E.ι) E.cartier
    (CartierInverseDual.dualPairing (immersionIdealSheaf E.ι))

instance actualCartierDualToInverse_isIso : IsIso (actualCartierDualToInverse C E) := by
  apply pairingToInverseHom_isIso
    (CartierInverseDual.dualPairing (immersionIdealSheaf E.ι))
    (lineInverseCover (immersionIdealSheaf E.ι) E.cartier)
    (lineInverseOriginalCoordinates (immersionIdealSheaf E.ι) E.cartier)
    (lineInverseCover (immersionIdealSheaf E.ι) E.cartier)
    (lineInverseCover_covers (immersionIdealSheaf E.ι) E.cartier) id (fun _ => le_rfl)
  intro k W hW
  exact CartierInverseDual.eval_bijective _ W _
    (CartierInverseDual.coordinates_frame _ _
      ((lineInverseOriginalCoordinates (immersionIdealSheaf E.ι) E.cartier k).mono hW))

/-- Original inverse-Cartier line to canonical sheaf dual,with no arbitrary
line isomorphism supplied. -/
def actualCartierInverseDualIso :
    lineInverse (immersionIdealSheaf E.ι) E.cartier ≅ dual (immersionIdealSheaf E.ι) :=
  (asIso (actualCartierDualToInverse C E)).symm

/-- Whole original evaluation normalization on EVERY original open/section. -/
theorem actualCartierDualToInverse_evaluation (W : C.X.Opens)
    (x : Γ(immersionIdealSheaf E.ι,W)) (f : Γ(dual (immersionIdealSheaf E.ι),W)) :
    (lineInverseSectionPairing (immersionIdealSheaf E.ι) E.cartier).app W x
      ((actualCartierDualToInverse C E).app W f) = localHomEval f x :=
  pairingToInverseHom_evaluation _ _ _ _ W x f

/-- SAME original Cartier generator is a genuine frame,not an assumed
nonzero scalar at its vanishing point. -/
theorem actualResidueCartierGenerator_isFrame (k : actualResidueFrameIndex C)
    (W : C.X.Opens) (hW : W ≤ actualResidueFrameOpen C E k) :
    IsFrameOn (actualResidueCartierGenerator C E k W hW) W :=
  CartierInverseDual.coordinates_frame _ _
    ((lineInverseOriginalCoordinates (immersionIdealSheaf E.ι) E.cartier k.2.2).mono
      (hW.trans inf_le_right))

/-- The canonical dual frame maps to EXACTLY the original inverse unit.
This fixes the actual O(E) dual-metric frame scalar to ONE. -/
theorem actualCartierDualToInverse_generator (k : actualResidueFrameIndex C)
    (W : C.X.Opens) (hW : W ≤ actualResidueFrameOpen C E k) :
    (actualCartierDualToInverse C E).app W
      (dualFrame (actualResidueCartierGenerator C E k W hW)
        (actualResidueCartierGenerator_isFrame C E k W hW)) =
      ((actualResidueInverseCoordinates C E k).e W hW).symm 1 := by
  apply ((actualResidueInverseCoordinates C E k).e W hW).injective
  rw [LinearEquiv.apply_symm_apply]
  have h := actualCartierDualToInverse_evaluation C E W
    (actualResidueCartierGenerator C E k W hW)
    (dualFrame (actualResidueCartierGenerator C E k W hW)
      (actualResidueCartierGenerator_isFrame C E k W hW))
  rw [dualFrame_eval_frame,lineInverseSectionPairing_coordinates
    (immersionIdealSheaf E.ι) E.cartier k.2.2 W (hW.trans inf_le_right)] at h
  simpa only [actualResidueCartierGenerator,LinearEquiv.apply_symm_apply,one_mul] using h

/-- The original inverse frame is the true canonical dual frame under the
constructed sheaf map;no metric/frame comparison premise remains here. -/
theorem actualCartierInverseDualIso_generator (k : actualResidueFrameIndex C)
    (W : C.X.Opens) (hW : W ≤ actualResidueFrameOpen C E k) :
    (actualCartierInverseDualIso C E).hom.app W
      (((actualResidueInverseCoordinates C E k).e W hW).symm 1) =
      dualFrame (actualResidueCartierGenerator C E k W hW)
        (actualResidueCartierGenerator_isFrame C E k W hW) := by
  rw [← actualCartierDualToInverse_generator C E k W hW]
  exact congrArg (fun f => f.app W
    (dualFrame (actualResidueCartierGenerator C E k W hW)
      (actualResidueCartierGenerator_isFrame C E k W hW)))
    (asIso (actualCartierDualToInverse C E)).hom_inv_id

end ArithCoh.Faltings.RiemannRochConstruction
