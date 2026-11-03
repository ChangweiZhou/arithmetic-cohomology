import RequestProject.Archimedean.OriginalImmersionIdealSectionValues
import RequestProject.Reuse.AnthropicKaehlerPullback

/-! The actual differential of original ideal sections, valued in the
pushforward of the pulled-back ambient Kähler sheaf. Its linearity follows
from the original kernel condition, not an imposed conormal relation. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.RelativeCanonical AnthropicKaehlerPullback
namespace ArithCoh.Archimedean
universe u
variable {A : Type u} [CommRing A] {X Y : Scheme.{u}}
  (gY : Y ⟶ Spec (CommRingCat.of A)) (i : X ⟶ Y)

private abbrev targetSheaf :=
  (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj gY.kaehler)

def originalConormalUnitLinear (U : Y.Opens) :
    gY.kaehlerPresheaf.obj (op U) →ₗ[Γ(Y, U)]
      (targetSheaf gY i).val.obj (op U) :=
  (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app gY.kaehler).val.app (op U)).hom.comp
    (gY.kaehlerToSectionsₗ U)

def originalConormalSectionDerivative (U : Y.Opens) (a : Γ(Y, U)) :
    (targetSheaf gY i).val.obj (op U) :=
  originalConormalUnitLinear gY i U (OmegaPull.dK gY U a)

theorem originalConormalSectionDerivative_add (U : Y.Opens) (a b : Γ(Y, U)) :
    originalConormalSectionDerivative gY i U (a + b) =
      originalConormalSectionDerivative gY i U a +
        originalConormalSectionDerivative gY i U b := by
  change originalConormalUnitLinear gY i U
      ((CommRingCat.KaehlerDifferential.D (gY.constToPresheaf.app (op U))).d (a + b)) = _
  rw [ModuleCat.Derivation.d_add, map_add]
  rfl

theorem originalConormalSectionDerivative_mul (U : Y.Opens) (a b : Γ(Y, U)) :
    originalConormalSectionDerivative gY i U (a * b) =
      a • originalConormalSectionDerivative gY i U b +
        b • originalConormalSectionDerivative gY i U a := by
  change originalConormalUnitLinear gY i U
      ((CommRingCat.KaehlerDifferential.D (gY.constToPresheaf.app (op U))).d (a * b)) = _
  rw [ModuleCat.Derivation.d_mul, map_add, map_smul, map_smul]
  rfl

theorem originalImmersionIdealValue_smul_zero (U : Y.Opens)
    (x : Γ(immersionIdealSheaf i, U)) (v : (targetSheaf gY i).val.obj (op U)) :
    originalImmersionIdealValue i U x • v = 0 := by
  change i.app U (originalImmersionIdealValue i U x) •
    (show Γ((Scheme.Modules.pullback i).obj gY.kaehler, i ⁻¹ᵁ U) from v) = 0
  rw [originalImmersionIdealValue_image_zero, zero_smul]

def originalIdealDifferentialApp (U : Y.Opens) :
    Γ(immersionIdealSheaf i, U) →ₗ[Γ(Y, U)]
      (targetSheaf gY i).val.obj (op U) where
  toFun x := originalConormalSectionDerivative gY i U (originalImmersionIdealValue i U x)
  map_add' x y := by
    rw [map_add, originalConormalSectionDerivative_add]
  map_smul' a x := by
    rw [map_smul, smul_eq_mul, originalConormalSectionDerivative_mul,
      originalImmersionIdealValue_smul_zero, add_zero]
    rfl

theorem originalConormalSectionDerivative_restrict {U V : Y.Opens}
    (f : V ⟶ U) (a : Γ(Y, U)) :
    (targetSheaf gY i).presheaf.map f.op (originalConormalSectionDerivative gY i U a) =
      originalConormalSectionDerivative gY i V (Y.presheaf.map f.op a) := by
  let η := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app gY.kaehler
  change (targetSheaf gY i).presheaf.map f.op
      (η.app U (gY.kaehlerToSections U (OmegaPull.dK gY U a))) =
    η.app V (gY.kaehlerToSections V (OmegaPull.dK gY V (Y.presheaf.map f.op a)))
  exact (PresheafOfModules.naturality_apply η.val f.op
    (gY.kaehlerToSections U (OmegaPull.dK gY U a))).symm.trans
      (congrArg (η.app V)
        ((OmegaPull.map_unit1 gY f.op (OmegaPull.dK gY U a)).trans
          (congrArg (gY.kaehlerToSections V) (OmegaPull.kp_map_dK gY f.op a))))

end ArithCoh.Archimedean
