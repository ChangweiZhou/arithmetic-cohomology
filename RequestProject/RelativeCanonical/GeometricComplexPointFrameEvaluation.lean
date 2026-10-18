module
public import RequestProject.RelativeCanonical.GeometricComplexPointFrameChange
public import RequestProject.RelativeCanonical.GeometricComplexUnitCoordinates

/-!
# Literal evaluation of the original point-fibre frame transition

Uncompiled source. The scalar of the actual fibre-coordinate transition is
proved to be the original scheme evaluation of the original local sheaf-frame
coefficient. Both sides are independently defined; no coefficient-compatibility
or norm-invariance premise is supplied.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite
namespace ArithCoh.RelativeCanonical

variable {X : Scheme.{0}} (F : X.Modules)
  (p : Spec (CommRingCat.of ℂ) ⟶ X) (U : X.Opens)
  (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hp : pU ≫ U.ι = p)
  (e₁ e₂ : F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)

/-- The computed fibre scalar equals evaluation of the original local
endomorphism coefficient. -/
theorem geometricComplexPointFrameTransition_eq_evaluation :
    geometricComplexPointFrameTransition F p pU hp e₁ pU hp e₂ =
      (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
        (pU.app ⊤ ((e₂.inv ≫ e₁.hom).val.app (op ⊤)
          (1 : Γ(U.toScheme, ⊤)))) := by
  have hframe :
      (pointPullbackFrameIso F p U pU hp e₂).inv ≫
          (pointPullbackFrameIso F p U pU hp e₁).hom =
        pullbackUnitEndomorphism pU (e₂.inv ≫ e₁.hom) :=
    pointPullbackFrameIso_change F p U pU hp e₁ e₂
  calc
    geometricComplexPointFrameTransition F p pU hp e₁ pU hp e₂ =
        geometricComplexUnitEndomorphismScalar
          ((pointPullbackFrameIso F p U pU hp e₂).inv ≫
            (pointPullbackFrameIso F p U pU hp e₁).hom) := by
      rfl
    _ = geometricComplexUnitEndomorphismScalar
        (pullbackUnitEndomorphism pU (e₂.inv ≫ e₁.hom)) :=
      congrArg geometricComplexUnitEndomorphismScalar hframe
    _ = _ := geometricComplexUnitEndomorphismScalar_pullback pU (e₂.inv ≫ e₁.hom)

include p hp in
/-- The evaluation is nonzero because both are actual fibre frames. -/
theorem geometricComplexPointFrameEvaluation_ne_zero :
    (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
      (pU.app ⊤ ((e₂.inv ≫ e₁.hom).val.app (op ⊤)
        (1 : Γ(U.toScheme, ⊤)))) ≠ 0 := by
  rw [← geometricComplexPointFrameTransition_eq_evaluation F p U pU hp e₁ e₂]
  exact geometricComplexPointFrameTransition_ne_zero F p pU hp e₁ pU hp e₂

/-- The actual scalar-coordinate law with its original geometric coefficient. -/
theorem geometricComplexPointFibreCoordinates_change_evaluation
    (v : GeometricComplexPointFibre F p) :
    geometricComplexPointFibreCoordinates F p U pU hp e₁ v =
      (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
        (pU.app ⊤ ((e₂.inv ≫ e₁.hom).val.app (op ⊤)
          (1 : Γ(U.toScheme, ⊤)))) *
        geometricComplexPointFibreCoordinates F p U pU hp e₂ v := by
  rw [← geometricComplexPointFrameTransition_eq_evaluation F p U pU hp e₁ e₂]
  exact geometricComplexPointFrameTransition_apply F p pU hp e₁ pU hp e₂ v

end ArithCoh.RelativeCanonical
