module
public import RequestProject.RelativeCanonical.PullbackUnit

/-!
# Evaluating the actual pulled-back unit endomorphism

Uncompiled source on the Faltings point-fibre path. The endomorphism is
conjugated through the canonical pullback-unit comparison. Its coefficient
is proved to be the actual scheme map on the original coefficient section.
This is independent of any choice of a fibre norm.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite

namespace ArithCoh.RelativeCanonical
variable {X Y : Scheme.{0}} (f : X ⟶ Y)
  (a : SheafOfModules.unit Y.ringCatSheaf ⟶ SheafOfModules.unit Y.ringCatSheaf)

/-- The original endomorphism pulled back and expressed in the canonical unit frame. -/
def pullbackUnitEndomorphism :
    SheafOfModules.unit X.ringCatSheaf ⟶ SheafOfModules.unit X.ringCatSheaf :=
  (pullbackUnitIso f).inv ≫ (Scheme.Modules.pullback f).map a ≫
    (pullbackUnitIso f).hom

/-- Its square with the actual map on structure sheaves follows from the
pullback adjunction, rather than an assumed coefficient comparison. -/
theorem pullbackUnitEndomorphism_square :
    a ≫ SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom ≫
        (Scheme.Modules.pushforward f).map (pullbackUnitEndomorphism f a) := by
  have h : (Scheme.Modules.pullback f).map a ≫ (pullbackUnitIso f).hom =
      (pullbackUnitIso f).hom ≫ pullbackUnitEndomorphism f a := by
    simp [pullbackUnitEndomorphism, Category.assoc]
  have hh := congrArg ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _) h
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right] at hh
  have hu : (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      (pullbackUnitIso f).hom =
        SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      f.toRingCatSheafHom
  simpa only [hu] using hh

/-- Literal evaluation on any original section. -/
theorem pullbackUnitEndomorphism_apply_map (V : Y.Opens) (r : Γ(Y, V)) :
    (pullbackUnitEndomorphism f a).val.app (op (f ⁻¹ᵁ V)) (f.app V r) =
      f.app V (a.val.app (op V) r) := by
  have h := congrArg
    (fun k : SheafOfModules.unit Y.ringCatSheaf ⟶
      (Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf) =>
        k.val.app (op V) r) (pullbackUnitEndomorphism_square f a)
  exact h.symm

/-- In particular the actual frame coefficient is the actual image of the
original frame coefficient. Specializing to a complex point evaluates it. -/
theorem pullbackUnitEndomorphism_apply_one (V : Y.Opens) :
    (pullbackUnitEndomorphism f a).val.app (op (f ⁻¹ᵁ V)) (1 : Γ(X, f ⁻¹ᵁ V)) =
      f.app V (a.val.app (op V) (1 : Γ(Y, V))) := by
  simpa only [map_one] using pullbackUnitEndomorphism_apply_map f a V (1 : Γ(Y, V))

end ArithCoh.RelativeCanonical
